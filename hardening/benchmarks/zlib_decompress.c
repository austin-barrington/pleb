#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t adler32_calc(const uint8_t *data, size_t n) {
    uint32_t s1 = 1, s2 = 0;
    size_t i = 0;
    while (i < n) {
        size_t chunk = n - i;
        if (chunk > 5552) chunk = 5552;
        for (size_t j = 0; j < chunk; j++, i++) {
            s1 += data[i];
            s2 += s1;
        }
        s1 %= 65521;
        s2 %= 65521;
    }
    return (s2 << 16) | s1;
}

static uint32_t rev_bits(uint32_t code, int nbits) {
    uint32_t out = 0;
    for (int i = 0; i < nbits; i++) {
        out = (out << 1) | (code & 1u);
        code >>= 1;
    }
    return out;
}

typedef struct { uint8_t *d; size_t n, c; uint64_t buf; int cnt; } BW;
static void bw_push(BW *w, uint8_t b) {
    if (w->n == w->c) { w->c = w->c ? w->c * 2 : 1024; w->d = realloc(w->d, w->c); }
    w->d[w->n++] = b;
}
static void bw_bits(BW *w, uint32_t v, int n) {
    w->buf |= ((uint64_t)v) << w->cnt;
    w->cnt += n;
    while (w->cnt >= 8) { bw_push(w, (uint8_t)(w->buf & 255)); w->buf >>= 8; w->cnt -= 8; }
}
static void bw_lit(BW *w, int s) {
    if (s < 144) bw_bits(w, rev_bits(48 + s, 8), 8);
    else if (s < 256) bw_bits(w, rev_bits(400 + s - 144, 9), 9);
    else if (s < 280) bw_bits(w, rev_bits(s - 256, 7), 7);
    else bw_bits(w, rev_bits(192 + s - 280, 8), 8);
}

static const int LB[29] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258};
static const int LE[29] = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};
static const int DB[30] = {1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577};
static const int DE[30] = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};

static uint8_t *compress_fixed(const uint8_t *src, size_t n, size_t *out_len) {
    BW w = {0};
    bw_push(&w, 0x78);
    bw_push(&w, 0x9c);
    bw_bits(&w, 3, 3);
    int head[4096];
    for (int i = 0; i < 4096; i++) head[i] = -1;
    size_t pos = 0;
    while (pos < n) {
        int bl = 0, bd = 0;
        if (pos + 3 <= n) {
            int h = (src[pos] * 251 + src[pos + 1] * 509 + src[pos + 2] * 1021) & 4095;
            int cand = head[h];
            head[h] = (int)pos;
            if (cand >= 0 && (int)pos - cand <= 32768) {
                size_t maxm = n - pos; if (maxm > 258) maxm = 258;
                size_t ml = 0;
                while (ml < maxm && src[cand + ml] == src[pos + ml]) ml++;
                if (ml >= 3) { bl = (int)ml; bd = (int)pos - cand; }
            }
        }
        if (bl >= 3) {
            int li = 28;
            if (bl < 258) for (int i = 0; i < 28; i++) if (bl < LB[i + 1]) { li = i; break; }
            bw_lit(&w, 257 + li);
            if (LE[li]) bw_bits(&w, (uint32_t)(bl - LB[li]), LE[li]);
            int di = 29;
            for (int i = 0; i < 29; i++) if (bd < DB[i + 1]) { di = i; break; }
            bw_bits(&w, rev_bits((uint32_t)di, 5), 5);
            if (DE[di]) bw_bits(&w, (uint32_t)(bd - DB[di]), DE[di]);
            size_t lim = pos + (size_t)bl;
            for (size_t p = pos + 1; p < lim && p + 3 <= n; p++) {
                int hh = (src[p] * 251 + src[p + 1] * 509 + src[p + 2] * 1021) & 4095;
                head[hh] = (int)p;
            }
            pos = lim;
        } else {
            bw_lit(&w, src[pos++]);
        }
    }
    bw_lit(&w, 256);
    if (w.cnt > 0) bw_push(&w, (uint8_t)(w.buf & 255));
    uint32_t chk = adler32_calc(src, n);
    bw_push(&w, (uint8_t)(chk >> 24)); bw_push(&w, (uint8_t)(chk >> 16));
    bw_push(&w, (uint8_t)(chk >> 8));  bw_push(&w, (uint8_t)chk);
    *out_len = w.n;
    return w.d;
}

static void build_fixed(uint32_t lit_p[512], uint32_t dst_p[512]) {
    memset(lit_p, 0, 512 * sizeof(uint32_t));
    memset(dst_p, 0, 512 * sizeof(uint32_t));
    int ll[288];
    for (int i = 0; i < 144; i++) ll[i] = 8;
    for (int i = 144; i < 256; i++) ll[i] = 9;
    for (int i = 256; i < 280; i++) ll[i] = 7;
    for (int i = 280; i < 288; i++) ll[i] = 8;
    int bc[16] = {0}, nc[16] = {0}, code = 0;
    for (int i = 0; i < 288; i++) bc[ll[i]]++;
    for (int b = 1; b <= 15; b++) { code = (code + bc[b - 1]) << 1; nc[b] = code; }
    for (int s = 0; s < 288; s++) {
        int b = ll[s]; uint32_t rv = rev_bits((uint32_t)nc[b]++, b);
        for (uint32_t idx = rv; idx < 512; idx += (1u << b)) lit_p[idx] = ((uint32_t)s << 4) | (uint32_t)b;
    }
    for (int s = 0; s < 32; s++) {
        uint32_t rv = rev_bits((uint32_t)s, 5);
        for (uint32_t idx = rv; idx < 512; idx += 32u) dst_p[idx] = ((uint32_t)s << 4) | 5u;
    }
}

static size_t decompress_fixed(const uint8_t *src, size_t n, uint8_t *out, size_t cap,
                               const uint32_t lit_p[512], const uint32_t dst_p[512], uint32_t *chk) {
    size_t pos = 2, end = n - 4, olen = 0;
    uint64_t buf = 0; int cnt = 0;
    while (cnt < 3 && pos < end) { buf |= ((uint64_t)src[pos++]) << cnt; cnt += 8; }
    buf >>= 3; cnt -= 3;
    for (;;) {
        while (cnt < 15 && pos < end) { buf |= ((uint64_t)src[pos++]) << cnt; cnt += 8; }
        uint32_t e = lit_p[buf & 511];
        int cl = (int)(e & 15), sym = (int)(e >> 4);
        buf >>= cl; cnt -= cl;
        if (sym < 256) {
            if (olen >= cap) exit(2);
            out[olen++] = (uint8_t)sym;
        } else if (sym == 256) break;
        else {
            int li = sym - 257, lex = LE[li], mlen = LB[li];
            if (lex) {
                while (cnt < lex && pos < end) { buf |= ((uint64_t)src[pos++]) << cnt; cnt += 8; }
                mlen += (int)(buf & ((1u << lex) - 1u)); buf >>= lex; cnt -= lex;
            }
            while (cnt < 15 && pos < end) { buf |= ((uint64_t)src[pos++]) << cnt; cnt += 8; }
            uint32_t de = dst_p[buf & 511];
            int dcl = (int)(de & 15), dsym = (int)(de >> 4);
            buf >>= dcl; cnt -= dcl;
            int dex = DE[dsym], dist = DB[dsym];
            if (dex) {
                while (cnt < dex && pos < end) { buf |= ((uint64_t)src[pos++]) << cnt; cnt += 8; }
                dist += (int)(buf & ((1u << dex) - 1u)); buf >>= dex; cnt -= dex;
            }
            for (int j = 0; j < mlen; j++) out[olen + j] = out[olen + j - dist];
            olen += (size_t)mlen;
        }
    }
    *chk = adler32_calc(out, olen);
    return olen;
}

int main(void) {
    const char *line = "{\"k\":\"pleb_zlib_row\",\"n\":42,\"ok\":true}\n";
    size_t lsz = strlen(line), rsz = lsz * 1600;
    uint8_t *raw = malloc(rsz);
    for (size_t i = 0; i < 1600; i++) memcpy(raw + i * lsz, line, lsz);
    size_t csz = 0;
    uint8_t *comp = compress_fixed(raw, rsz, &csz);
    uint32_t lit_p[512], dst_p[512];
    build_fixed(lit_p, dst_p);
    uint8_t *out = malloc(rsz + 512);
    size_t total = 0; uint32_t last = 0;
    for (int r = 0; r < 30; r++) {
        uint32_t chk = 0;
        total += decompress_fixed(comp, csz, out, rsz + 512, lit_p, dst_p, &chk);
        if (r == 29) last = chk;
    }
    printf("%zu %u\n", total, last);
    free(out); free(comp); free(raw);
    return 0;
}
