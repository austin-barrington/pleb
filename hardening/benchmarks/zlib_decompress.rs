const LB: [usize; 29] = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LE: [u32; 29] = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DB: [usize; 30] = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DE: [u32; 30] = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];

fn adler32(data: &[u8]) -> u32 {
    let (mut s1, mut s2, mut i) = (1u32, 0u32, 0usize);
    while i < data.len() {
        let end = (i + 5552).min(data.len());
        while i < end { s1 += data[i] as u32; s2 += s1; i += 1; }
        s1 %= 65521; s2 %= 65521;
    }
    (s2 << 16) | s1
}

fn rev_bits(mut c: u32, n: u32) -> u32 {
    let mut o = 0u32;
    for _ in 0..n { o = (o << 1) | (c & 1); c >>= 1; }
    o
}

fn put_bits(out: &mut Vec<u8>, buf: &mut u64, cnt: &mut u32, v: u32, n: u32) {
    *buf |= (v as u64) << *cnt;
    *cnt += n;
    while *cnt >= 8 { out.push((*buf & 255) as u8); *buf >>= 8; *cnt -= 8; }
}

fn put_lit(out: &mut Vec<u8>, buf: &mut u64, cnt: &mut u32, s: usize) {
    if s < 144 { put_bits(out, buf, cnt, rev_bits(48 + s as u32, 8), 8); }
    else if s < 256 { put_bits(out, buf, cnt, rev_bits(400 + (s - 144) as u32, 9), 9); }
    else if s < 280 { put_bits(out, buf, cnt, rev_bits((s - 256) as u32, 7), 7); }
    else { put_bits(out, buf, cnt, rev_bits(192 + (s - 280) as u32, 8), 8); }
}

fn compress_fixed(src: &[u8]) -> Vec<u8> {
    let mut out = vec![0x78u8, 0x9cu8];
    let (mut buf, mut cnt) = (0u64, 0u32);
    put_bits(&mut out, &mut buf, &mut cnt, 3, 3);
    let mut head = [-1isize; 4096];
    let mut pos = 0usize;
    while pos < src.len() {
        let (mut bl, mut bd) = (0usize, 0usize);
        if pos + 3 <= src.len() {
            let h = ((src[pos] as usize)*251 + (src[pos+1] as usize)*509 + (src[pos+2] as usize)*1021) & 4095;
            let cand = head[h];
            head[h] = pos as isize;
            if cand >= 0 && pos - cand as usize <= 32768 {
                let c = cand as usize;
                let maxm = (src.len() - pos).min(258);
                let mut ml = 0;
                while ml < maxm && src[c + ml] == src[pos + ml] { ml += 1; }
                if ml >= 3 { bl = ml; bd = pos - c; }
            }
        }
        if bl >= 3 {
            let mut li = 28;
            if bl < 258 { for i in 0..28 { if bl < LB[i + 1] { li = i; break; } } }
            put_lit(&mut out, &mut buf, &mut cnt, 257 + li);
            if LE[li] > 0 { put_bits(&mut out, &mut buf, &mut cnt, (bl - LB[li]) as u32, LE[li]); }
            let mut di = 29;
            for i in 0..29 { if bd < DB[i + 1] { di = i; break; } }
            put_bits(&mut out, &mut buf, &mut cnt, rev_bits(di as u32, 5), 5);
            if DE[di] > 0 { put_bits(&mut out, &mut buf, &mut cnt, (bd - DB[di]) as u32, DE[di]); }
            let lim = pos + bl;
            for p in (pos + 1)..lim {
                if p + 3 <= src.len() {
                    let hh = ((src[p] as usize)*251 + (src[p+1] as usize)*509 + (src[p+2] as usize)*1021) & 4095;
                    head[hh] = p as isize;
                }
            }
            pos = lim;
        } else {
            put_lit(&mut out, &mut buf, &mut cnt, src[pos] as usize);
            pos += 1;
        }
    }
    put_lit(&mut out, &mut buf, &mut cnt, 256);
    if cnt > 0 { out.push((buf & 255) as u8); }
    let chk = adler32(src);
    out.extend_from_slice(&chk.to_be_bytes());
    out
}

fn build_fixed() -> ([u32; 512], [u32; 512]) {
    let mut lit_p = [0u32; 512];
    let mut dst_p = [0u32; 512];
    let mut ll = [0u32; 288];
    for i in 0..144 { ll[i] = 8; }
    for i in 144..256 { ll[i] = 9; }
    for i in 256..280 { ll[i] = 7; }
    for i in 280..288 { ll[i] = 8; }
    let mut bc = [0u32; 16]; let mut nc = [0u32; 16];
    for &b in &ll { bc[b as usize] += 1; }
    let mut code = 0u32;
    for b in 1..=15 { code = (code + bc[b - 1]) << 1; nc[b] = code; }
    for s in 0..288 {
        let b = ll[s] as usize;
        let rv = rev_bits(nc[b], b as u32) as usize; nc[b] += 1;
        let mut idx = rv;
        while idx < 512 { lit_p[idx] = ((s as u32) << 4) | b as u32; idx += 1 << b; }
    }
    for s in 0..32 {
        let rv = rev_bits(s as u32, 5) as usize;
        let mut idx = rv;
        while idx < 512 { dst_p[idx] = ((s as u32) << 4) | 5; idx += 32; }
    }
    (lit_p, dst_p)
}

fn decompress_fixed(src: &[u8], lit_p: &[u32; 512], dst_p: &[u32; 512]) -> (Vec<u8>, u32) {
    let (mut pos, end) = (2usize, src.len() - 4);
    let (mut buf, mut cnt) = (0u64, 0u32);
    while cnt < 3 && pos < end { buf |= (src[pos] as u64) << cnt; cnt += 8; pos += 1; }
    buf >>= 3; cnt -= 3;
    let mut out = Vec::with_capacity(64000);
    loop {
        while cnt < 15 && pos < end { buf |= (src[pos] as u64) << cnt; cnt += 8; pos += 1; }
        let e = lit_p[(buf & 511) as usize];
        let (cl, sym) = (e & 15, (e >> 4) as usize);
        buf >>= cl; cnt -= cl;
        if sym < 256 { out.push(sym as u8); }
        else if sym == 256 { break; }
        else {
            let li = sym - 257; let lex = LE[li]; let mut mlen = LB[li];
            if lex > 0 {
                while cnt < lex && pos < end { buf |= (src[pos] as u64) << cnt; cnt += 8; pos += 1; }
                mlen += (buf & ((1u64 << lex) - 1)) as usize; buf >>= lex; cnt -= lex;
            }
            while cnt < 15 && pos < end { buf |= (src[pos] as u64) << cnt; cnt += 8; pos += 1; }
            let de = dst_p[(buf & 511) as usize];
            let (dcl, dsym) = (de & 15, (de >> 4) as usize);
            buf >>= dcl; cnt -= dcl;
            let dex = DE[dsym]; let mut dist = DB[dsym];
            if dex > 0 {
                while cnt < dex && pos < end { buf |= (src[pos] as u64) << cnt; cnt += 8; pos += 1; }
                dist += (buf & ((1u64 << dex) - 1)) as usize; buf >>= dex; cnt -= dex;
            }
            for _ in 0..mlen { let b = out[out.len() - dist]; out.push(b); }
        }
    }
    let chk = adler32(&out);
    (out, chk)
}

fn main() {
    let line = b"{\"k\":\"pleb_zlib_row\",\"n\":42,\"ok\":true}\n";
    let mut raw = Vec::with_capacity(line.len() * 1600);
    for _ in 0..1600 { raw.extend_from_slice(line); }
    let comp = compress_fixed(&raw);
    let (lit_p, dst_p) = build_fixed();
    let (mut total, mut last) = (0usize, 0u32);
    for r in 0..30 {
        let (out, chk) = decompress_fixed(&comp, &lit_p, &dst_p);
        total += out.len();
        if r == 29 { last = chk; }
    }
    println!("{total} {last}");
}
