#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    int64_t n = 2500;
    int64_t *vals = malloc((size_t)n * sizeof(int64_t));
    if (!vals) return 1;
    for (int64_t i = 0; i < n; i++) vals[i] = i + 1;
    int64_t sum = 0;
    for (int64_t i = 0; i < n; i++) {
        if (vals[i] % 2 == 0) sum += vals[i];
    }
    free(vals);
    printf("%lld\n", (long long)sum);
    return 0;
}
