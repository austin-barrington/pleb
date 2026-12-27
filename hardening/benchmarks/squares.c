#include <stdint.h>
#include <stdio.h>

int main(void) {
    volatile int64_t n = 30000;
    int64_t total = 0;
    for (int64_t i = 1; i <= n; i++) {
        total += i * i;
    }
    printf("%lld\n", (long long)total);
    return 0;
}
