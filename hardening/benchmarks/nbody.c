#include <stdio.h>

int main(void) {
    double px = 1.0, py = 0.5, vx = 0.0, vy = 0.8, dt = 0.001;
    for (int i = 0; i < 20000; i++) {
        double ax = -px * 0.5 - py * 0.01;
        double ay = -py * 0.5 + px * 0.01;
        vx = vx + ax * dt;
        vy = vy + ay * dt;
        px = px + vx * dt;
        py = py + vy * dt;
    }
    double scaled = px * 1000000.0 + py * 100000.0;
    char buf[64];
    snprintf(buf, sizeof(buf), "%.10f", scaled);
    buf[6] = '\0';
    puts(buf);
    return 0;
}
