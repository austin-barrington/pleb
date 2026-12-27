fn main() {
    let mut px = std::hint::black_box(1.0f64);
    let mut py = std::hint::black_box(0.5f64);
    let mut vx = 0.0f64;
    let mut vy = 0.8f64;
    let dt = 0.001f64;
    for _ in 0..20_000 {
        let ax = -px * 0.5 - py * 0.01;
        let ay = -py * 0.5 + px * 0.01;
        vx += ax * dt;
        vy += ay * dt;
        px += vx * dt;
        py += vy * dt;
    }
    let scaled = px * 1_000_000.0 + py * 100_000.0;
    let s = format!("{:.10}", scaled);
    println!("{}", &s[..6]);
}
