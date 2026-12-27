fn main() {
    let mut total = 0i64;
    let n = std::hint::black_box(30_000i64);
    for i in 1..=n {
        total += i * i;
    }
    println!("{}", std::hint::black_box(total));
}
