fn main() {
    let n = std::hint::black_box(2_500i64);
    let values: Vec<_> = (1..=n).collect();
    let filtered: Vec<_> = values.into_iter().filter(|n| n % 2 == 0).collect();
    println!("{}", filtered.iter().sum::<i64>());
}
