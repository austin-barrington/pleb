use std::collections::HashMap;

fn main() {
    let mut table: HashMap<String, i64> = HashMap::new();
    for i in 0..5000i64 {
        table.insert(format!("k{}", i), i);
    }
    let mut total = 0i64;
    for i in 0..5000i64 {
        if let Some(v) = table.get(&format!("k{}", i)) {
            total += *v;
        }
    }
    for i in 0..2500i64 {
        table.insert(format!("k{}", i), i * 2);
    }
    for i in 0..1000i64 {
        if let Some(v) = table.remove(&format!("k{}", i)) {
            total += v;
        }
    }
    println!("{} {}", table.len(), total);
}
