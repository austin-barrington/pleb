use std::sync::mpsc;
use std::thread;

fn main() {
    let (tx, rx) = mpsc::sync_channel::<i64>(64);
    let mut handles = Vec::new();
    for w in 0..4i64 {
        let t = tx.clone();
        let lo = w * 2500 + 1;
        let hi = lo + 2499;
        handles.push(thread::spawn(move || {
            for i in lo..=hi {
                t.send(i).unwrap();
            }
        }));
    }
    drop(tx);
    let mut total = 0i64;
    for _ in 0..10_000 {
        total += rx.recv().unwrap();
    }
    for h in handles {
        h.join().unwrap();
    }
    println!("{}", total);
}
