//! The code of core texts in the form in which the parser of the model prints it.
use super::run::{load, I};
use std::collections::HashMap;
use std::io::Read;

/// Reads core texts, divided by lines `====`, and prints the code of each.
pub fn texts() {
    let mut s = String::new();
    std::io::stdin().read_to_string(&mut s).expect("texts");
    s.split("\n====\n").for_each(code);
}

/// the code as the Lean parser prints it, registers in the order of their first use
fn code(t: &str) {
    match load(t) {
        Err(_) => println!("# not read"),
        Ok(c) => {
            let mut rows: Vec<u32> = c
                .head
                .iter()
                .filter_map(|w| match &*w[0] {
                    "row" => w[1].parse().ok(),
                    "confined" => w[1].parse::<u32>().ok().map(|k| 32 * k),
                    _ => None,
                })
                .chain([29, 30])
                .collect();
            rows.sort();
            rows.dedup();
            println!("# {} {rows:?}", c.h);
            let mut m: HashMap<u32, usize> = HashMap::new();
            let mut r = |x: &u32| {
                let k = m.len();
                format!("r{}", m.entry(*x).or_insert(k))
            };
            let h = c.h;
            for i in &c.code {
                println!(
                    "{}",
                    match i {
                        I::Const(d, v) => format!("const {} {v}", r(d)),
                        I::Arith(o, d, a, b) => format!("arith {} {} {} {}", *o as char, r(d), r(a), r(b)),
                        I::Jump(q) => format!("jump {}", q + h),
                        I::Branch(x, q) => format!("branch {} {}", r(x), q + h),
                        I::Stop => "stop".into(),
                        I::Alloc(a, b, c) => format!("allocS {} {} {} 0 0 0", r(a), r(b), r(c)),
                        I::Free(a) => format!("free {}", r(a)),
                        I::Load(a, b, c) => format!("load {} {} {} na 0 1", r(a), r(b), r(c)),
                        I::Store(a, b, c) => format!("store {} {} {} na 0 1", r(a), r(b), r(c)),
                        I::Send(a, b, l) => format!("send {} {} {} {} {}", r(a), r(b), l[0], l[1], l[2]),
                        I::Ask(a) => format!("ask {}", r(a)),
                        I::Take(a, b) => format!("take {} {}", r(a), r(b)),
                        I::Assert(a) => format!("assert {}", r(a)),
                        I::Payload(a, b) => format!("msgPayload {} {}", r(a), r(b)),
                        I::Present(a, b) => format!("msgPresent {} {}", r(a), r(b)),
                    }
                );
            }
        }
    }
}
