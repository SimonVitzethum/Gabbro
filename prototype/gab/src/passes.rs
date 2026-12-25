//! Writes `t/negpasses.gab`: random loops over workers, in lanes and with jobs, whose passes read and write one array.
//! Whether two passes meet is found here by going through all pairs; the checker decides it from the index expressions.
use crate::base::rng::Rng;
use std::fmt::Write;

/// A place that a pass names: its text and its number in pass `i`.
struct Index {
    text: String,
    at: Vec<usize>,
}

fn index(r: &mut Rng, n: usize) -> Index {
    let (a, b, c) = (1 + r.to(3), r.to(4), 2 + r.to(3));
    let m = 2 + r.to(n);
    let (text, f): (String, Box<dyn Fn(usize) -> usize>) = match r.to(7) {
        0 | 1 => (format!("{a} * i + {b}"), Box::new(move |i| a * i + b)),
        2 => (format!("(i + {b}) / {c}"), Box::new(move |i| (i + b) / c)),
        3 => (format!("(i + {b}) % {m}"), Box::new(move |i| (i + b) % m)),
        4 => (format!("{} - i", n - 1 + b), Box::new(move |i| n - 1 + b - i)),
        5 => ("i".into(), Box::new(|i| i)),
        _ => (format!("i + {b}"), Box::new(move |i| i + b)),
    };
    Index { text, at: (0..n).map(f).collect() }
}

pub fn run(seed: u64, count: usize) {
    let mut r = Rng(seed);
    let mut o = String::from(
        "// Made by `gab passes`: which loops have passes that meet in one place.\n\
         declare app: domain(level: .public, memory: 1 << 20);\ndeclare crew: workers(domain: app);\n\
         fn job(x: &mut u32) on worker(domain: app) { *x = 1; }\n",
    );
    let mut meets = 0;
    for k in 0..count {
        let (n, kind) = (2 + r.to(9), ["crew", "lanes", "crew, lanes(4)", "jobs"][r.to(4)]);
        let several = 1 + r.to(2);
        // What a pass does in order: the place, whether it writes, and in which passes.
        let mut did: Vec<(Vec<usize>, bool, Vec<bool>)> = vec![];
        let mut body = String::new();
        for _ in 0..several {
            let (w, q) = (index(&mut r, n), index(&mut r, n));
            let (m, rest) = (2 + r.to(2), r.to(2));
            let when: Vec<bool> = (0..n).map(|i| i % m == rest).collect();
            let guard = r.x(0.3);
            let when = if guard { when } else { vec![true; n] };
            if guard {
                let _ = write!(body, "if i % {m} == {rest} {{ ");
            }
            if kind == "jobs" {
                let _ = write!(body, "job.spawn(jobs, &mut xs[{}]) else {{ }} ", w.text);
            } else {
                let _ = write!(body, "xs[{}] = xs[{}] +% 1; ", w.text, q.text);
                did.push((q.at, false, when.clone()));
            }
            did.push((w.at, true, when));
            if guard {
                body += "} ";
            }
        }
        let first = did.iter().position(|d| d.1).unwrap();
        let mut bad = false;
        for i in 0..n {
            for j in 0..n {
                for (x, a) in did.iter().enumerate() {
                    for (y, b) in did.iter().enumerate() {
                        let same = a.2[i] && b.2[j] && a.0[i] == b.0[j] && (a.1 || b.1);
                        bad |= same
                            && match kind {
                                // `a` in the earlier pass; what it reads before it writes may be written later.
                                "lanes" => i < j && (a.1 || x > first),
                                "jobs" => i != j || x != y,
                                _ => i != j,
                            };
                    }
                }
            }
        }
        meets += bad as usize;
        let name = match (bad, kind) {
            (false, _) => "",
            (_, "jobs") => " // borrow-conflict",
            _ => " // passes-conflict",
        };
        let _ = match kind {
            "jobs" => writeln!(o, "fn f{k}(xs: &mut [64]u32) {{ with jobs = parallel.scope() {{ for i in 0 ..< {n} {{ {body}}} }} }}{name}"),
            "lanes" => writeln!(o, "fn f{k}(xs: &mut [64]u32) {{ for i in 0 ..< {n} on lanes {{ {body}}} }}{name}"),
            _ => writeln!(o, "fn f{k}(xs: &mut [64]u32) uses wait {{ for i in 0 ..< {n} on {kind} {{ {body}}} }}{name}"),
        };
    }
    std::fs::write("prototype/tests/negpasses.gab", o).expect("the file is written");
    println!("negpasses.gab: {count} loops, {meets} with passes that meet");
}
