//! The examples of the text for each form of the stage, and some more that random programs seldom meet.
use super::gen::Rng;
use super::run::load;
use super::{compare, fences, set, verdict, Set};
use crate::base::doc::{read, DOCUMENT};
use crate::base::work;

const PRE: &str = "declare app: domain(level: .public, memory: 8192);\ndeclare peer: party(level: .public);\ndeclare log: channel[u64] to peer;\ndeclare first: question[u64, u64] to peer;\ndeclare second: question[u64, u64] to peer;\nfn main() on start(domain: app) {\n    let f = first.ask(0);\n    let n = f.poll(10) else { return; }\n    let mut i: u64 = 0;\n    let mut xs = memory.allocate_slice::[u64](8) else { return; }\n    log.send(0);\n";
const SECOND: &str = "    let g = second.ask(0); let gg = g.poll(1) else { xs.free(); return; }\n";
/// what random programs seldom meet
const DIRECT: &[(&str, &str)] = &[
    ("assert i <= 2 *% 3;", ""), ("assert i <= 9_000_000_000_000_000_000 *% 9;", "not-in-model"), ("let a: u64 = 9_000_000_000_000_000_000 *% 9 + 1;", "overflow-possible"), ("while i < 8 invariant i <= 8 invariant 2 *% 4 >= i decreases 8 - i { i = i + 1; }", ""),
    ("let a: u64 = 9 - 4; assert a == 5; xs[a] = 1;", ""), ("let a: u64 = 9 - 4; assert a == 6;", "assert-unproven"), ("i = 0; while i < 3 invariant i <= 0 decreases 3 - i { i = i + 1; }", "invariant-broken"), ("i = 0; while i < 3 invariant i <= 3 decreases 3 - i { i = i + 1; }", ""),
    ("let v = xs[0]; let w = xs[1]; if v != w { assert v < w; }", "assert-unproven"), ("let v = xs[0]; let w = xs[1]; if v <= w && v != w { assert v < w; }", ""), ("log.free();", "type-mismatch"), ("if 1 as u64 > 2 { let a = 5 / ((n - (n + 1)) / 2 + 1); }", ""), ("if 1 as u64 > 2 { let a = 5 / (n - n); assert n * n == 0; assert n - 1 > n * 2; }", ""), ("if 1 as u64 > 2 { let a = n / (3 - 3); }", ""), ("if 1 as u64 > 2 { let a: u64 = 5 / (3 - 3); }", "division-by-zero"), ("let a: usize = xs[0];", "type-mismatch"), ("let a: bool = xs[0];", "not-in-model"), ("let a: u64 = memory.allocate_slice::[u64](1) else { xs.free(); return; }", "not-in-model"), ("let a = log.ask(1);", "type-mismatch"), ("xs.free(1);", "not-in-model"), ("what.free();", "name-unknown"), ("log.send(1, 2);", "not-in-model"),
    ("let a: u64 = 5; // to the end\r\n\ti = a;\r\n // \u{e9}", "syntax-error"), ("let a: u64 = 5; // to the end\r\n\ti = a;\r\n", ""), ("let ys = memory.allocate_slice::[u64](512) else { xs.free(); return; } let e: u64 = 1; if e < 1 { let zs = memory.allocate_slice::[u64](1) else { ys.free(); xs.free(); return; } zs.free(); } ys.free();", ""), ("let ys = memory.allocate_slice::[u64](512) else { xs.free(); return; } let e: u64 = 1; if e < 2 { let zs = memory.allocate_slice::[u64](1) else { ys.free(); xs.free(); return; } zs.free(); } ys.free();", "budget-exceeded"),
    ("i = 3; while i < 8 invariant i >= 1 && i - 1 >= 2 decreases 8 - i { i = i + 1; }", ""),
];
fn swap(a: &'static str, b: &'static str) -> Box<dyn Fn(&str) -> String> {
    Box::new(move |t| t.replace(a, b))
}
/// changes of a whole program
fn whole(big: bool) -> Vec<(Box<dyn Fn(&str) -> String>, &'static str)> {
    let mut v: Vec<(Box<dyn Fn(&str) -> String>, &'static str)> = vec![
        (swap("level: .public, memory: 8192", "memory: 8192, level: .public"), "not-in-model"),
        (swap("memory: 8192", "memory: 8_192"), ""),
        (swap("memory: 8192", "memory: 18446744073709551615"), "budget-exceeded"),
        (swap("memory: 8192", "memory: 2199023255552"), "budget-exceeded"),
        (swap("memory: 8192", "memory: 2199023200000"), ""),
        (Box::new(|t| format!("{t}// the end")), ""),
        (swap("log", "u7"), "name-twice"),
        (
            swap(
                "declare log: channel[u64] to peer",
                "declare other: party(level: .public);\ndeclare log: channel[u64] to other",
            ),
            "",
        ),
        (
            Box::new(|_| {
                "declare app: domain(level: .public, memory: 1); fn main() on start(domain: app) { return; }".into()
            }),
            "not-in-model",
        ),
    ];
    if big {
        v.push((Box::new(|t| t.replacen("    xs.free();\n}\n", &format!("{}    xs.free();\n}}\n", "    xs[0] = 1;\n".repeat(700_000)), 1)), "limit-exceeded"));
        for k in [483] {
            v.push((Box::new(move |t| t.replacen("    xs.free();\n}\n", &format!("{}    let full = memory.allocate_slice::[u64](512) else {{ xs.free(); return; }}\n    full.free();\n    xs.free();\n}}\n", (0..k).map(|x| format!("    let a{x}: u64 = 5;\n")).collect::<String>()), 1)), ""));
        }
    }
    v
}
/// A program and the refusal it gets, empty where it is accepted; `text` is what the report begins with.
struct Example {
    of: String,
    program: String,
    refusal: String,
    text: String,
}

impl Example {
    fn new(of: &str, program: String, refusal: &str) -> Example {
        Example { of: of.into(), program, refusal: refusal.into(), text: String::new() }
    }
    /// What is wrong: another verdict, or two meanings of an accepted program.
    fn wrong(&self, z: &Set) -> Option<String> {
        let (refusal, text) = verdict(&self.program, z);
        let of = &self.of;
        if refusal != self.refusal || !text.starts_with(&self.text) {
            let text = if refusal.is_empty() { "" } else { &text };
            return Some(format!("{of} | want {} {} got {refusal} {text}", self.refusal, self.text));
        }
        if refusal.is_empty() {
            return compare(&self.program, z, &mut Rng(7)).err().map(|e| format!("{of} | {e}"));
        }
        None
    }
}

fn in_main(body: &str) -> String {
    let second = if body.contains("second") { "" } else { SECOND };
    format!("{PRE}{second}    {body}\n    xs.free();\n}}\n")
}

fn direct(big: bool) -> Vec<Example> {
    let mut all: Vec<Example> = DIRECT.iter().map(|(b, want)| Example::new(b, in_main(b), want)).collect();
    let base = format!("{PRE}{SECOND}    xs.free();\n}}\n");
    all.extend(whole(big).iter().map(|(f, want)| Example::new("whole", f(&base), want)));
    all
}

/// The rows of the table `<!-- m0a -->`: each form with a program that has it and one that is refused.
fn of_the_table(s: &str) -> Vec<Example> {
    let a = &s[s.find("<!-- m0a -->").expect("the table of the stage")..];
    let a = &a[..a.find("<!-- end -->").expect("its end")];
    let mut all = vec![];
    for l in a.lines().skip(3) {
        let l = l.replace("\\|", "\u{1}");
        let c: Vec<&str> = l.split('|').map(str::trim).collect();
        if c.len() < 5 {
            continue;
        }
        let body = |code: &str| code.split('`').nth(1).unwrap_or("").replace('\u{1}', "|");
        all.push(Example::new(c[1], in_main(&body(c[2])), ""));
        let want = c[3].split("[`").nth(1).and_then(|x| x.split('`').next()).expect("a refusal");
        let (refusal, text) = want.split_once(' ').unwrap_or((want, ""));
        all.push(Example { text: text.into(), ..Example::new(c[1], in_main(&body(c[3])), refusal) });
    }
    all
}

/// Core texts, and whether every register is written before it is read.
const WRITTEN: [(&str, bool); 6] = [
    ("r0 = 1\nr1 = r0\nstop", true),
    ("r1 = r0\nstop", false),
    ("r0 = 1\nif r0 {\nr1 = 2\n}\nr2 = r1\nstop", false),
    ("r0 = 0\nwhile r0 {\nr2 = r1\nr1 = 1\n}\nstop", false),
    ("r1 = 3\nallocS r0 r2 r1 0 0 0\nfree r0\nstop", true),
    ("stop\nr1 = r0\nstop", false),
];

/// The refusals that these examples show.
pub fn refusals() -> std::collections::BTreeSet<String> {
    direct(true).into_iter().chain(of_the_table(&read(DOCUMENT))).map(|x| x.refusal).collect()
}

pub fn check() -> bool {
    let s = read(DOCUMENT);
    let z = set(&s, "");
    let mut all: Vec<Example> =
        fences(&s, "gabbro m0a").into_iter().map(|t| Example::new("the example", t.into(), "")).collect();
    all.extend(of_the_table(&s));
    all.extend(direct(true));
    let n = all.len();
    let mut wrong: Vec<String> = work::each(all, |x| x.wrong(&z)).into_iter().flatten().collect();
    let unlike = WRITTEN.iter().filter(|(t, w)| load(t).is_ok() != *w);
    wrong.extend(unlike.map(|(t, _)| format!("a register is read before it is written | {t:?}")));
    wrong.iter().for_each(|w| println!("WRONG {w}"));
    println!("{n} examples of forms, {} wrong", wrong.len());
    wrong.is_empty()
}

/// The first example of those above that a deliberate mistake `z.sab` changes.
pub fn first_wrong(z: &Set) -> Option<String> {
    let big = z.sab == "no room for intermediate values";
    direct(big).iter().rev().find_map(|x| x.wrong(z))
}
