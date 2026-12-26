//! Random programs: every one is accepted, both its meanings agree under several behaviours of the outside, and the full
//! language accepts it too. `sabotage` shows that this notices each of a list of mistakes in the checker.
use super::gen::{grow, rename, Rng};
use super::run::Seen;
use super::{judge, set, syntax, verdict, words};
use crate::base::doc::{read, Doc, DOCUMENT};
use crate::base::tree::Reader;
use crate::base::work;
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::collections::HashMap;
use std::sync::Arc;

/// How many series of random programs one run has, each with a seed of its own.
const SERIES: u64 = 6;
/// So many of each series get other names and go to the full language.
const RENAMED: usize = 60;

/// The operators in each place where they can stand, and the statements: each has to run at least once.
fn want() -> Vec<(&'static str, &'static str)> {
    let mut v = vec![];
    for c in ["if", "while"] {
        for o in ["==", "!=", "<", "<=", ">", ">=", "&&", "+", "-", "*", "/", "%", "+%", "-%", "*%"] {
            v.push((c, o));
        }
    }
    for c in ["assert", "invariant"] {
        for o in ["==", "!=", "<", "<=", ">", ">=", "&&", "+", "-"] {
            v.push((c, o));
        }
    }
    for c in ["let", "set", "store", "send", "index"] {
        for o in ["+", "-", "*", "/", "%", "+%", "-%", "*%"] {
            v.push((c, o));
        }
    }
    for c in [
        "right not reached",
        "let",
        "set",
        "store",
        "load",
        "send",
        "ask",
        "poll",
        "allocate",
        "refused",
        "late",
        "free",
        "if",
        "while",
        "return",
        "assert",
        "decreases",
    ] {
        v.push((c, ""));
    }
    v.push(("decreases", "-"));
    v
}
/// Names that the program may have although the library has them too.
fn pool(s: &str) -> Vec<String> {
    let mut v: Vec<String> = "written elements distinct ring given given_empty uniform together start worker task arrival periodic i64 row main app x y".split(' ').map(String::from).collect();
    let mut r = s;
    while let Some(i) = r.find("// gabbro/") {
        r = &r[i..];
        let e = r.find("\n```").unwrap_or(r.len());
        for l in r[..e].lines() {
            for w in words(l.split("//").next().unwrap_or("")) {
                if w.as_bytes()[0].is_ascii_lowercase() && !syntax::kw(w) && !matches!(w, "old" | "unchanged") {
                    v.push(w.into());
                }
            }
        }
        r = &r[e..];
    }
    v.sort();
    v.dedup();
    v
}
/// What a series showed.
#[derive(Default)]
struct Series {
    seen: Seen,
    wrong: Vec<String>,
    statements: usize,
    names: usize,
    files: Vec<File>,
}

fn series(s: &str, seed: u64, n: usize) -> Series {
    let (z, pool) = (set(s, ""), pool(s));
    let mut g = Rng(seed * 7919);
    let mut r = Series::default();
    for i in 0..n {
        let d = g.of(&[10, 30, 60]);
        let t = grow(&mut g, d, &z, &mut HashMap::new());
        r.statements += t.matches(';').count();
        if let Err(e) = judge(&t, &z, &mut g, &mut r.seen) {
            r.wrong.push(format!("{e}\n{}", &t[t.find("fn main").unwrap_or(0)..]));
        }
        if i < RENAMED {
            let t = rename(&t, &mut g, &pool, &z, &mut r.names);
            if let Err(e) = judge(&t, &z, &mut g, &mut r.seen) {
                r.wrong.push(format!("renamed {e}\n{t}"));
            }
            r.files.push((format!("p{seed}_{i}.gab"), t));
        }
    }
    r
}

pub fn fuzz(d: &Doc, reader: &Arc<Reader>, seed: u64, n: usize) -> bool {
    let s = read(DOCUMENT);
    let all = work::each((1..=SERIES).map(|i| seed + i).collect(), |k| series(&s, k, n));
    let mut seen = Seen::new();
    all.iter().flat_map(|r| &r.seen).for_each(|(k, v)| *seen.entry(*k).or_default() += v);
    let sum = |f: fn(&Series) -> usize| all.iter().map(f).sum::<usize>();
    let (programs, wrong) = (SERIES as usize * n, sum(|r| r.wrong.len()));
    all.iter().flat_map(|r| &r.wrong).for_each(|w| println!("WRONG {w}"));
    println!("{programs} programs of {} statements, {wrong} wrong", sum(|r| r.statements) / programs.max(1));
    let times = |f: &(&'static str, &'static str)| seen.get(f).copied().unwrap_or(0);
    let forms = want();
    let never: Vec<_> = forms.iter().filter(|f| times(f) == 0).collect();
    let (names, cut) = (sum(|r| r.names), times(&("cut off", "")));
    println!("{names} names changed; {} forms, never run {never:?}; {cut} runs cut off", forms.len());
    let files = all.into_iter().flat_map(|r| r.files).collect();
    in_full(d, reader, files) && wrong == 0
}

/// The full language accepts what the stage accepts, and proves its clauses.
fn in_full(d: &Doc, reader: &Arc<Reader>, files: Vec<File>) -> bool {
    let n = files.len();
    let vc = Flags { files_only: true, ..Flags::default() };
    let q = Request { files, passes: vec!["sem".into(), "vc".into()], vc };
    let reports = check::run(d, reader, &q);
    let mine = |file: &str| q.files.iter().any(|f| f.0 == file);
    let mut good = true;
    for r in &reports {
        let refused: Vec<_> = r.refusals.iter().filter(|x| mine(x.file)).collect();
        if let Ok(dir) = std::env::var("KEEP") {
            let bad = q.files.iter().filter(|f| refused.iter().any(|x| x.file == f.0));
            bad.for_each(|f| std::fs::write(format!("{dir}/{}", f.0), &f.1).expect("a file"));
        }
        refused.iter().take(5).for_each(|x| println!("{} {x}", r.pass));
        println!("{} of the full language refuses {} in {n} of them; {}", r.pass, refused.len(), r.summary);
        good &= refused.is_empty();
    }
    good
}

/// Core texts of random programs, for the comparison with the parser of the model.
pub fn texts(seed: u64, n: u64, full: bool) {
    let z = set(&read(DOCUMENT), "");
    let mut g = Rng(seed);
    let sizes: &[usize] = if full { &[2, 3, 3] } else { &[8, 20, 40] };
    let mut one = |_| {
        let d = g.of(sizes);
        verdict(&grow(&mut g, d, &z, &mut HashMap::new()), &z).1
    };
    let all: Vec<String> = (0..n).map(&mut one).collect();
    print!("{}", all.join("\n====\n"));
}

/// Mistakes that the checker makes on purpose when its settings name one.
const SAB: &[&str] = &[
    "names outlive their block",
    "length after free",
    "access after free",
    "index one too large",
    "overflow of +",
    "overflow of -",
    "overflow of *",
    "zero divisor",
    "zero remainder",
    "remainder reaches the divisor",
    "difference too large",
    "difference of two bounds",
    "product too small",
    "quotient too small",
    "sum too small",
    "constant with a wrong operator",
    "x = x - 1 keeps the old x",
    "measure not strict",
    "single measure not strict",
    "measure of one way only",
    "loop keeps old facts",
    "invariant not needed at the end",
    "join keeps one side",
    "opposite of a conjunction",
    "opposite of < is >",
    "unequal is less",
    "assert not decided",
    "free twice",
    "leak at return",
    "leak in one branch",
    "two answers from one",
    "budget",
    "arrays not in whole pages",
    "&& computes both sides",
    "> not turned round",
    "<= without equality",
    "no last stop",
    "no condition at the end of a pass",
    "no brace after a body that ends",
    "length for the register of the size",
    "status turned",
    "waits one step less",
    "question and channel swapped",
    "party of another channel",
    "channel not declared",
    "asks before it sends",
    "no room for the image",
    "no room for intermediate values",
    "number in place of the level",
    "no party needed",
    "budget where nothing arrives",
    "no confined",
    "row 13",
    "party in the domain of the program",
    "looks again after the answer",
    "row 27",
    "entry one line late",
];

/// The first program that shows the mistake.
fn noticed(s: &str, mistake: &'static str) -> Option<String> {
    let z = set(s, mistake);
    if let Some(x) = super::examples::first_wrong(&z) {
        return Some(x);
    }
    (3..83u64).find_map(|i| {
        let mut g = Rng(i * 7919);
        (0..16).find_map(|_| {
            let d = g.of(&[10, 30, 60]);
            let t = grow(&mut g, d, &z, &mut HashMap::new());
            judge(&t, &z, &mut g, &mut Seen::new()).err()
        })
    })
}

pub fn sabotage(show: bool) -> bool {
    let s = read(DOCUMENT);
    std::panic::set_hook(Box::new(|_| {}));
    let one = |m: &'static str| {
        let r = std::panic::catch_unwind(|| noticed(&s, m)).unwrap_or(Some("stops the tool".into()));
        (m, r)
    };
    let all = work::each(SAB.to_vec(), one);
    let _ = std::panic::take_hook();
    for (m, r) in &all {
        match r {
            None => println!("{m}: MISSED"),
            Some(e) if show => println!("{m}: {}", e.chars().take(110).collect::<String>().replace('\n', " ")),
            _ => {}
        }
    }
    let missed = all.iter().filter(|r| r.1.is_none()).count();
    println!("{missed} missed of {} mistakes made on purpose", SAB.len());
    missed == 0
}
