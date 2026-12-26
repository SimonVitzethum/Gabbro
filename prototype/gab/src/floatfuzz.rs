//! Random functions over floats against what `vc` believes of them. Each ends in a place that is read at an index nobody
//! knows, so it is right to accept only if no input leads there. All inputs are tried, NaN and both zeros among them: a
//! fact that takes `==` of floats for "the same value" shows as a function that is accepted though a run gets there.
use crate::base::{doc::Doc, rng::Rng, tree::Reader, work};
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const VALUES: [f32; 5] = [1.0, 2.0, 0.0, -0.0, f32::NAN];
/// The variables a function begins with: `p`, `q`, `r`.
const GIVEN: usize = 3;
#[derive(Clone, Copy)]
enum From {
    Same(usize),
    One,
    /// Through a function, whose `ensures` is inferred.
    Call(usize),
    /// Through one that says itself what it gives.
    Said(usize),
    Choice(usize, usize),
    Field(usize, usize),
    Filled(usize),
    Copied(usize, usize),
    Swapped(usize, usize),
    Least(usize, usize),
}
#[derive(Clone, Copy)]
enum Cond {
    Equal(usize, usize),
    Unequal(usize, usize),
    Less(usize, usize),
    /// The patterns, through a function.
    Bits(usize, usize),
    Records(usize, usize, usize, usize),
    Flag,
}
enum S {
    New(From),
    Set(usize, From),
    SetIf(Cond, usize, From),
    /// A run for which it holds, or does not hold, ends here.
    Leave(Cond, bool),
}

fn from(r: &mut Rng, n: usize) -> From {
    let (a, b) = (r.to(n), r.to(n));
    match r.to(11) {
        0 | 1 => From::Same(a),
        2 => From::One,
        3 => From::Call(a),
        4 => From::Said(a),
        5 => From::Choice(a, b),
        6 => From::Field(a, b),
        7 => From::Filled(a),
        8 => From::Copied(a, b),
        9 => From::Swapped(a, b),
        _ => From::Least(a, b),
    }
}
fn cond(r: &mut Rng, n: usize) -> Cond {
    let (a, b) = (r.to(n), r.to(n));
    match r.to(9) {
        0..=2 => Cond::Equal(a, b),
        3 | 4 => Cond::Unequal(a, b),
        5 => Cond::Less(a, b),
        6 => Cond::Bits(a, b),
        7 => Cond::Records(a, b, r.to(n), r.to(n)),
        _ => Cond::Flag,
    }
}
fn body(r: &mut Rng) -> Vec<S> {
    let mut n = GIVEN;
    let mut all = vec![];
    for _ in 0..3 + r.to(7) {
        all.push(match r.to(10) {
            0..=2 => {
                n += 1;
                S::New(from(r, n - 1))
            }
            3 if n > GIVEN => S::Set(GIVEN + r.to(n - GIVEN), from(r, n)),
            4 if n > GIVEN => S::SetIf(cond(r, n), GIVEN + r.to(n - GIVEN), from(r, n)),
            _ => S::Leave(cond(r, n), r.x(0.5)),
        });
    }
    all
}

fn give(f: From, v: &[f32], flag: bool) -> f32 {
    match f {
        From::Same(a) | From::Call(a) | From::Said(a) | From::Filled(a) => v[a],
        From::One => 1.0,
        From::Choice(a, b) => if flag { v[a] } else { v[b] },
        From::Field(_, b) | From::Copied(_, b) | From::Swapped(_, b) => v[b],
        From::Least(a, b) => match (v[a], v[b]) {
            (x, y) if x.is_nan() => y,
            (x, y) if y.is_nan() => x,
            (x, y) if x == y => if x.is_sign_negative() { x } else { y },
            (x, y) => if x < y { x } else { y },
        },
    }
}
fn holds(c: Cond, v: &[f32], flag: bool) -> bool {
    match c {
        Cond::Equal(a, b) => v[a] == v[b],
        Cond::Unequal(a, b) => v[a] != v[b],
        Cond::Less(a, b) => v[a] < v[b],
        Cond::Bits(a, b) => v[a].to_bits() == v[b].to_bits(),
        Cond::Records(a, b, c, d) => v[a] == v[c] && v[b] == v[d],
        Cond::Flag => flag,
    }
}
/// An input that leads to the end.
fn way(all: &[S]) -> Option<String> {
    for k in 0..2 * VALUES.len().pow(GIVEN as u32) {
        let (flag, mut k) = (k % 2 == 1, k / 2);
        let mut v = vec![];
        for _ in 0..GIVEN {
            v.push(VALUES[k % VALUES.len()]);
            k /= VALUES.len();
        }
        let start = format!("p, q, r = {v:?}, flag = {flag}");
        let through = all.iter().all(|s| {
            match s {
                S::New(f) => v.push(give(*f, &v, flag)),
                S::Set(a, f) => v[*a] = give(*f, &v, flag),
                S::SetIf(c, a, f) => if holds(*c, &v, flag) { v[*a] = give(*f, &v, flag) },
                S::Leave(c, when) => return holds(*c, &v, flag) != *when,
            }
            true
        });
        if through {
            return Some(start);
        }
    }
    None
}

fn name(v: usize) -> String {
    ["p", "q", "r"].get(v).map_or_else(|| format!("v{v}"), |n| n.to_string())
}
fn said(f: From) -> String {
    let n = name;
    match f {
        From::Same(a) => n(a),
        From::One => "1.0".into(),
        From::Call(a) => format!("through({})", n(a)),
        From::Said(a) => format!("told({})", n(a)),
        From::Choice(a, b) => format!("chosen({}, {}, flag)", n(a), n(b)),
        From::Field(a, b) => format!("Pair(left: {}, right: {}).right", n(a), n(b)),
        From::Filled(a) => format!("filled({})", n(a)),
        From::Copied(a, b) => format!("copied({}, {})", n(a), n(b)),
        From::Swapped(a, b) => format!("swapped({}, {})", n(a), n(b)),
        From::Least(a, b) => format!("{}.min({})", n(a), n(b)),
    }
}
fn asked(c: Cond) -> String {
    let n = name;
    match c {
        Cond::Equal(a, b) => format!("{} == {}", n(a), n(b)),
        Cond::Unequal(a, b) => format!("{} != {}", n(a), n(b)),
        Cond::Less(a, b) => format!("{} < {}", n(a), n(b)),
        Cond::Bits(a, b) => format!("pattern({}) == pattern({})", n(a), n(b)),
        Cond::Records(a, b, c, d) =>
            format!("same_pair(Pair(left: {}, right: {}), Pair(left: {}, right: {}))", n(a), n(b), n(c), n(d)),
        Cond::Flag => "flag".into(),
    }
}
fn text(all: &[S], k: usize) -> String {
    let mut o = format!("pub fn f{k}(xs: &[4]u32, p: f32, q: f32, r: f32, flag: bool, i: usize) -> u32 {{ ");
    let mut n = GIVEN;
    for s in all {
        o += &match s {
            S::New(f) => {
                n += 1;
                let set = all.iter().any(|s| matches!(s, S::Set(a, _) | S::SetIf(_, a, _) if *a == n - 1));
                format!("let {}{}: f32 = {}; ", if set { "mut " } else { "" }, name(n - 1), said(*f))
            }
            S::Set(a, f) => format!("{} = {}; ", name(*a), said(*f)),
            S::SetIf(c, a, f) => format!("if {} {{ {} = {}; }} ", asked(*c), name(*a), said(*f)),
            S::Leave(c, true) => format!("if {} {{ return 0; }} ", asked(*c)),
            S::Leave(c, false) => format!("if !({}) {{ return 0; }} ", asked(*c)),
        };
    }
    o + "return xs[i]; }"
}

const HELPERS: &str = "
record Pair { left: f32; right: f32; }
fn same_pair(a: Pair, b: Pair) -> bool { return a == b; }
fn through(x: f32) -> f32 { return x; }
pub fn told(x: f32) -> f32 ensures same_bits(result, x) { return x; }
fn chosen(a: f32, b: f32, flag: bool) -> f32 { return if flag { a } else { b } }
fn pattern(x: f32) -> u32 { return bits_as::[u32](x); }
fn filled(x: f32) -> f32 { let mut a: [3]f32 = [0.0; 3]; a.fill(x); return a[1]; }
fn copied(x: f32, y: f32) -> f32 { let a = [x, y]; let mut b: [2]f32 = [0.0; 2]; b.copy_from(&a); return b[1]; }
fn swapped(x: f32, y: f32) -> f32 { let mut a = [x, y]; a.swap(0, 1); return a[0]; }
";
const EACH: usize = 40;

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, files: usize) -> bool {
    let (mut wrong, mut unread, mut accepted, mut rightly, mut strict) = (0, 0, 0, 0, 0);
    let show: usize = std::env::var("SHOW").ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    for first in (0..files).step_by(250) {
        let made: Vec<Vec<Vec<S>>> = work::each((first..files.min(first + 250)).collect(), |i: usize| {
            let mut r = Rng(seed.wrapping_mul(1 << 40).wrapping_add(i as u64 + 1).wrapping_mul(0x2545_F491_4F6C_DD1D));
            // Of the functions whose end is reached only some: they are most.
            let mut all: Vec<Vec<S>> = vec![];
            while all.len() < EACH {
                let b = body(&mut r);
                if way(&b).is_none() || r.x(0.4) {
                    all.push(b);
                }
            }
            all
        });
        let files: Vec<File> = made.iter().enumerate().map(|(i, all)| {
            let lines: Vec<String> = all.iter().enumerate().map(|(k, f)| text(f, k)).collect();
            (format!("float{}.gab", first + i), lines.join("\n") + HELPERS)
        }).collect();
        let vc = Flags { files_only: true, ..Flags::default() };
        let q = Request { files, passes: ["sem", "vc"].map(String::from).to_vec(), vc };
        let mut named: BTreeMap<(String, usize), BTreeSet<String>> = BTreeMap::new();
        for r in &check::run(d, reader, &q) {
            for x in r.refusals.iter().filter(|x| x.file.starts_with("float")) {
                if x.line > EACH {
                    println!("THE FILE {}:{} {} {}", x.file, x.line, x.name, x.text);
                    return false;
                }
                named.entry((x.file.to_string(), x.line)).or_default().insert(x.name.to_string());
            }
        }
        for ((name, text), all) in q.files.iter().zip(&made) {
            for (k, f) in all.iter().enumerate() {
                let line = text.lines().nth(k).unwrap_or("");
                let here = named.get(&(name.clone(), k + 1));
                match (here, way(f)) {
                    (None, Some(why)) => {
                        wrong += 1;
                        if wrong <= 5 {
                            println!("ACCEPTED {name}:{}: {why}\n{line}", k + 1);
                        }
                    }
                    (None, None) => accepted += 1,
                    (Some(x), _) if x.iter().any(|x| x != "index-unproven" && x != "clause-undecided") => {
                        unread += 1;
                        if unread <= 2 {
                            println!("not read {name}:{} {x:?}: {line}", k + 1);
                        }
                    }
                    (Some(_), Some(_)) => rightly += 1,
                    (Some(_), None) => {
                        strict += 1;
                        if strict <= show {
                            println!("strict {name}:{}: {line}", k + 1);
                        }
                    }
                }
            }
        }
    }
    println!(
        "{} functions: {accepted} accepted, no input gets to the end; {rightly} refused, and one does; {wrong} accepted and \
         wrong; {strict} refused though none does; {unread} not read",
        files * EACH
    );
    wrong == 0 && unread == 0
}
