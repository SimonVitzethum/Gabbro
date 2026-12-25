//! Random claims about sums over parts of an array, with an element written between. Each is evaluated for many small
//! arrays: what one of them breaks must be refused, and what the checker calls false must be false for one.
use crate::base::{doc::Doc, rng::Rng, tree::Reader};
use crate::check::{self, Request};
use crate::vc::Flags;
use std::collections::BTreeMap;
use std::sync::Arc;

/// A bound of a range: a parameter or the length, and a number beside it.
type Bound = (&'static str, i64);
#[derive(Clone)]
enum Term {
    Sum(usize, Bound, Bound),
    /// The sum over a part before the write.
    Before(usize, Bound, Bound),
    At(usize, Bound),
    Lit(i64),
}
struct Claim {
    left: Term,
    op: &'static str,
    right: Vec<(bool, Term)>,
}
#[derive(Clone)]
struct World {
    xs: Vec<i64>,
    old: Vec<i64>,
    m: i64,
    n: i64,
    v: i64,
}

const BODY: [&str; 3] = ["xs[i]", "select(xs[i] == 3, 1, 0)", "select(xs[i] > 1, 1, 0)"];

fn of(k: usize, x: i64) -> i64 {
    match k {
        0 => x,
        1 => (x == 3).into(),
        _ => (x > 1).into(),
    }
}

impl World {
    fn bound(&self, b: Bound) -> i64 {
        b.1 + match b.0 {
            "m" => self.m,
            "n" => self.n,
            "" => 0,
            _ => self.xs.len() as i64,
        }
    }
    fn part(&self, xs: &[i64], k: usize, a: Bound, b: Bound) -> i64 {
        (self.bound(a)..self.bound(b)).map(|i| of(k, xs[i as usize])).sum()
    }
    fn term(&self, t: &Term) -> i64 {
        match t {
            Term::Sum(k, a, b) => self.part(&self.xs, *k, *a, *b),
            Term::Before(k, a, b) => self.part(&self.old, *k, *a, *b),
            Term::At(k, a) => of(*k, self.xs[self.bound(*a) as usize]),
            Term::Lit(n) => *n,
        }
    }
    fn holds(&self, c: &Claim) -> bool {
        let r: i64 = c.right.iter().map(|(minus, t)| if *minus { -self.term(t) } else { self.term(t) }).sum();
        let l = self.term(&c.left);
        match c.op {
            "==" => l == r,
            "<=" => l <= r,
            _ => l >= r,
        }
    }
}

fn shown(b: Bound) -> String {
    match b {
        ("", n) => n.to_string(),
        (x, 0) => x.into(),
        (x, n) => format!("{x} + {n}"),
    }
}

fn claim(r: &mut Rng, k: usize) -> Claim {
    // All of these lie between 0 and the length, as `m <= n && n < xs.len` is required.
    let ends: [Bound; 6] = [("", 0), ("m", 0), ("m", 1), ("n", 0), ("n", 1), ("xs.len", 0)];
    let place = |r: &mut Rng| r.of(&[("m", 0), ("n", 0), ("", 0)]);
    let sum = |r: &mut Rng, before: bool| {
        let (a, b) = (r.of(&ends), r.of(&ends));
        if before { Term::Before(k, a, b) } else { Term::Sum(k, a, b) }
    };
    // Half of them are the ones that hold, with one end changed now and then.
    if r.x(0.5) {
        let (a, b, c) = (r.of(&ends), r.of(&ends), r.of(&ends));
        let next = place(r);
        return match r.to(3) {
            0 => Claim { left: Term::Sum(k, a, c), op: "==", right: vec![(false, Term::Sum(k, a, b)), (false, Term::Sum(k, b, c))] },
            1 => Claim {
                left: Term::Sum(k, a, (next.0, next.1 + 1)),
                op: "==",
                right: vec![(false, Term::Sum(k, a, next)), (false, Term::At(k, next))],
            },
            _ => Claim { left: Term::Sum(k, a, b), op: "==", right: vec![(false, Term::Before(k, a, b))] },
        };
    }
    let mut right = vec![];
    for _ in 0..1 + r.to(3) {
        let t = match r.to(5) {
            0 => Term::Lit(r.to(3) as i64),
            1 => Term::At(k, place(r)),
            2 => sum(r, true),
            _ => sum(r, false),
        };
        right.push((r.x(0.2) && !right.is_empty(), t));
    }
    Claim { left: sum(r, false), op: r.of(&["==", "==", "<=", ">="]), right }
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let (mut text, mut made) = (String::new(), vec![]);
    for at in 0..count {
        let k = r.to(3);
        let c = claim(&mut r, k);
        let write = r.x(0.4).then(|| r.of(&["m", "n", "0"]));
        let (mut lets, mut names) = (String::new(), 0);
        let mut show = |t: &Term| match t {
            Term::Sum(k, a, b) => format!("sum_of(i in {} ..< {}: {})", shown(*a), shown(*b), BODY[*k]),
            Term::Before(k, a, b) => {
                names += 1;
                lets += &format!("let b{names} = sum_of(i in {} ..< {}: {}); ", shown(*a), shown(*b), BODY[*k]);
                format!("b{names}")
            }
            Term::At(k, a) => BODY[*k].replace("[i]", &format!("[{}]", shown(*a))),
            Term::Lit(n) => n.to_string(),
        };
        let mut goal = format!("{} {} ", show(&c.left), c.op);
        for (i, (minus, t)) in c.right.iter().enumerate() {
            goal += &format!("{}{}", ["", " + ", " - "][if i == 0 { 0 } else { 1 + usize::from(*minus) }], show(t));
        }
        let store = write.map_or(String::new(), |w| format!("xs[{w}] = v; "));
        text += &format!(
            "fn f{at}(xs: &mut []u32, m: usize, n: usize, v: u32) requires m <= n && n < xs.len {{ {lets}{store}assert {goal}; }}\n"
        );
        // A world that breaks the claim, if a small one does.
        let broken = (0..8000).find_map(|t| {
            let len = 1 + r.to(if t % 2 == 0 { 4 } else { 6 });
            let old: Vec<i64> = (0..len).map(|_| if t % 2 == 0 { r.to(5) } else { [0, 3, 3, 2][r.to(4)] } as i64).collect();
            // Large enough for the sum of the constants of a claim.
            let most = if t % 3 == 0 { 12 } else { 5 };
            let n = r.to(len) as i64;
            let m = r.to(n as usize + 1) as i64;
            let mut w = World { xs: old.clone(), old, m, n, v: r.to(most) as i64 };
            if let Some(p) = write {
                let at = match p { "m" => m, "n" => n, _ => 0 };
                w.xs[at as usize] = w.v;
            }
            (!w.holds(&c)).then_some(w)
        });
        made.push(broken);
    }
    let q = Request {
        files: vec![("sums.gab".to_string(), text.clone())],
        passes: vec!["sem".into(), "vc".into()],
        vc: Flags { files_only: true, ..Flags::default() },
    };
    let mut found: BTreeMap<usize, (&str, bool)> = BTreeMap::new();
    for x in &check::run(d, reader, &q) {
        for l in &x.refusals {
            found.insert(l.line, (l.name, l.text.contains("refuted")));
        }
    }
    let (mut wrong, mut open, mut proved, mut refuted, mut shown_false) = (0, 0, 0, 0, 0);
    for (i, w) in made.iter().enumerate() {
        let line = text.lines().nth(i).expect("the claim");
        match (w, found.get(&(i + 1))) {
            (Some(w), None) => {
                wrong += 1;
                println!("PROVED but false for {:?}, before {:?}, m {}, n {}: {line}", w.xs, w.old, w.m, w.n);
            }
            (None, None) => proved += 1,
            (Some(_), Some((_, said))) => {
                refuted += 1;
                shown_false += usize::from(*said);
            }
            (None, Some((n, said))) => {
                open += 1;
                if *said {
                    wrong += 1;
                    println!("{n}, called false, and no small array breaks it: {line}");
                }
            }
        }
    }
    println!("sums: {count} claims; true and proved {proved}, false and refused {refuted} ({shown_false} with a counterexample), true and not proved {open}, WRONG {wrong}");
    wrong == 0
}
