//! The constructors of terms against what was written: a random expression is computed as it stands and as the term that
//! the constructors make of it, which they simplify. The values are small, random, and around the ends of words of every
//! width. A second part holds the operations of words in `word` against those of the machine.
use super::world::{borders, random, World, WIDTHS};
use crate::base::rng::Rng;
use crate::vc::{big::Big, cert, eval::Model, num::N, prod, term::*, word};
use std::rc::Rc;

/// An expression as it is written.
#[derive(Clone, Debug)]
enum Raw {
    Num(Big),
    /// An unknown number, an unknown truth.
    Int(usize),
    Bool(usize),
    /// The index of the property around it.
    Index,
    Op(&'static str, Vec<Raw>),
}

const NAMES: usize = 3;
const NUMBERS: [&str; 9] = ["add", "sub", "mul", "scaled", "div", "rem", "div by", "rem by", "ite"];
const TRUTHS: [&str; 12] =
    ["le", "lt", "eq", "same", "not", "and", "or", "imp", "choice", "between", "forall", "exists"];

struct Gen {
    rng: Rng,
    pool: Vec<Big>,
    bound: bool,
}

impl Gen {
    fn number(&mut self, depth: usize) -> Raw {
        if depth == 0 || self.rng.x(0.2) {
            return match self.rng.to(5) {
                0 | 1 => Raw::Num(self.rng.of(&self.pool)),
                2 if self.bound => Raw::Index,
                _ => Raw::Int(self.rng.to(NAMES)),
            };
        }
        let op = self.rng.of(&NUMBERS);
        let mut a = vec![];
        if op == "ite" {
            a.push(self.truth(depth - 1));
        }
        a.push(self.number(depth - 1));
        a.push(match op {
            "div by" | "rem by" => Raw::Num(self.divisor()),
            "scaled" => Raw::Num(self.rng.of(&self.pool)),
            _ => self.number(depth - 1),
        });
        Raw::Op(op, a)
    }

    fn divisor(&mut self) -> Big {
        let k = self.rng.of(&self.pool);
        if k.is_zero() {
            Big::from(1)
        } else {
            k
        }
    }

    fn truth(&mut self, depth: usize) -> Raw {
        if depth == 0 {
            return Raw::Bool(self.rng.to(2));
        }
        let mut op = self.rng.of(&TRUTHS);
        if self.bound && matches!(op, "forall" | "exists") {
            op = "and";
        }
        let d = depth - 1;
        let a = match op {
            "le" | "lt" | "eq" => vec![self.number(d), self.number(d)],
            "between" => vec![self.number(d), self.number(d), self.number(d)],
            "not" => vec![self.truth(d)],
            "forall" | "exists" => {
                self.bound = true;
                let body = self.truth(d);
                self.bound = false;
                vec![body]
            }
            "same" | "imp" => vec![self.truth(d), self.truth(d)],
            _ => vec![self.truth(d), self.truth(d), self.truth(d)],
        };
        Raw::Op(op, a)
    }
}

fn index_name() -> T {
    index(0, Sort::Int)
}
fn int_name(i: usize) -> T {
    cst(&format!("x{i}"), Sort::Int)
}
fn bool_name(i: usize) -> T {
    cst(&format!("p{i}"), Sort::Bool)
}

/// The term as the program and the checker make it.
fn build(r: &Raw) -> T {
    let (op, a) = match r {
        Raw::Num(v) => return num(v.clone()),
        Raw::Int(i) => return int_name(*i),
        Raw::Bool(i) => return bool_name(*i),
        Raw::Index => return index_name(),
        Raw::Op(op, a) => (*op, a.iter().map(build).collect::<Vec<T>>()),
    };
    let guard = || between(int(0), index_name(), int(3));
    match op {
        "add" => add(a[0], a[1]),
        "sub" => sub(a[0], a[1]),
        "mul" | "scaled" => mul(a[0], a[1]),
        "div" | "div by" => div(a[0], a[1]),
        "rem" | "rem by" => rem(a[0], a[1]),
        "ite" | "choice" => ite(a[0], a[1], a[2]),
        "le" => le(a[0], a[1]),
        "lt" => lt(a[0], a[1]),
        "eq" | "same" => eq(a[0], a[1]),
        "not" => not(a[0]),
        "and" => and(a),
        "or" => or(a),
        "imp" => imp(a[0], a[1]),
        "between" => between(a[0], a[1], a[2]),
        "forall" => forall(vec![index_name()], imp(guard(), a[0])),
        "exists" => exists(vec![index_name()], and(vec![guard(), a[0]])),
        _ => unreachable!("{op}"),
    }
}

struct Values {
    ints: Vec<Big>,
    bools: Vec<bool>,
    index: Big,
}

/// What the expression is, or nothing where it divides by 0.
fn value(r: &Raw, v: &Values) -> Option<Big> {
    let truth = |b: bool| Some(Big::from(b as i64));
    let (op, a) = match r {
        Raw::Num(x) => return Some(x.clone()),
        Raw::Int(i) => return Some(v.ints[*i].clone()),
        Raw::Bool(i) => return truth(v.bools[*i]),
        Raw::Index => return Some(v.index.clone()),
        Raw::Op(op, a) => (*op, a),
    };
    if matches!(op, "forall" | "exists") {
        let at = |i: i64| {
            let v = Values { ints: v.ints.clone(), bools: v.bools.clone(), index: Big::from(i) };
            value(&a[0], &v).map(|x| !x.is_zero())
        };
        let all = [at(0)?, at(1)?, at(2)?];
        return truth(if op == "forall" { all == [true; 3] } else { all != [false; 3] });
    }
    let x: Vec<Big> = a.iter().map(|x| value(x, v)).collect::<Option<_>>()?;
    let yes = |i: usize| !x[i].is_zero();
    match op {
        "add" => Some(x[0].add(&x[1])),
        "sub" => Some(x[0].sub(&x[1])),
        "mul" | "scaled" => Some(x[0].mul(&x[1])),
        "div" | "div by" => x[0].divmod(&x[1]).map(|r| r.0),
        "rem" | "rem by" => x[0].divmod(&x[1]).map(|r| r.1),
        "ite" | "choice" => Some(if yes(0) { &x[1] } else { &x[2] }.clone()),
        "le" => truth(x[0] <= x[1]),
        "lt" => truth(x[0] < x[1]),
        "eq" | "same" => truth(x[0] == x[1]),
        "not" => truth(!yes(0)),
        "and" => truth(yes(0) && yes(1) && yes(2)),
        "or" => truth(yes(0) || yes(1) || yes(2)),
        "imp" => truth(!yes(0) || yes(1)),
        "between" => truth(x[0] <= x[1] && x[1] < x[2]),
        _ => unreachable!("{op}"),
    }
}

/// The same values for the terms.
fn world(v: &Values, pool: &[Big]) -> World {
    let mut w = World::new(1, Rc::new(pool.to_vec()), Rc::default());
    v.ints.iter().enumerate().for_each(|(i, x)| w.put(int_name(i), x.clone()));
    v.bools.iter().enumerate().for_each(|(i, x)| w.put(bool_name(i), Big::from(*x as i64)));
    w
}

fn model(v: &Values) -> Model {
    let mut m = Model::default();
    m.c.extend(v.ints.iter().enumerate().map(|(i, x)| (int_name(i), N::of(x))));
    m.c.extend(v.bools.iter().enumerate().map(|(i, x)| (bool_name(i), N::S(*x as i128))));
    m
}

/// How often each kind of comparison was made, and those that differ.
#[derive(Default)]
struct Seen {
    n: std::collections::BTreeMap<&'static str, usize>,
    wrong: Vec<String>,
}

impl Seen {
    fn same(&mut self, what: &'static str, want: &Big, got: &Big, text: impl Fn() -> String) {
        *self.n.entry(what).or_default() += 1;
        if want != got {
            self.wrong.push(format!("{what}: {} is {}, not {}", text(), want.text(), got.text()));
        }
    }
}

fn one_term(g: &mut Gen, seen: &mut Seen) {
    let numeric = g.rng.x(0.5);
    let raw = if numeric { g.number(4) } else { g.truth(4) };
    let t = build(&raw);
    let other = g.number(2);
    let swapped = replace(t, &mut crate::vc::fast::HashMap::from_iter([(int_name(0), build(&other))]));
    for _ in 0..6 {
        let ints = (0..NAMES).map(|_| g.rng.of(&g.pool)).collect();
        let mut v = Values { ints, bools: vec![g.rng.x(0.5), g.rng.x(0.5)], index: Big::from(0) };
        let Some(want) = value(&raw, &v) else { continue };
        let raw = &raw;
        let text = |t: T| move || format!("{} of {raw:?}", tshow(t));
        let w = world(&v, &g.pool);
        seen.same("a term", &want, &w.of(t), text(t));
        if !node(t).quant {
            seen.same("a term, as the search computes it", &want, &model(&v).ev(t).big(), text(t));
        }
        if numeric {
            polynomials(&w, t, &want, seen);
        }
        // with another expression in the place of a name
        if let Some(x) = value(&other, &v) {
            v.ints[0] = x;
            if let Some(want) = value(raw, &v) {
                seen.same("a term with a part replaced", &want, &w.of(swapped), text(swapped));
            }
        }
    }
}

/// The sum of products that the checker makes of a number, and that sum divided by what its factors share.
fn polynomials(w: &World, t: T, want: &Big, seen: &mut Seen) {
    let sum = |p: &[(Vec<T>, Big)]| {
        let one = |x: &(Vec<T>, Big)| x.0.iter().fold(x.1.clone(), |k, t| k.mul(&w.of(*t)));
        p.iter().map(one).fold(Big::from(0), |a, b| a.add(&b))
    };
    for deep in [false, true] {
        let (whole, tight) = cert::as_sums(t, deep);
        seen.same("a sum of products", want, &sum(&whole), || tshow(t));
        // both are not below 0, or both are
        let sign = |x: &Big| Big::from(x.is_neg() as i64);
        seen.same("a sum without a common factor", &sign(want), &sign(&sum(&tight)), || tshow(t));
    }
}

/// A bit of a number, as both sides write it.
fn one_bit(g: &mut Gen, seen: &mut Seen) {
    let raw = g.number(2);
    let ints: Vec<Big> = (0..NAMES).map(|_| g.rng.of(&g.pool)).collect();
    let v = Values { ints, bools: vec![true, false], index: Big::from(0) };
    let Some(x) = value(&raw, &v).filter(|x| !x.is_neg()) else { return };
    let (w, i, t) = (world(&v, &g.pool), g.rng.to(130), build(&raw));
    let want = Big::from(x.bit(i) as i64);
    seen.same("a bit, for the checker", &want, &w.of(cert::digit(t, i)), || format!("bit {i} of {}", tshow(t)));
    seen.same("a bit, for the search", &want, &w.of(prod::digit(t, i)), || format!("bit {i} of {}", tshow(t)));
}

/// A word of the machine: its bits, and the number they are.
#[derive(Clone, Copy)]
struct Word {
    w: usize,
    signed: bool,
}

impl Word {
    fn number(self, bits: u128) -> Big {
        let cut = if self.w == 128 { bits } else { bits & ((1 << self.w) - 1) };
        let below = self.signed && cut >> (self.w - 1) & 1 == 1;
        let (high, low) = ((cut >> 64) as u64, cut as u64);
        let half = |x: u64| Big::from((x >> 32) as i64).mul(&Big::pow2(32)).add(&Big::from((x & 0xffff_ffff) as i64));
        let n = half(high).mul(&Big::pow2(64)).add(&half(low));
        if below {
            n.sub(&Big::pow2(self.w))
        } else {
            n
        }
    }
    fn negative(self, x: u128) -> bool {
        self.signed && x >> (self.w - 1) & 1 == 1
    }
    /// The bits of a number that the machine sees in 128.
    fn wide(self, x: u128) -> i128 {
        let k = 128 - self.w;
        (x << k) as i128 >> k
    }
}

/// A machine word of this width: random, or at an end.
fn any_word(rng: &mut Rng, w: usize) -> u128 {
    let all = u128::MAX >> (128 - w);
    let top = 1u128 << (w - 1);
    let any = (rng.next() as u128) << 64 | rng.next() as u128;
    let v = [0, 1, 2, all, all - 1, top, top - 1, top + 1, any, any >> rng.to(128), 1 << rng.to(w)];
    rng.of(&v) & all
}

/// `min` and `max` of the type, and between them the exact result.
fn clamped(k: Word, exact: Big) -> Big {
    let end = |bits: u128| k.number(bits);
    let all = u128::MAX >> (128 - k.w);
    let (lo, hi) = if k.signed { (end(1 << (k.w - 1)), end(all >> 1)) } else { (end(0), end(all)) };
    exact.max(lo).min(hi)
}

fn one_word(rng: &mut Rng, seen: &mut Seen) {
    let k = Word { w: rng.of(&WIDTHS), signed: rng.x(0.5) };
    let (x, y, by) = (any_word(rng, k.w), any_word(rng, k.w), rng.to(k.w));
    let (nx, ny) = (k.number(x), k.number(y));
    // as names with these values, and as the constants themselves
    for constant in 0..4 {
        let mut w = World::new(1, Rc::new(vec![Big::from(0)]), Rc::default());
        let mut name = |i: usize, v: &Big, as_constant: bool| {
            if as_constant {
                return num(v.clone());
            }
            w.put(int_name(i), v.clone());
            int_name(i)
        };
        let (a, b) = (name(0, &nx, constant & 1 == 1), name(1, &ny, constant & 2 == 2));
        let s = name(2, &Big::from(by as i64), constant & 1 == 1);
        let mut say = |what, bits: u128, t: T| {
            let text = || format!("{} of {} and {}, {} bits", tshow(t), nx.text(), ny.text(), k.w);
            seen.same(what, &k.number(bits), &w.of(t), text);
        };
        say("+%", x.wrapping_add(y), word::wrap(add(a, b), k.w, k.signed));
        say("-%", x.wrapping_sub(y), word::wrap(sub(a, b), k.w, k.signed));
        say("*%", x.wrapping_mul(y), word::wrap(mul(a, b), k.w, k.signed));
        say("<<%", x << by, word::wrap(word::shift_left(a, s, k.w), k.w, k.signed));
        say("~", !x, word::complement(a, k.w, k.signed));
        let right = if k.negative(x) { (k.wide(x) >> by) as u128 } else { x >> by };
        say(">>", right, word::shift(a, s, k.signed, |x, y| app("f:shr", vec![x, y], Sort::Int)));
        type Bits = fn(u128, u128) -> u128;
        let ops: [(&str, &str, Bits); 3] =
            [("&", "f:and", |x, y| x & y), ("|", "f:w|", |x, y| x | y), ("^", "f:w^", |x, y| x ^ y)];
        for (what, f, of) in ops {
            let t = word::bitwise(f, a, b, k.signed.then_some(k.w), |x, y| app(f, vec![x, y], Sort::Int));
            say(what, of(x, y), t);
        }
        if y != 0 && !k.negative(y) {
            let (q, r) = if k.signed { word::toward_zero(a, b) } else { (div(a, b), rem(a, b)) };
            let (vq, vr) = if k.negative(x) {
                ((k.wide(x) / k.wide(y)) as u128, (k.wide(x) % k.wide(y)) as u128)
            } else {
                (x / y, x % y)
            };
            say("/", vq, q);
            say("%", vr, r);
        }
        let text = || format!("{} and {}, {} bits", nx.text(), ny.text(), k.w);
        seen.same("+|", &clamped(k, nx.add(&ny)), &w.of(word::clamp(add(a, b), k.w, k.signed)), text);
        seen.same("-|", &clamped(k, nx.sub(&ny)), &w.of(word::clamp(sub(a, b), k.w, k.signed)), text);
    }
}

pub fn run(seed: u64) -> bool {
    let series = crate::base::work::each((0..14).collect(), |i: u64| {
        let mut seen = Seen::default();
        for round in 0..60 {
            reset();
            let mut rng = Rng(seed ^ (i << 32) ^ (round << 16));
            let mut pool = borders(&mut rng);
            pool.push(random(&mut rng, 128));
            let mut g = Gen { rng, pool, bound: false };
            for _ in 0..100 {
                one_term(&mut g, &mut seen);
                one_bit(&mut g, &mut seen);
                one_word(&mut g.rng, &mut seen);
            }
        }
        reset();
        seen
    });
    let mut n = std::collections::BTreeMap::<&str, usize>::new();
    series.iter().flat_map(|s| &s.n).for_each(|(k, v)| *n.entry(k).or_default() += v);
    let wrong: Vec<&String> = series.iter().flat_map(|s| &s.wrong).collect();
    n.iter().for_each(|(k, v)| println!("{v:>9} times {k}"));
    wrong.iter().take(20).for_each(|w| println!("WRONG {w}"));
    println!("terms: {} compared, {} differ", n.values().sum::<usize>(), wrong.len());
    wrong.is_empty()
}
