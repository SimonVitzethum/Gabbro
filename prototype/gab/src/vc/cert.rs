//! The certificate of "it holds" and its checker. Each step states a clause, and the checker says by itself whether the
//! step proves it. It is told nothing of the question: from the steps down to the empty clause it answers with a
//! `Theorem`, the conditions that cannot hold together, and who asked compares these with what he had. It shares the
//! terms with the search, none of its code; `audit` holds both the terms and the steps against computed values.
use super::{big::Big, term::*};
use std::collections::BTreeMap;
use crate::vc::fast::{HashMap, HashSet};
/// a literal: twice the number of a truth, one more where it is negated
pub type Lit = u32;
/// an inequality that holds where the clause does not: the literal at a place of it (for an equality with the side `a - b <= ..`), or
/// `0 <= a - k * (a / k)` and `a - k * (a / k) <= k - 1`
#[derive(Clone, Debug)]
pub enum Prem {
    Lit(usize, bool),
    Lo(T),
    Hi(T),
}
/// a factor of a product: an inequality, an equality or 1; a term only beside an equality
#[derive(Clone, Debug)]
pub enum Src {
    One,
    Lit(usize),
    Term(T),
    Div(T, usize),
}
#[derive(Clone, Debug)]
pub enum Step {
    Given(T),
    Gate(T),
    Choice(T),
    /// linear combination that adds up to a number below 0
    Sum(Vec<(Big, Prem)>),
    /// the two sides of an equality in the clause that does not hold
    Split(usize, Vec<(Big, Prem)>, Vec<(Big, Prem)>),
    /// the same with products of two, the flag: more than rule 3 of section 7.2 knows
    Products(Vec<(Big, Src, Src)>),
    Same(T, T),
    Instance(T, Vec<T>),
    Witness(T, Vec<T>),
    DivDef(T, u8),
    DivBy(T, T),
    /// a word operation of two known numbers
    Word(T, T, T),
    Follows(Vec<u32>),
    /// one bit of a word operation, `t / 2 / 2 .. % 2 == 1`
    Bit(T, usize, bool),
    /// `x & y <= x`, `x <= x | y` and `x | y <= x + y`, `x ^ y <= x + y`
    Near(T),
    /// `x | y == x + y - (x & y)`, `x ^ y == x + y - 2 * (x & y)`
    Both(T),
    /// two different numbers below 2^k differ in a bit
    Differ(T, T, usize),
    /// a number below 2^k is the sum of its bits
    Digits(T, usize),
}
pub struct Proof {
    pub atoms: Vec<T>,
    pub steps: Vec<(Vec<Lit>, Step)>,
}
impl Proof {
    /// The steps that the empty clause at the end rests on, in their order.
    pub fn needed(&self) -> Result<Vec<usize>, String> {
        let last = self.steps.len().checked_sub(1).filter(|i| self.steps[*i].0.is_empty()).ok_or("no empty clause")?;
        let mut need = vec![false; last + 1];
        need[last] = true;
        self.mark(last, &mut need)?;
        Ok((0..=last).filter(|i| need[*i]).collect())
    }
    fn mark(&self, from: usize, need: &mut [bool]) -> Result<(), String> {
        let mut todo = vec![from];
        while let Some(i) = todo.pop() {
            let Step::Follows(reasons) = &self.steps[i].1 else { continue };
            for &r in reasons {
                let r = r as usize;
                if r >= i {
                    return Err("a step that uses a later one".into());
                }
                if !std::mem::replace(&mut need[r], true) {
                    todo.push(r);
                }
            }
        }
        Ok(())
    }
    pub fn clause_text(&self, clause: &[Lit]) -> String {
        let one = |l: &Lit| format!("{}{}", if l & 1 == 1 { "!" } else { "" }, tshow(self.atoms[(l >> 1) as usize]));
        clause.iter().map(one).collect::<Vec<_>>().join(" || ")
    }
    fn complaint(&self, i: usize, why: &str) -> String {
        let (clause, step) = &self.steps[i];
        let step: String = format!("{step:?}").chars().take(200).collect();
        format!("step {i} {step}: {why}: {}", self.clause_text(clause))
    }
}
type P = BTreeMap<Vec<T>, Big>;
fn put(p: &mut P, m: Vec<T>, k: &Big) {
    let e = p.entry(m).or_insert_with(|| Big::from(0));
    *e = e.add(k);
}
fn plus(p: &mut P, q: &P, k: &Big) {
    for (m, c) in q {
        put(p, m.clone(), &c.mul(k));
    }
    p.retain(|_, c| !c.is_zero());
}
fn times(p: &P, q: &P) -> P {
    let mut o = P::new();
    for (a, x) in p {
        for (b, y) in q {
            let mut m = a.clone();
            m.extend(b);
            m.sort();
            put(&mut o, m, &x.mul(y));
        }
    }
    o.retain(|_, c| !c.is_zero());
    o
}
fn number(k: i64) -> P {
    let mut p = P::new();
    if k != 0 {
        p.insert(vec![], Big::from(k));
    }
    p
}
/// a number as a sum of products of unknowns
fn poly(t: T, deep: bool, memo: &mut HashMap<T, P>) -> P {
    if let Some(p) = memo.get(&t) {
        return p.clone();
    }
    let n = node(t);
    let mut leaf = P::new();
    leaf.insert(vec![t], Big::from(1));
    let r = match &n.op {
        Op::Num(b) => {
            let mut p = P::new();
            if !b.is_zero() {
                p.insert(vec![], b.clone());
            }
            p
        }
        Op::Add => {
            let mut p = poly(n.a[0], deep, memo);
            plus(&mut p, &poly(n.a[1], deep, memo), &Big::from(1));
            p
        }
        Op::Mul => times(&poly(n.a[0], deep, memo), &poly(n.a[1], deep, memo)),
        Op::Mod => {
            let mut p = poly(n.a[0], deep, memo);
            let q = poly(div(n.a[0], n.a[1]), deep, memo);
            plus(&mut p, &times(&q, &poly(n.a[1], deep, memo)), &Big::from(-1));
            p
        }
        Op::App(f) if deep && &**f == "mul!" => times(&poly(n.a[0], deep, memo), &poly(n.a[1], deep, memo)),
        _ => leaf,
    };
    memo.insert(t, r.clone());
    r
}
/// for whole numbers `6x + 4y + 3 >= 0` says `3x + 2y + 1 >= 0`
fn tight(p: &P) -> P {
    let mut g = Big::from(0);
    for (m, c) in p {
        if !m.is_empty() {
            let (mut a, mut b) = (g, if c.is_neg() { c.neg() } else { c.clone() });
            while !b.is_zero() {
                let r = a.divmod(&b).expect("not 0").1;
                a = b;
                b = r;
            }
            g = a;
        }
    }
    if g.is_zero() {
        return p.clone();
    }
    let mut o = P::new();
    for (m, c) in p {
        let q = c.divmod(&g).expect("not 0").0;
        if !q.is_zero() {
            o.insert(m.clone(), q);
        }
    }
    o
}
/// A number as the checker adds it up, and the same without the factor that its parts share, for the test of both.
pub fn as_sums(t: T, deep: bool) -> (Vec<(Vec<T>, Big)>, Vec<(Vec<T>, Big)>) {
    let p = poly(t, deep, &mut HashMap::default());
    let q = tight(&p);
    (p.into_iter().collect(), q.into_iter().collect())
}
/// the bit of a number that is not below 0 at a place: of a constant its value, of a rest or quotient by a power of two that of the number itself
pub fn digit(x: T, i: usize) -> T {
    let n = node(x);
    if let Op::Num(v) = &n.op {
        return tru(v.bit(i));
    }
    if let (Op::Div | Op::Mod, Some(k)) = (&n.op, n.a.get(1).and_then(|k| val(*k))) {
        if !k.is_neg() && !k.is_zero() && k == Big::pow2(k.bits() - 1) {
            let e = k.bits() - 1;
            return if n.op == Op::Div {
                digit(n.a[0], i + e)
            } else if i < e {
                digit(n.a[0], i)
            } else {
                tru(false)
            };
        }
    }
    app("bit!", vec![x, int(i as i64)], Sort::Bool)
}
/// A bit operation of two words, bit by bit.
fn word(f: &str, a: &Big, b: &Big) -> Result<Big, String> {
    if a.is_neg() || b.is_neg() {
        return Err("a word below 0".into());
    }
    if f == "f:shr" {
        let by = b.small().filter(|b| *b <= 4096).ok_or("a shift that is too far")?;
        return Ok(a.divmod(&Big::pow2(by as usize)).expect("a power of two").0);
    }
    let of: fn(bool, bool) -> bool = match f {
        "f:and" => |x, y| x && y,
        "f:w|" => |x, y| x || y,
        "f:w^" => |x, y| x != y,
        _ => return Err("an unknown operation".into()),
    };
    let set = (0..a.bits().max(b.bits())).filter(|i| of(a.bit(*i), b.bit(*i)));
    Ok(set.fold(Big::from(0), |r, i| r.add(&Big::pow2(i))))
}
fn strip(t: T) -> (T, bool) {
    let n = node(t);
    if n.op == Op::Not {
        (n.a[0], false)
    } else {
        (t, true)
    }
}
/// What a certificate proves: these conditions do not hold together.
pub struct Theorem {
    pub from: Vec<T>,
}
pub struct Checker<'a> {
    p: &'a Proof,
    lin: HashMap<T, P>,
    deep: HashMap<T, P>,
    wit: HashMap<T, T>,
}
type Res = Result<(), String>;
impl<'a> Checker<'a> {
    fn new(p: &'a Proof) -> Checker<'a> {
        Checker { p, lin: HashMap::default(), deep: HashMap::default(), wit: HashMap::default() }
    }
    pub fn run(p: &'a Proof) -> Result<Theorem, String> {
        let need = p.needed()?;
        let mut c = Checker::new(p);
        let mut t = Theorem { from: vec![] };
        for i in need {
            let (clause, step) = &p.steps[i];
            c.step(i, clause, step).map_err(|e| p.complaint(i, &e))?;
            match step {
                Step::Given(g) => t.from.push(*g),
                _ => {}
            }
        }
        c.new_names(&t.from)?;
        Ok(t)
    }
    /// One step at the place `i` with this clause, for the test of the checker.
    pub fn alone(p: &'a Proof, i: usize, clause: &[Lit], step: &Step) -> Res {
        Checker::new(p).step(i, clause, step)
    }
    /// A witness is a name that no condition uses.
    fn new_names(&self, from: &[T]) -> Res {
        let mut used = vec![];
        let mut seen = HashSet::default();
        from.iter().for_each(|t| unknowns(*t, &mut seen, &mut used));
        match used.iter().find(|t| self.wit.contains_key(t)) {
            Some(t) => Err(format!("the witness {} stands in a condition", tshow(*t))),
            None => Ok(()),
        }
    }
    fn lit(&self, l: Lit) -> (T, bool) {
        (self.p.atoms[(l >> 1) as usize], l & 1 == 0)
    }
    /// the clause holds a formula, true or false
    fn has(&self, c: &[Lit], t: T, v: bool) -> bool {
        let (u, w) = strip(t);
        c.iter().any(|l| self.lit(*l) == (u, w == v))
    }
    /// what a literal of the clause says where it does not hold, as `.. >= 0`; `up` asks for `a - b <= ..`
    fn side(&mut self, c: &[Lit], i: usize, up: bool, split: bool, deep: bool) -> Result<P, String> {
        let (t, pos) = self.lit(*c.get(i).ok_or("place")?);
        let n = node(t);
        let one = Big::from(1);
        let neg = Big::from(-1);
        let m = if deep { &mut self.deep } else { &mut self.lin };
        let (a, b) = if n.a.len() == 2 {
            (poly(n.a[0], deep, m), poly(n.a[1], deep, m))
        } else {
            return Err("no comparison".into());
        };
        let mut p = P::new();
        match (&n.op, pos) {
            (Op::Le, false) => {
                plus(&mut p, &b, &one);
                plus(&mut p, &a, &neg);
            }
            (Op::Le, true) => {
                plus(&mut p, &a, &one);
                plus(&mut p, &b, &neg);
                plus(&mut p, &number(-1), &one);
            }
            (Op::Eq, false) if sort(n.a[0]) != Sort::Bool => {
                let (x, y) = if up { (&b, &a) } else { (&a, &b) };
                plus(&mut p, x, &one);
                plus(&mut p, y, &neg);
            }
            (Op::Eq, true) if split && sort(n.a[0]) != Sort::Bool => {
                let (x, y) = if up { (&b, &a) } else { (&a, &b) };
                plus(&mut p, x, &one);
                plus(&mut p, y, &neg);
                plus(&mut p, &number(-1), &one);
            }
            _ => return Err("a literal that says nothing of numbers".into()),
        }
        Ok(p)
    }
    fn sum(&mut self, c: &[Lit], v: &[(Big, Prem)], open: Option<(usize, bool)>) -> Res {
        let mut s = P::new();
        for (k, r) in v {
            if k.is_neg() || k.is_zero() {
                return Err("a factor that is not above 0".into());
            }
            let p = match r {
                Prem::Lit(i, up) => {
                    if let Some((j, u)) = open {
                        if j == *i && u != *up {
                            return Err("the other side".into());
                        }
                    }
                    self.side(c, *i, *up, open.map_or(false, |o| o.0 == *i), false)?
                }
                Prem::Lo(t) => self.rest(*t)?.0,
                Prem::Hi(t) => self.rest(*t)?.1,
            };
            plus(&mut s, &tight(&p), k);
        }
        if s.len() == 1 && s.get(&vec![]).map_or(false, |k| k.is_neg()) {
            Ok(())
        } else {
            Err(format!(
                "adds up to {}",
                s.iter()
                    .map(|(m, k)| format!("{}*{}", k.text(), m.iter().map(|t| tshow(*t)).collect::<Vec<_>>().join("*")))
                    .collect::<Vec<_>>()
                    .join(" + ")
            ))
        }
    }
    /// `0 <= r` and `r <= k - 1` for the remainder of a division by a constant
    fn rest(&mut self, t: T) -> Result<(P, P), String> {
        let n = node(t);
        if n.op != Op::Div {
            return Err("no quotient".into());
        }
        let k = val(n.a[1]).ok_or("no constant")?;
        let k = if k.is_neg() { k.neg() } else { k };
        if k.is_zero() {
            return Err("division by 0".into());
        }
        let r = poly(rem(n.a[0], n.a[1]), false, &mut self.lin);
        let mut h = P::new();
        put(&mut h, vec![], &k);
        plus(&mut h, &number(-1), &Big::from(1));
        plus(&mut h, &r, &Big::from(-1));
        Ok((r, h))
    }
    fn step(&mut self, at: usize, c: &[Lit], s: &Step) -> Res {
        let ok = |b: bool, e: &str| if b { Ok(()) } else { Err(e.to_string()) };
        match s {
            Step::Given(t) => ok(c.len() == 1 && self.has(c, *t, true), "not a condition"),
            Step::Gate(t) => {
                let n = node(*t);
                match &n.op {
                    Op::Tru(b) => ok(c.len() == 1 && self.has(c, *t, *b), "a constant"),
                    Op::And | Op::Or => {
                        let a = n.op == Op::And;
                        ok(
                            self.has(c, *t, !a) && n.a.iter().any(|x| self.has(c, *x, a))
                                || self.has(c, *t, a) && n.a.iter().all(|x| self.has(c, *x, !a)),
                            "a junction",
                        )
                    }
                    Op::Eq if sort(n.a[0]) == Sort::Bool => {
                        let (a, b) = (n.a[0], n.a[1]);
                        let g = |s: &Self, x: bool, y: bool| s.has(c, a, x) || s.has(c, b, y) || s.has(c, *t, x == y);
                        ok((0..4).all(|i| g(self, i & 1 == 1, i & 2 == 2)), "an equality of truths")
                    }
                    _ => Err("no gate".into()),
                }
            }
            Step::Choice(t) => {
                let n = node(*t);
                ok(
                    n.op == Op::Ite
                        && (self.has(c, n.a[0], false) && self.has(c, eq(*t, n.a[1]), true)
                            || self.has(c, n.a[0], true) && self.has(c, eq(*t, n.a[2]), true)),
                    "a choice",
                )
            }
            Step::Sum(v) => self.sum(c, v, None),
            Step::Split(i, a, b) => {
                self.sum(c, a, Some((*i, true)))?;
                self.sum(c, b, Some((*i, false)))
            }
            Step::Products(v) => self.products(c, v),
            Step::Same(a, b) => {
                let (x, y) = (node(*a), node(*b));
                if !matches!(x.op, Op::App(_)) || x.op != y.op || x.a.len() != y.a.len() || x.sort != y.sort {
                    return Err("two functions".into());
                }
                for (p, q) in x.a.iter().zip(y.a.iter()) {
                    let e = eq(*p, *q);
                    if !is_true(e) && !self.has(c, e, false) {
                        return Err("an argument".into());
                    }
                }
                if x.sort == Sort::Bool {
                    ok(
                        self.has(c, *a, true) && self.has(c, *b, false)
                            || self.has(c, *a, false) && self.has(c, *b, true),
                        "the results",
                    )
                } else {
                    ok(self.has(c, eq(*a, *b), true), "the results")
                }
            }
            Step::Instance(q, ts) => {
                let b = self.body(*q, ts)?;
                ok(self.has(c, *q, false) && self.has(c, b, true), "an instance")
            }
            Step::Witness(q, ts) => {
                for t in ts {
                    if !matches!(&node(*t).op, Op::Const(f) if f.starts_with("sk!"))
                        || *self.wit.entry(*t).or_insert(*q) != *q
                        || t.0 <= q.0
                    {
                        return Err("a witness that is not new".into());
                    }
                }
                for (i, t) in ts.iter().enumerate() {
                    if ts[..i].contains(t) {
                        return Err("one witness twice".into());
                    }
                }
                let b = self.body(*q, ts)?;
                ok(self.has(c, *q, true) && self.has(c, b, false), "a witness")
            }
            Step::DivDef(t, k) => {
                let n = node(*t);
                if !matches!(&n.op, Op::App(f) if &**f == "div!") {
                    return Err("no quotient".into());
                }
                let (a, d) = (n.a[0], n.a[1]);
                let m = rem(a, d);
                let f = match k {
                    0 => eq(a, add(mul(*t, d), m)),
                    1 => le(int(0), m),
                    _ => lt(m, d),
                };
                ok(self.has(c, lt(int(0), d), false) && self.has(c, f, true), "the definition")
            }
            Step::DivBy(t, k) => {
                let n = node(*t);
                let (a, d) = (n.a[0], n.a[1]);
                if val(*k).map_or(true, |k| k.is_zero()) {
                    return Err("no constant".into());
                }
                let f = match &n.op {
                    Op::App(f) if &**f == "div!" => div(a, *k),
                    Op::App(f) if &**f == "mod!" => rem(a, *k),
                    _ => return Err("no quotient".into()),
                };
                ok(self.has(c, eq(d, *k), false) && self.has(c, eq(*t, f), true), "the quotient")
            }
            Step::Word(t, x, y) => {
                let n = node(*t);
                let Op::App(f) = &n.op else {
                    return Err("no operation".into());
                };
                let (Some(a), Some(b)) = (val(*x), val(*y)) else {
                    return Err("no numbers".into());
                };
                if n.a.len() != 2 {
                    return Err("no operation".into());
                }
                let r = word(f, &a, &b)?;
                ok(
                    [(n.a[0], *x), (n.a[1], *y)].iter().all(|(u, k)| u == k || self.has(c, eq(*u, *k), false))
                        && self.has(c, eq(*t, num(r)), true),
                    "the word",
                )
            }
            Step::Follows(h) => {
                let mut f: HashSet<Lit> = c.iter().copied().collect();
                if h.iter().any(|x| *x as usize >= at) {
                    return Err("a step that uses a later one".into());
                }
                for (k, x) in h.iter().enumerate() {
                    let mut open: Vec<Lit> =
                        self.p.steps[*x as usize].0.iter().copied().filter(|l| !f.contains(l)).collect();
                    open.sort();
                    open.dedup();
                    match open.len() {
                        0 => return Ok(()),
                        1 => {
                            f.insert(open[0] ^ 1);
                        }
                        _ => return Err(format!("clause {k} of the reasons leaves more than one literal")),
                    }
                }
                Err("no contradiction".into())
            }
            Step::Near(t) => {
                let n = node(*t);
                let Op::App(f) = &n.op else {
                    return Err("no operation".into());
                };
                if n.a.len() != 2 {
                    return Err("no operation".into());
                }
                let (a, b, z) = (n.a[0], n.a[1], int(0));
                for x in [a, b] {
                    let g = le(z, x);
                    if !is_true(g) && !self.has(c, g, false) {
                        return Err("a word below 0".into());
                    }
                }
                let v = match &**f {
                    "f:and" => vec![le(z, *t), le(*t, a), le(*t, b)],
                    "f:w|" => vec![le(a, *t), le(b, *t), le(*t, add(a, b))],
                    "f:w^" => vec![le(z, *t), le(*t, add(a, b))],
                    _ => vec![],
                };
                ok(v.into_iter().any(|x| self.has(c, x, true)), "a bound of a word")
            }
            Step::Both(t) => {
                let n = node(*t);
                let Op::App(f) = &n.op else {
                    return Err("no operation".into());
                };
                if n.a.len() != 2 {
                    return Err("no operation".into());
                }
                let (a, b) = (n.a[0], n.a[1]);
                for x in [a, b] {
                    let g = le(int(0), x);
                    if !is_true(g) && !self.has(c, g, false) {
                        return Err("a word below 0".into());
                    }
                }
                let k = match &**f {
                    "f:w|" => -1,
                    "f:w^" => -2,
                    _ => return Err("no such word".into()),
                };
                ok(
                    self.has(c, eq(*t, add(add(a, b), mul(int(k), app("f:and", vec![a, b], Sort::Int)))), true),
                    "the sum of two words",
                )
            }
            Step::Differ(a, b, k) => {
                for x in [*a, *b] {
                    self.short(c, x, *k)?;
                }
                if !self.has(c, eq(*a, *b), true) {
                    return Err("the equality".into());
                }
                for i in 0..*k {
                    let e = eq(digit(*a, i), digit(*b, i));
                    if !is_true(e) && !self.has(c, e, false) {
                        return Err("a bit is missing".into());
                    }
                }
                Ok(())
            }
            Step::Digits(x, k) => {
                self.short(c, *x, *k)?;
                let mut t = int(0);
                for i in 0..*k {
                    t = add(t, mul(pow2(i), ite(digit(*x, i), int(1), int(0))));
                }
                ok(self.has(c, eq(*x, t), true), "the sum of the bits")
            }
            Step::Bit(t, i, open) => {
                let n = node(*t);
                let Op::App(f) = &n.op else {
                    return Err("no operation".into());
                };
                if n.a.len() != 2 {
                    return Err("no operation".into());
                }
                for x in n.a.iter() {
                    let g = le(int(0), *x);
                    if !is_true(g) && !self.has(c, g, false) {
                        return Err("a word below 0".into());
                    }
                }
                let bit = |x: T| {
                    if *open {
                        return digit(x, *i);
                    }
                    let mut x = x;
                    for _ in 0..*i {
                        x = div(x, int(2));
                    }
                    eq(rem(x, int(2)), int(1))
                };
                let (r, a, b) = (bit(*t), bit(n.a[0]), bit(n.a[1]));
                let low = le(int(0), *t);
                if self.has(c, low, true) {
                    return Ok(());
                }
                let set =
                    |s: &Self, x: T, v: bool| if is_true(x) || is_false(x) { is_true(x) != v } else { s.has(c, x, v) };
                // each combination of the bits of the arguments, with the wrong bit of the result, is excluded by the clause or is none
                ok(
                    (0..8).all(|k| {
                        let (x, y, z) = (k & 1 == 1, k & 2 == 2, k & 4 == 4);
                        let v = match &**f {
                            "f:and" => x && y,
                            "f:w|" => x || y,
                            "f:w^" => x != y,
                            _ => return false,
                        };
                        z != v || set(self, a, x) || set(self, b, y) || set(self, r, z)
                    }),
                    "a bit",
                )
            }
        }
    }
    /// the clause says that 0 <= x < 2^k
    fn short(&self, c: &[Lit], x: T, k: usize) -> Res {
        for g in [le(int(0), x), lt(x, pow2(k))] {
            if !is_true(g) && !self.has(c, g, false) {
                return Err("a word that is too long".into());
            }
        }
        Ok(())
    }
    fn body(&self, q: T, ts: &[T]) -> Result<T, String> {
        let n = node(q);
        let Op::All(v) = &n.op else {
            return Err("no property".into());
        };
        if v.len() != ts.len() {
            return Err("number of indices".into());
        }
        for (x, t) in v.iter().zip(ts) {
            if sort(*x) != sort(*t) || !node(*t).bound.is_empty() {
                return Err("an index".into());
            }
        }
        fn put(t: T, v: &[T], ts: &[T], memo: &mut HashMap<T, T>) -> T {
            if let Some(i) = v.iter().position(|x| *x == t) {
                return ts[i];
            }
            let n = node(t);
            if n.bound.is_empty() || n.a.is_empty() {
                return t;
            }
            if let Some(r) = memo.get(&t) {
                return *r;
            }
            let a = n.a.iter().map(|x| put(*x, v, ts, memo)).collect();
            let r = rebuild(&n, a);
            memo.insert(t, r);
            r
        }
        Ok(put(n.a[0], v, ts, &mut HashMap::default()))
    }
    fn products(&mut self, c: &[Lit], v: &[(Big, Src, Src)]) -> Res {
        let mut s = P::new();
        for (k, a, b) in v {
            // (what it is, whether it is an equality, whether it is known to be no less than 0)
            let mut one = |x: &Src| -> Result<(P, bool, bool), String> {
                Ok(match x {
                    Src::One => (number(1), false, true),
                    Src::Term(t) => (poly(*t, true, &mut self.deep), false, val(*t).map_or(false, |k| !k.is_neg())),
                    Src::Lit(i) => {
                        let (t, pos) = self.lit(*c.get(*i).ok_or("place")?);
                        let e = node(t).op == Op::Eq && !pos;
                        (self.side(c, *i, true, false, true)?, e, true)
                    }
                    Src::Div(t, i) => {
                        let n = node(*t);
                        if !matches!(&n.op, Op::App(f) if &**f == "div!") {
                            return Err("no quotient".into());
                        }
                        let (a, d) = (n.a[0], n.a[1]);
                        if self.lit(*c.get(*i).ok_or("place")?) != (strip(lt(int(0), d)).0, true) {
                            return Err("a divisor that may be 0".into());
                        }
                        let mut p = poly(a, true, &mut self.deep);
                        let m = Big::from(-1);
                        let q = poly(*t, true, &mut self.deep);
                        let dd = poly(d, true, &mut self.deep);
                        let r = poly(rem(a, d), true, &mut self.deep);
                        plus(&mut p, &times(&q, &dd), &m);
                        plus(&mut p, &r, &m);
                        (p, true, true)
                    }
                })
            };
            let (p, q) = (one(a)?, one(b)?);
            if !(p.1 || q.1 || p.2 && q.2 && !k.is_neg()) {
                return Err("a product of unknown sign".into());
            }
            plus(&mut s, &times(&p.0, &q.0), k);
        }
        if s.len() == 1 && s.get(&vec![]).map_or(false, |k| k.is_neg()) {
            Ok(())
        } else {
            Err(format!(
                "the products add up to {}",
                s.iter()
                    .map(|(m, k)| format!("{}*{}", k.text(), m.iter().map(|t| tshow(*t)).collect::<Vec<_>>().join("*")))
                    .collect::<Vec<_>>()
                    .join(" + ")
            ))
        }
    }
}
