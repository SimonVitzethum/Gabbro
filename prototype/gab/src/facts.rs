//! Random small programs against what `vc` derives from them: ranges, results of functions, what holds after a call or a
//! loop. A program is evaluated here, and the values at one place of the run are said to be impossible there,
//! `assert !(x == 3 && a[0] == 7);`. The state was reached, so no true fact proves that. An operation that fails in
//! the run must have been refused.
use crate::base::{doc::Doc, rng::Rng, tree::Reader, work};
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::collections::BTreeMap;
use std::sync::Arc;

type Ty = (&'static str, i128, i128, u32);
const TYPES: [Ty; 6] = [
    ("u8", 0, 255, 8),
    ("u32", 0, u32::MAX as i128, 32),
    ("u64", 0, u64::MAX as i128, 64),
    ("i32", i32::MIN as i128, i32::MAX as i128, 32),
    ("u16", 0, 65535, 16),
    ("usize", 0, u64::MAX as i128, 64),
];
const LEN: i128 = 4;

#[derive(Clone)]
enum E {
    Lit(i128),
    Var(String),
    /// Element of an array at an index below its length.
    At(String, Box<E>),
    Bin(&'static str, Box<E>, Box<E>, usize),
    As(Box<E>, usize),
    Call(usize, Vec<E>),
}
#[derive(Clone)]
enum C {
    Cmp(&'static str, E, E),
    Two(&'static str, Box<C>, Box<C>),
    Not(Box<C>),
}
#[derive(Clone)]
enum S {
    Let(String, usize, E),
    /// `let v = f(..) else { return; }` of a function that fails, or of one with an optional result.
    Else(String, usize, usize, Vec<E>, Box<E>),
    Array(String, Vec<i128>),
    Pair(String, i128, i128),
    /// A whole array or pair from another.
    Copy(String, String, bool),
    Set(String, usize, Option<&'static str>, E),
    SetAt(String, E, usize, E),
    If(C, Vec<S>, Vec<S>),
    For(String, i128, E, Vec<S>),
    While(String, i128, i128, Vec<S>),
    /// A function that changes what it borrows.
    Change(usize, String, E),
    Jump(&'static str),
    Return(E),
    Fail,
    /// A borrow for writing and the block in which it lives.
    Lent(String, Held, Vec<S>),
    /// The borrow of that name reaches another place from now on.
    Move(String, P),
    /// What the end of the block runs, or a failure alone.
    Defer(bool, Vec<S>),
    Mark(Vec<(String, usize)>, Vec<String>, Vec<String>),
}
/// A place that can be lent for writing.
#[derive(Clone)]
enum P {
    Name(String),
    At(String, E),
}
#[derive(Clone)]
enum Held {
    Plain(P),
    /// As a field of a record, beside a number.
    Record(P, i128),
    /// The elements of an array from there on.
    Part(String, i128),
    /// The result of a function that gives a part of what it borrows.
    Given(usize, String, E),
}
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Value,
    Fails,
    Optional,
    ChangesNumber,
    ChangesPair,
    ChangesArray,
}
#[derive(Clone)]
struct F {
    kind: Kind,
    params: Vec<(String, usize)>,
    result: usize,
    limits: Vec<i128>,
    body: Vec<S>,
    /// The part of `p` that it gives back as a borrow for writing.
    gives: Option<String>,
}

struct Made<'a> {
    r: &'a mut Rng,
    f: Vec<F>,
    /// Numbers, whether they may change, arrays, pairs.
    vars: Vec<(String, usize, bool)>,
    arrays: Vec<String>,
    pairs: Vec<String>,
    /// Parts of arrays with their lengths, and borrows that may move, with their type and where to.
    parts: Vec<(String, i128)>,
    moves: Vec<(String, Vec<P>)>,
    n: usize,
    loops: usize,
    kind: Kind,
    result: usize,
    marked: bool,
}

impl Made<'_> {
    fn name(&mut self, c: &str) -> String {
        self.n += 1;
        format!("{c}{}", self.n)
    }
    fn number(&mut self, t: usize) -> i128 {
        let (_, lo, hi, _) = TYPES[t];
        let small = self.r.to(12) as i128;
        match self.r.to(12) {
            0 => hi - small,
            1 => lo + small,
            2 => (1i128 << self.r.to(TYPES[t].3 as usize - 1)).min(hi),
            3 | 4 => (self.r.to(200) as i128).min(hi),
            _ => small,
        }
    }
    fn expr(&mut self, t: usize, deep: usize) -> E {
        let mine: Vec<String> = self.vars.iter().filter(|v| v.1 == t).map(|v| v.0.clone()).collect();
        if deep == 0 || self.r.x(0.25) {
            if t == 1 && !self.arrays.is_empty() && self.r.x(0.3) {
                let a = self.r.of(&self.arrays);
                return E::At(a, Box::new(self.index(LEN)));
            }
            if t == 1 && !self.parts.is_empty() && self.r.x(0.3) {
                let (a, n) = self.r.of(&self.parts);
                return E::At(a, Box::new(self.index(n)));
            }
            if t == 1 && !self.pairs.is_empty() && self.r.x(0.3) {
                let p = self.r.of(&self.pairs);
                return E::Var(format!("{p}.{}", if self.r.x(0.5) { "p" } else { "q" }));
            }
            return if mine.is_empty() || self.r.x(0.2) { E::Lit(self.number(t)) } else { E::Var(self.r.of(&mine)) };
        }
        if self.r.x(0.15) {
            if let Some(i) = self.function(|f| f.kind == Kind::Value && f.result == t) {
                return E::Call(i, self.arguments(i));
            }
        }
        if self.r.x(0.15) && !self.vars.is_empty() {
            let from = self.r.of(&self.vars).1;
            if from != t && (TYPES[from].1 >= 0 || TYPES[t].1 < 0) {
                let below = TYPES[from].1 >= TYPES[t].1 && TYPES[from].2 <= TYPES[t].2;
                let inner = self.expr(from, deep - 1);
                let limit = E::Lit((TYPES[t].2.min(TYPES[from].2)).min(127) + 1);
                if matches!(inner, E::Lit(_)) {
                    return E::Lit(self.number(t));
                }
                let inner = if below || TYPES[from].1 < 0 { inner } else { E::Bin("%", inner.into(), limit.into(), from) };
                return E::As(inner.into(), t);
            }
        }
        // most programs shall be accepted: after a refusal its condition counts as known
        let op = match self.r.to(60) {
            0 => self.r.of(&["+", "-", "*", "<<"]),
            _ => self.r.of(&["/", "%", "&", "|", "^", ">>", "+%", "-%", "*%", "+|", "-|", "+|", "-|", "%", "&"]),
        };
        let a = self.expr(t, deep - 1);
        if matches!(a, E::Lit(_)) {
            return a;
        }
        let known: Vec<String> = self.vars.iter().filter(|v| v.1 == t).map(|v| v.0.clone()).collect();
        let b = match op {
            // a divisor that only the run knows
            "/" | "%" if !known.is_empty() && self.r.x(0.3) => {
                let low = E::Bin("&", E::Var(self.r.of(&known)).into(), E::Lit(15).into(), t);
                E::Bin("+", low.into(), E::Lit(1).into(), t)
            }
            "/" | "%" | "*" => E::Lit(1 + self.r.to(9) as i128),
            "<<" | ">>" => E::Lit(self.r.to(6) as i128),
            _ => self.expr(t, deep - 1),
        };
        E::Bin(op, a.into(), b.into(), t)
    }
    fn index(&mut self, len: i128) -> E {
        let v: Vec<String> = self.vars.iter().filter(|v| v.1 == 5).map(|v| v.0.clone()).collect();
        if v.is_empty() || self.r.x(0.4) {
            return E::Lit(self.r.to(len as usize) as i128);
        }
        let i = E::Var(self.r.of(&v));
        if self.r.x(0.3) && len == LEN { i } else { E::Bin("%", i.into(), E::Lit(len).into(), 5) }
    }
    fn function(&mut self, good: impl Fn(&F) -> bool) -> Option<usize> {
        let all: Vec<usize> = (0..self.f.len()).filter(|i| good(&self.f[*i])).collect();
        (!all.is_empty()).then(|| self.r.of(&all))
    }
    /// Arguments that meet the limits of the function in most cases.
    fn arguments(&mut self, i: usize) -> Vec<E> {
        let f = self.f[i].clone();
        let of = f.params.iter().zip(&f.limits);
        of.map(|(p, most)| {
            let e = self.expr(p.1, 1);
            if *most == TYPES[p.1].2 || self.r.x(0.02) { e } else { E::Bin("%", e.into(), E::Lit(most + 1).into(), p.1) }
        })
        .collect()
    }
    fn cond(&mut self, deep: usize) -> C {
        if deep > 0 && self.r.x(0.35) {
            let (a, b) = (self.cond(deep - 1), self.cond(deep - 1));
            return if self.r.x(0.2) { C::Not(a.into()) } else { C::Two(self.r.of(&["&&", "||"]), a.into(), b.into()) };
        }
        let t = if self.vars.is_empty() { 1 } else { self.r.of(&self.vars).1 };
        let mine: Vec<String> = self.vars.iter().filter(|v| v.1 == t).map(|v| v.0.clone()).collect();
        let first = if mine.is_empty() { return self.of_pair() } else { E::Var(self.r.of(&mine)) };
        C::Cmp(self.r.of(&["==", "!=", "<", "<=", ">", ">="]), first, self.expr(t, 1))
    }
    /// Where no number is at hand.
    fn of_pair(&mut self) -> C {
        let place = match (self.pairs.first(), self.arrays.first()) {
            (Some(p), _) => E::Var(format!("{p}.p")),
            (_, Some(a)) => E::At(a.clone(), E::Lit(1).into()),
            _ => match self.parts.first() {
                Some(a) => E::At(a.0.clone(), E::Lit(0).into()),
                None => E::Lit(self.number(1)),
            },
        };
        C::Cmp("<", place, E::Lit(self.number(1)))
    }
    fn block(&mut self, n: usize, deep: usize) -> Vec<S> {
        let (v, a, p, s) = (self.vars.len(), self.arrays.len(), self.pairs.len(), self.parts.len());
        let mut o = vec![];
        for _ in 0..n {
            let s = self.stmt(deep);
            let ends = leaves(&s);
            o.push(s);
            if ends {
                break;
            }
        }
        self.vars.truncate(v);
        self.arrays.truncate(a);
        self.pairs.truncate(p);
        self.parts.truncate(s);
        o
    }
    fn mark(&self) -> S {
        let elements = self.parts.iter().flat_map(|(a, n)| (0..*n).map(move |i| (format!("{a}[{i}]"), 1)));
        let numbers = self.vars.iter().map(|v| (v.0.clone(), v.1)).chain(elements).collect();
        S::Mark(numbers, self.arrays.clone(), self.pairs.clone())
    }
    /// Places of a type that can be lent, each of another variable.
    fn places(&mut self, t: usize) -> Vec<P> {
        let mut o: Vec<P> = self.vars.iter().filter(|v| v.2 && v.1 == t).map(|v| P::Name(v.0.clone())).collect();
        if t == 1 {
            o.extend(self.pairs.iter().map(|p| P::Name(format!("{p}.p"))));
            for a in self.arrays.clone() {
                let i = self.index(LEN);
                o.push(P::At(a, i));
            }
        }
        o
    }
    /// A loop that sets a borrow to another place in some passes, and a value written through it behind.
    fn moving_loop(&mut self, own: &str, t: usize) -> Vec<S> {
        let to = self.moves.last().expect("a borrow that moves").1.clone();
        let i = self.name("i");
        self.vars.push((i.clone(), 5, false));
        self.loops += 1;
        let k = self.r.to(3);
        let mut b = self.block(k, 0);
        self.loops -= 1;
        self.vars.pop();
        if b.last().is_some_and(leaves) {
            b.pop();
        }
        let set = S::Move(own.into(), self.r.of(&to));
        let sometimes = C::Cmp(self.r.of(&["==", ">", "<"]), E::Var(i.clone()), E::Lit(self.r.to(3) as i128));
        let set = if self.r.x(0.5) { S::If(sometimes, vec![set], vec![]) } else { set };
        b.insert(self.r.to(b.len() + 1), set);
        let times = E::Lit(self.r.to(4) as i128);
        vec![S::For(i, 0, times, b), S::Set(own.into(), t, None, E::Lit(self.number(t)))]
    }
    /// A borrow and what is done while it lives. What it may reach has no other name there.
    fn lent(&mut self, deep: usize) -> Option<S> {
        let n = self.name("h");
        let t = if self.r.x(0.6) { 1 } else { self.r.to(TYPES.len()) };
        let mut to = self.places(t);
        let given: Vec<String> = self.pairs.iter().chain(&self.arrays).cloned().collect();
        let (held, names) = match self.r.to(4) {
            0 if !self.arrays.is_empty() => {
                let (a, lo) = (self.r.of(&self.arrays), self.r.to(3) as i128);
                (Held::Part(a.clone(), lo), vec![P::Name(a)])
            }
            1 if !given.is_empty() => {
                let to = self.r.of(&given);
                let kind = if self.pairs.contains(&to) { Kind::ChangesPair } else { Kind::ChangesArray };
                let i = self.function(|f| f.kind == kind && f.gives.is_some())?;
                let e = self.arguments(i).pop().unwrap();
                (Held::Given(i, to.clone(), e), vec![P::Name(to)])
            }
            k if !to.is_empty() => {
                let first = to.remove(self.r.to(to.len()));
                let other = if to.is_empty() { None } else { Some(self.r.of(&to)) };
                let all: Vec<P> = [Some(first.clone()), other].into_iter().flatten().collect();
                (if k == 2 && t == 1 { Held::Record(first, self.r.to(9) as i128) } else { Held::Plain(first) }, all)
            }
            _ => return None,
        };
        let kept = (self.vars.clone(), self.arrays.clone(), self.pairs.clone(), self.moves.clone());
        for p in &names {
            let (P::Name(p) | P::At(p, _)) = p;
            let root = p.split('.').next().unwrap().to_string();
            // A place behind another borrow goes with all of that one.
            let root = if p.starts_with('*') || p.ends_with(".k") { p.clone() } else { root };
            self.vars.retain(|v| v.0 != root);
            self.arrays.retain(|a| *a != root);
            self.pairs.retain(|a| *a != root);
        }
        self.moves.retain(|m| self.vars.iter().any(|v| v.0 == m.0));
        // An index that names what is lent is computed before, but not again when the borrow moves.
        let still = |p: &P| !matches!(p, P::At(_, E::Var(_) | E::Bin(..)));
        let own = match &held {
            Held::Part(_, lo) => {
                self.parts.push((n.clone(), LEN - lo));
                None
            }
            Held::Record(..) => {
                self.vars.push((format!("{n}.k"), 1, true));
                Some((format!("*{n}.r"), 1))
            }
            Held::Given(..) => Some((format!("*{n}"), 1)),
            Held::Plain(_) => Some((format!("*{n}"), t)),
        };
        let mut first = vec![];
        if let Some((own, t)) = own {
            self.vars.push((own.clone(), t, true));
            if names.len() > 1 && names.iter().all(still) && self.r.x(0.7) {
                self.moves.push((own.clone(), names));
                if self.r.x(0.6) {
                    first = self.moving_loop(&own, t);
                }
            }
        }
        // Borrows of borrows of borrows, now and then.
        let inside = if self.r.x(0.4) { deep } else { deep - 1 };
        let k = 1 + self.r.to(4);
        let b = first.into_iter().chain(self.block(k, inside)).collect();
        if let Held::Part(..) = held {
            self.parts.pop();
        }
        (self.vars, self.arrays, self.pairs, self.moves) = kept;
        Some(S::Lent(n, held, b))
    }
    fn stmt(&mut self, deep: usize) -> S {
        if self.marked && self.r.x(0.12) {
            return self.mark();
        }
        let free: Vec<(String, usize)> = self.vars.iter().filter(|v| v.2).map(|v| (v.0.clone(), v.1)).collect();
        match self.r.to(21) {
            16..=18 if deep > 0 => match self.lent(deep) {
                Some(s) if self.r.x(0.3) => S::For(self.name("i"), 0, E::Lit(1 + self.r.to(3) as i128), vec![s]),
                Some(s) => s,
                None => self.set(&free),
            },
            19 if !self.moves.is_empty() => {
                let (n, to) = self.r.of(&self.moves);
                S::Move(n, self.r.of(&to))
            }
            20 if deep > 0 && self.n > 0 => {
                let failing = self.kind == Kind::Fails && self.r.x(0.5);
                let plain: Vec<(String, usize)> = free.iter().filter(|v| !v.0.starts_with('*')).cloned().collect();
                let v = self.vars.len();
                let s = self.set(&plain);
                self.vars.truncate(v);
                S::Defer(failing, vec![s])
            }
            0 => {
                let n = self.name("a");
                self.arrays.push(n.clone());
                S::Array(n, (0..LEN).map(|_| self.r.to(20) as i128).collect())
            }
            1 => {
                let n = self.name("r");
                self.pairs.push(n.clone());
                S::Pair(n, self.r.to(100) as i128, self.r.to(51) as i128)
            }
            2 | 3 if deep > 0 => {
                let c = self.cond(1);
                let (n, m) = (1 + self.r.to(3), self.r.to(3));
                S::If(c, self.block(n, deep - 1), self.block(m, deep - 1))
            }
            4 | 5 if deep > 0 => {
                let v = self.name("i");
                let lo = self.r.to(3) as i128;
                let hi = E::Lit(lo + self.r.to(6) as i128);
                self.vars.push((v.clone(), 5, false));
                self.loops += 1;
                let n = 1 + self.r.to(3);
                let b = self.block(n, deep - 1);
                self.loops -= 1;
                self.vars.pop();
                S::For(v, lo, hi, b)
            }
            6 if deep > 0 && !free.is_empty() => {
                let (v, _) = self.r.of(&free);
                let by = 1 + self.r.to(4) as i128;
                let from = by + self.r.to(3) as i128;
                let at = self.vars.iter().position(|x| x.0 == v).unwrap();
                self.vars[at].2 = false;
                self.loops += 1;
                let n = 1 + self.r.to(3);
                let b = self.block(n, deep - 1);
                self.loops -= 1;
                self.vars[at].2 = true;
                S::While(v, from, by, b)
            }
            7 if self.loops > 0 && self.r.x(0.5) => S::Jump(self.r.of(&["break", "continue"])),
            7 if !self.marked && deep < 2 => match self.kind {
                Kind::Fails | Kind::Optional if self.r.x(0.6) => S::Fail,
                Kind::Value | Kind::Fails | Kind::Optional => S::Return(self.expr(self.result, 1)),
                _ => self.set(&free),
            },
            8 | 9 => {
                let want = self.r.of(&[Kind::ChangesNumber, Kind::ChangesPair, Kind::ChangesArray]);
                let Some(i) = self.function(|f| f.kind == want && f.gives.is_none()) else { return self.set(&free) };
                let t = self.f[i].params[0].1;
                let to: Vec<String> = match want {
                    Kind::ChangesNumber => {
                        let mut to: Vec<String> = free.iter().filter(|v| v.1 == t).map(|v| v.0.clone()).collect();
                        if t == 1 {
                            to.extend(self.arrays.iter().map(|a| format!("{a}[{}]", self.n % LEN as usize)));
                            to.extend(self.pairs.iter().map(|p| format!("{p}.p")));
                        }
                        to
                    }
                    Kind::ChangesPair => self.pairs.clone(),
                    _ => self.arrays.clone(),
                };
                if to.is_empty() {
                    return self.set(&free);
                }
                let e = self.arguments(i).pop().unwrap();
                S::Change(i, self.r.of(&to), e)
            }
            10 if self.marked => {
                let Some(i) = self.function(|f| matches!(f.kind, Kind::Fails | Kind::Optional)) else {
                    return self.set(&free);
                };
                let (n, t, a) = (self.name("v"), self.f[i].result, self.arguments(i));
                let other = self.expr(t, 0);
                self.vars.push((n.clone(), t, true));
                S::Else(n, t, i, a, other.into())
            }
            14 if self.arrays.len() + self.pairs.len() > 0 => {
                let array = !self.arrays.is_empty() && (self.pairs.is_empty() || self.r.x(0.5));
                let from = self.r.of(if array { &self.arrays } else { &self.pairs });
                let n = self.name(if array { "a" } else { "r" });
                if array { &mut self.arrays } else { &mut self.pairs }.push(n.clone());
                S::Copy(n, from, array)
            }
            11..=13 => {
                let t = self.r.to(TYPES.len());
                let e = self.expr(t, 2);
                let n = self.name("x");
                self.vars.push((n.clone(), t, true));
                S::Let(n, t, e)
            }
            _ => self.set(&free),
        }
    }
    fn set(&mut self, free: &[(String, usize)]) -> S {
        if !self.arrays.is_empty() && self.r.x(0.3) {
            let (a, i) = (self.r.of(&self.arrays), self.index(LEN));
            return S::SetAt(a, i, 1, self.expr(1, 1));
        }
        if !self.parts.is_empty() && self.r.x(0.4) {
            let (a, n) = self.r.of(&self.parts);
            let i = self.index(n);
            return S::SetAt(a, i, 1, self.expr(1, 1));
        }
        if !self.pairs.is_empty() && self.r.x(0.3) {
            let p = self.r.of(&self.pairs);
            if self.r.x(0.5) {
                return S::Set(format!("{p}.p"), 1, None, self.expr(1, 1));
            }
            let e = self.expr(1, 1);
            return S::Set(format!("{p}.q"), 1, None, E::Bin("%", e.into(), E::Lit(51).into(), 1));
        }
        if free.is_empty() {
            let (n, t) = (self.name("x"), self.r.to(TYPES.len()));
            let e = self.expr(t, 1);
            self.vars.push((n.clone(), t, true));
            return S::Let(n, t, e);
        }
        let (n, t) = self.r.of(free);
        let op = self.r.of(&[None, None, Some("+%"), Some("+|"), Some("-|"), None]);
        S::Set(n, t, op, self.expr(t, 1))
    }
}

/// Whether nothing runs behind a statement.
fn leaves(s: &S) -> bool {
    match s {
        S::Jump(_) | S::Return(_) | S::Fail => true,
        S::Lent(_, _, b) => b.last().is_some_and(leaves),
        _ => false,
    }
}

fn helper(r: &mut Rng, before: &[F]) -> F {
    use Kind::*;
    let kind = r.of(&[Value, Value, Value, Fails, Optional, ChangesNumber, ChangesNumber, ChangesPair, ChangesArray]);
    let changes = !matches!(kind, Value | Fails | Optional);
    let t = if matches!(kind, ChangesPair | ChangesArray) { 1 } else { r.to(TYPES.len()) };
    let result = if changes { t } else { r.to(TYPES.len()) };
    let params = vec![("p".to_string(), t), ("n".to_string(), if changes { r.to(TYPES.len()) } else { t })];
    let limits: Vec<i128> = params
        .iter()
        .map(|p| if r.x(0.5) { TYPES[p.1].2 } else { r.of(&[3, 10, 100]) })
        .enumerate()
        .map(|(i, m)| if changes && i == 0 { TYPES[params[0].1].2 } else { m })
        .collect();
    let mut m = Made {
        f: before.to_vec(),
        vars: vec![("n".into(), params[1].1, false)],
        arrays: vec![],
        pairs: vec![],
        parts: vec![],
        moves: vec![],
        n: 0,
        loops: 0,
        kind,
        result,
        marked: false,
        r,
    };
    match kind {
        ChangesNumber => m.vars.push(("*p".into(), t, true)),
        ChangesPair => m.pairs.push("p".into()),
        ChangesArray => m.arrays.push("p".into()),
        _ => m.vars.push(("p".into(), t, false)),
    }
    let n = 1 + m.r.to(3);
    let mut body = m.block(n, 2);
    if !changes && !body.last().is_some_and(leaves) {
        // names of the block are gone, so the result is one of the parameters
        body.push(S::Return(m.expr(result, 2)));
    }
    let gives = match kind {
        ChangesPair if r.x(0.5) => Some("p.p".to_string()),
        ChangesArray if r.x(0.5) => Some(format!("p[{}]", r.to(LEN as usize))),
        _ => None,
    };
    F { kind, params, result, limits, body, gives }
}

/// The whole of a program: functions, and one that is looked at.
fn program(r: &mut Rng) -> Vec<F> {
    let mut f = vec![];
    for _ in 0..2 + r.to(3) {
        let x = helper(r, &f);
        f.push(x);
    }
    let params: Vec<(String, usize)> = (0..3).map(|i| (format!("p{i}"), r.to(TYPES.len()))).collect();
    let limits = params.iter().map(|p| if r.x(0.4) { TYPES[p.1].2 } else { r.of(&[3, 10, 100]) }).collect();
    let vars = params.iter().map(|p| (p.0.clone(), p.1, false)).collect();
    let mut m = Made {
        f: f.clone(),
        vars,
        arrays: vec![],
        pairs: vec![],
        parts: vec![],
        moves: vec![],
        n: 0,
        loops: 0,
        kind: Kind::Value,
        result: 1,
        marked: true,
        r,
    };
    let mut body = vec![];
    for _ in 0..4 + m.r.to(5) {
        let s = m.stmt(2);
        let ends = leaves(&s);
        if !ends {
            body.push(s);
        }
    }
    body.push(m.mark());
    f.push(F { kind: Kind::Value, params, result: 1, limits, body, gives: None });
    f
}

// ---- the run
#[derive(Clone, Default)]
struct World {
    n: BTreeMap<String, i128>,
    a: BTreeMap<String, Vec<i128>>,
    /// Where a borrow leads: `*h3` to a place, a part of an array to the array and where it begins.
    to: BTreeMap<String, String>,
    part: BTreeMap<String, (String, usize)>,
}
impl World {
    /// `a3[1]` is an element, everything else a number.
    fn element(place: &str) -> Option<(&str, usize)> {
        let (a, i) = place.strip_suffix(']')?.split_once('[')?;
        Some((a, i.parse().ok()?))
    }
    /// The place itself, behind the borrows.
    fn real(&self, place: &str) -> String {
        if let Some(p) = self.to.get(place) {
            return self.real(p);
        }
        match Self::element(place).map(|(a, i)| (self.part.get(a), i)) {
            Some((Some((a, lo)), i)) => self.real(&format!("{a}[{}]", lo + i)),
            _ => place.into(),
        }
    }
    fn get(&self, place: &str) -> i128 {
        let place = &self.real(place)[..];
        Self::element(place).map_or_else(|| self.n[place], |(a, i)| self.a[a][i])
    }
    fn put(&mut self, place: &str, v: i128) {
        let place = &self.real(place)[..];
        match Self::element(place) {
            Some((a, i)) => self.a.get_mut(a).unwrap()[i] = v,
            None => drop(self.n.insert(place.into(), v)),
        }
    }
}
enum Stop {
    Trap,
    Fuel,
    Jump(&'static str),
    Return(Option<i128>),
}
type Res<X> = Result<X, Stop>;
struct Run<'a> {
    f: &'a [F],
    fuel: usize,
    /// The mark, by its place in memory, and the text of the state there.
    seen: Vec<(*const S, String)>,
}

fn fits(t: usize, v: i128) -> Res<i128> {
    if v < TYPES[t].1 || v > TYPES[t].2 { Err(Stop::Trap) } else { Ok(v) }
}
fn wrap(t: usize, v: i128) -> i128 {
    let (_, lo, _, w) = TYPES[t];
    v.wrapping_sub(lo).rem_euclid(1 << w) + lo
}
fn binary(op: &str, a: i128, b: i128, t: usize) -> Res<i128> {
    let (_, lo, hi, _) = TYPES[t];
    match op {
        "+" => fits(t, a + b),
        "-" => fits(t, a - b),
        "*" => fits(t, a * b),
        "/" => fits(t, a.checked_div(b).ok_or(Stop::Trap)?),
        "%" => fits(t, a.checked_rem(b).ok_or(Stop::Trap)?),
        "&" => Ok(a & b),
        "|" => Ok(a | b),
        "^" => Ok(a ^ b),
        "<<" => fits(t, a << b),
        ">>" => Ok(a >> b),
        "+%" => Ok(wrap(t, a + b)),
        "-%" => Ok(wrap(t, a - b)),
        "*%" => Ok(wrap(t, a.wrapping_mul(b))),
        "+|" => Ok((a + b).clamp(lo, hi)),
        "-|" => Ok((a - b).clamp(lo, hi)),
        _ => unreachable!("{op}"),
    }
}

impl Run<'_> {
    fn e(&mut self, e: &E, w: &World) -> Res<i128> {
        match e {
            E::Lit(v) => Ok(*v),
            E::Var(n) => Ok(w.get(n)),
            E::At(a, i) => {
                let i = self.e(i, w)?;
                self.element(a, i, w).map(|p| w.get(&p))
            }
            E::Bin(op, a, b, t) => {
                let (a, b) = (self.e(a, w)?, self.e(b, w)?);
                binary(op, a, b, *t)
            }
            E::As(a, t) => {
                let v = self.e(a, w)?;
                fits(*t, v)
            }
            E::Call(i, a) => Ok(self.call(*i, a, w)?.expect("a value")),
        }
    }
    fn call(&mut self, i: usize, a: &[E], w: &World) -> Res<Option<i128>> {
        let f = &self.f[i];
        let mut inner = World::default();
        for ((p, most), e) in f.params.iter().zip(&f.limits).zip(a) {
            let v = self.e(e, w)?;
            if v > *most {
                return Err(Stop::Trap);
            }
            inner.n.insert(p.0.clone(), v);
        }
        match self.block(&f.body, &mut inner) {
            Err(Stop::Return(v)) => Ok(v),
            Err(x) => Err(x),
            Ok(()) => unreachable!("no result"),
        }
    }
    fn c(&mut self, c: &C, w: &World) -> Res<bool> {
        Ok(match c {
            C::Cmp(op, a, b) => {
                let (a, b) = (self.e(a, w)?, self.e(b, w)?);
                match *op {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a >= b,
                }
            }
            C::Two("&&", a, b) => self.c(a, w)? && self.c(b, w)?,
            C::Two(_, a, b) => self.c(a, w)? || self.c(b, w)?,
            C::Not(a) => !self.c(a, w)?,
        })
    }
    /// The element of an array or of a part of one, if there is one.
    fn element(&self, a: &str, i: i128, w: &World) -> Res<String> {
        let len = w.part.get(a).map_or(LEN, |p| LEN - p.1 as i128);
        if (0..len).contains(&i) { Ok(format!("{a}[{i}]")) } else { Err(Stop::Trap) }
    }
    fn block(&mut self, b: &[S], w: &mut World) -> Res<()> {
        let mut end: Vec<(bool, &Vec<S>)> = vec![];
        let mut r = Ok(());
        for s in b {
            if let S::Defer(failing, d) = s {
                end.push((*failing, d));
                continue;
            }
            r = self.s(s, w);
            if r.is_err() {
                break;
            }
        }
        if matches!(r, Err(Stop::Trap | Stop::Fuel)) {
            return r;
        }
        for (failing, d) in end.into_iter().rev() {
            if !failing || matches!(r, Err(Stop::Return(None))) {
                self.block(d, w)?;
            }
        }
        r
    }
    fn place(&mut self, p: &P, w: &World) -> Res<String> {
        Ok(w.real(&match p {
            P::Name(n) => n.clone(),
            P::At(a, i) => {
                let i = self.e(i, w)?;
                self.element(a, i, w)?
            }
        }))
    }
    /// Runs a function that changes what it borrows; the place that it gives, if it does.
    fn change(&mut self, i: usize, to: &str, e: &E, w: &mut World) -> Res<Option<String>> {
        let v = self.e(e, w)?;
        let f = &self.f[i];
        if v > f.limits[1] {
            return Err(Stop::Trap);
        }
        let mut inner = World::default();
        inner.n.insert("n".into(), v);
        let names: Vec<(String, String)> = match f.kind {
            Kind::ChangesNumber => vec![("*p".into(), to.into())],
            Kind::ChangesPair => ["p", "q"].map(|x| (format!("p.{x}"), format!("{to}.{x}"))).to_vec(),
            _ => vec![],
        };
        names.iter().for_each(|(a, b)| drop(inner.n.insert(a.clone(), w.get(b))));
        if f.kind == Kind::ChangesArray {
            inner.a.insert("p".into(), w.a[to].clone());
        }
        self.block(&f.body, &mut inner)?;
        names.iter().for_each(|(a, b)| w.put(b, inner.n[a]));
        if f.kind == Kind::ChangesArray {
            w.a.insert(to.into(), inner.a["p"].clone());
        }
        Ok(f.gives.as_ref().map(|g| format!("{to}{}", &g[1..])))
    }
    fn body(&mut self, b: &[S], w: &mut World) -> Res<bool> {
        match self.block(b, w) {
            Err(Stop::Jump("break")) => Ok(false),
            Err(Stop::Jump(_)) | Ok(()) => Ok(true),
            Err(x) => Err(x),
        }
    }
    fn s(&mut self, s: &S, w: &mut World) -> Res<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Fuel)?;
        match s {
            S::Let(n, _, e) => {
                let v = self.e(e, w)?;
                w.n.insert(n.clone(), v);
            }
            S::Else(n, _, i, a, other) => {
                let v = match self.call(*i, a, w)? {
                    Some(v) => v,
                    None => self.e(other, w)?,
                };
                w.n.insert(n.clone(), v);
            }
            S::Array(n, v) => drop(w.a.insert(n.clone(), v.clone())),
            S::Pair(n, p, q) => {
                w.n.insert(format!("{n}.p"), *p);
                w.n.insert(format!("{n}.q"), *q);
            }
            S::Copy(n, from, true) => drop(w.a.insert(n.clone(), w.a[from].clone())),
            S::Copy(n, from, _) => ["p", "q"].iter().for_each(|x| {
                let v = w.n[&format!("{from}.{x}")];
                w.n.insert(format!("{n}.{x}"), v);
            }),
            S::Set(n, t, op, e) => {
                let mut v = self.e(e, w)?;
                if let Some(op) = op {
                    v = binary(op, w.get(n), v, *t)?;
                }
                if n.ends_with(".q") && v > 50 {
                    return Err(Stop::Trap);
                }
                w.put(n, v);
            }
            S::SetAt(a, i, _, e) => {
                let i = self.e(i, w)?;
                let v = self.e(e, w)?;
                let p = self.element(a, i, w)?;
                w.put(&p, v);
            }
            S::If(c, a, b) => {
                let c = self.c(c, w)?;
                self.block(if c { a } else { b }, w)?;
            }
            S::For(v, lo, hi, b) => {
                let hi = self.e(hi, w)?;
                for i in *lo..hi {
                    w.n.insert(v.clone(), i);
                    if !self.body(b, w)? {
                        break;
                    }
                }
            }
            S::While(v, from, by, b) => {
                while w.get(v) >= *from {
                    let n = w.get(v) - by;
                    w.put(v, n);
                    if !self.body(b, w)? {
                        break;
                    }
                }
            }
            S::Change(i, to, e) => drop(self.change(*i, to, e, w)?),
            S::Lent(n, held, b) => {
                match held {
                    Held::Part(a, lo) => drop(w.part.insert(n.clone(), (a.clone(), *lo as usize))),
                    Held::Plain(p) => {
                        let p = self.place(p, w)?;
                        w.to.insert(format!("*{n}"), p);
                    }
                    Held::Record(p, k) => {
                        let p = self.place(p, w)?;
                        w.to.insert(format!("*{n}.r"), p);
                        w.n.insert(format!("{n}.k"), *k);
                    }
                    Held::Given(i, to, e) => {
                        let p = self.change(*i, to, e, w)?.expect("a place");
                        w.to.insert(format!("*{n}"), p);
                    }
                }
                self.block(b, w)?;
            }
            S::Move(n, p) => {
                let p = self.place(p, w)?;
                w.to.insert(n.clone(), p);
            }
            S::Defer(..) => unreachable!("run by its block"),
            S::Jump(j) => return Err(Stop::Jump(j)),
            S::Return(e) => return Err(Stop::Return(Some(self.e(e, w)?))),
            S::Fail => return Err(Stop::Return(None)),
            S::Mark(vars, arrays, pairs) => {
                let mut t: Vec<String> = vars.iter().map(|v| format!("{} == {}", v.0, w.get(&v.0))).collect();
                for a in arrays {
                    t.extend(w.a[a].iter().enumerate().map(|(i, v)| format!("{a}[{i}] == {v}")));
                }
                for p in pairs.iter().flat_map(|p| [format!("{p}.p"), format!("{p}.q")]) {
                    t.push(format!("{p} == {}", w.n[&p]));
                }
                self.seen.push((s, t.join(" && ")));
            }
        }
        Ok(())
    }
}

// ---- the text
/// A slice is not copied by its name.
fn copies(b: &[S]) -> bool {
    b.iter().any(|s| match s {
        S::Copy(..) => true,
        S::If(_, a, b) => copies(a) || copies(b),
        S::For(_, _, _, b) | S::While(_, _, _, b) | S::Defer(_, b) => copies(b),
        S::Lent(_, h, b) => matches!(h, Held::Given(_, to, _) if to == "p") || copies(b),
        // a function before it may take an array
        S::Change(_, to, _) => to == "p",
        _ => false,
    })
}
/// Whether a borrow of that name is set again.
fn moves(b: &[S], n: &str) -> bool {
    b.iter().any(|s| match s {
        S::Move(m, _) => m == n,
        S::If(_, a, b) => moves(a, n) || moves(b, n),
        S::For(_, _, _, b) | S::While(_, _, _, b) | S::Lent(_, _, b) => moves(b, n),
        _ => false,
    })
}
struct Text {
    lines: Vec<String>,
    names: String,
    mark: Option<(*const S, String)>,
    at: usize,
}
impl Text {
    fn e(&self, e: &E) -> String {
        match e {
            E::Lit(v) if *v < 0 => format!("(0 - {})", -v),
            E::Lit(v) => v.to_string(),
            E::Var(n) => n.clone(),
            E::At(a, i) => format!("{a}[{}]", self.e(i)),
            E::Bin(op, a, b, _) => format!("({} {op} {})", self.e(a), self.e(b)),
            E::As(a, t) => format!("({} as {})", self.e(a), TYPES[*t].0),
            E::Call(i, a) => self.call(*i, a),
        }
    }
    fn call(&self, i: usize, a: &[E]) -> String {
        let a: Vec<String> = a.iter().map(|e| self.e(e)).collect();
        format!("f{i}{}({})", self.names, a.join(", "))
    }
    fn c(&self, c: &C) -> String {
        match c {
            C::Cmp(op, a, b) => format!("({} {op} {})", self.e(a), self.e(b)),
            C::Two(op, a, b) => format!("({} {op} {})", self.c(a), self.c(b)),
            C::Not(a) => format!("!{}", self.c(a)),
        }
    }
    /// A borrow of a place; behind another borrow it is that one lent on.
    fn lend(&self, p: &P) -> String {
        match p {
            P::Name(n) if n.starts_with('*') => n[1..].into(),
            P::Name(n) => format!("&mut {n}"),
            P::At(a, i) => format!("&mut {a}[{}]", self.e(i)),
        }
    }
    fn change(&self, i: usize, to: &str, e: &E) -> String {
        let lent = if to == "p" { "p".into() } else { self.lend(&P::Name(to.into())) };
        format!("f{i}{}({lent}, {})", self.names, self.e(e))
    }
    fn say(&mut self, deep: usize, t: String) {
        self.lines.push(format!("{}{t}", "    ".repeat(deep)));
    }
    fn block(&mut self, b: &[S], deep: usize, f: &F, all: &[F]) {
        for s in b {
            self.s(s, deep, f, all);
        }
    }
    fn s(&mut self, s: &S, d: usize, f: &F, all: &[F]) {
        match s {
            S::Let(n, t, e) => self.say(d, format!("let mut {n}: {} = {};", TYPES[*t].0, self.e(e))),
            S::Else(n, t, i, a, other) => {
                let (call, other, t) = (self.call(*i, a), self.e(other), TYPES[*t].0);
                if all[*i].kind == Kind::Fails {
                    return self.say(d, format!("let mut {n}: {t} = ({call} else {other});"));
                }
                self.say(d, format!("let mut {n}: {t} = {other};"));
                self.say(d, format!("if let .some(got) = {call} {{ {n} = got; }}"));
            }
            S::Array(n, v) => {
                let v: Vec<String> = v.iter().map(|x| x.to_string()).collect();
                self.say(d, format!("let mut {n}: [{LEN}]u32 = [{}];", v.join(", ")));
            }
            S::Pair(n, p, q) => self.say(d, format!("let mut {n} = Pair{}(p: {p}, q: {q});", self.names)),
            // `p` is a borrow in a function that changes it
            S::Copy(n, from, _) => {
                let star = if from == "p" { "*" } else { "" };
                self.say(d, format!("let mut {n} = {star}{from};"));
            }
            S::Set(n, _, op, e) => self.say(d, format!("{n} {}= {};", op.unwrap_or(""), self.e(e))),
            S::SetAt(a, i, _, e) => self.say(d, format!("{a}[{}] = {};", self.e(i), self.e(e))),
            S::If(c, a, b) => {
                self.say(d, format!("if {} {{", self.c(c)));
                self.block(a, d + 1, f, all);
                if !b.is_empty() {
                    self.say(d, "} else {".into());
                    self.block(b, d + 1, f, all);
                }
                self.say(d, "}".into());
            }
            S::For(v, lo, hi, b) => {
                self.say(d, format!("for {v} in {lo} ..< {} {{", self.e(hi)));
                self.block(b, d + 1, f, all);
                self.say(d, "}".into());
            }
            S::While(v, from, by, b) => {
                self.say(d, format!("while {v} >= {from} {{"));
                self.say(d + 1, format!("{v} -= {by};"));
                self.block(b, d + 1, f, all);
                self.say(d, "}".into());
            }
            S::Change(i, to, e) => {
                let call = self.change(*i, to, e);
                self.say(d, format!("{call};"));
            }
            S::Lent(n, held, b) => {
                let (word, v) = match held {
                    Held::Plain(p) if moves(b, &format!("*{n}")) => ("let mut", self.lend(p)),
                    Held::Plain(p) => ("let", self.lend(p)),
                    Held::Record(p, k) => ("let mut", format!("Held{}(r: {}, k: {k})", self.names, self.lend(p))),
                    Held::Part(a, lo) => ("let", format!("&mut {a}[{lo} ..< {LEN}]")),
                    Held::Given(i, to, e) => ("let", self.change(*i, to, e)),
                };
                self.say(d, "{".into());
                self.say(d + 1, format!("{word} {n} = {v};"));
                self.block(b, d + 1, f, all);
                self.say(d, "}".into());
            }
            S::Move(n, p) => self.say(d, format!("{} = {};", &n[1..], self.lend(p))),
            S::Defer(failing, b) => {
                self.say(d, if *failing { "defer else {".into() } else { "defer {".into() });
                self.block(b, d + 1, f, all);
                self.say(d, "}".into());
            }
            S::Jump(j) => self.say(d, format!("{j};")),
            S::Return(e) => {
                let e = self.e(e);
                self.say(d, if f.kind == Kind::Optional { format!("return .some({e});") } else { format!("return {e};") });
            }
            S::Fail if f.kind == Kind::Fails => self.say(d, "fail Outside();".into()),
            S::Fail => self.say(d, "return .none;".into()),
            S::Mark(..) => {
                let Some((_, t)) = self.mark.clone().filter(|m| std::ptr::eq(m.0, s)) else { return };
                self.say(d, format!("assert !({t});"));
                self.at = self.lines.len();
            }
        }
    }
    fn program(&mut self, all: &[F]) {
        self.say(0, format!("record Pair{} {{ p: u32; q: u32 in 0 ..= 50; }}", self.names));
        self.say(0, format!("record Held{} {{ r: &mut u32; k: u32; }}", self.names));
        for (i, f) in all.iter().enumerate() {
            let last = i + 1 == all.len();
            let slice = f.kind == Kind::ChangesArray && i % 2 == 1 && !copies(&f.body);
            let own = match f.kind {
                Kind::ChangesNumber => Some(format!("p: &mut {}", TYPES[f.params[0].1].0)),
                Kind::ChangesPair => Some(format!("p: &mut Pair{}", self.names)),
                Kind::ChangesArray if slice => Some("p: &mut []u32".into()),
                Kind::ChangesArray => Some(format!("p: &mut [{LEN}]u32")),
                _ => None,
            };
            let mut params: Vec<String> = f.params.iter().map(|p| format!("{}: {}", p.0, TYPES[p.1].0)).collect();
            let changes = own.is_some();
            own.into_iter().for_each(|o| params[0] = o);
            let limits: Vec<String> = (0..f.params.len())
                .filter(|i| f.limits[*i] != TYPES[f.params[*i].1].2 && !(changes && *i == 0))
                .map(|i| format!("{} <= {}", f.params[i].0, f.limits[i]))
                .collect();
            let mut limits = limits;
            limits.extend(slice.then(|| format!("p.len == {LEN}")));
            let t = TYPES[f.result].0;
            let result = match f.kind {
                _ if f.gives.is_some() => " -> &mut u32 from p".into(),
                _ if last || changes => String::new(),
                Kind::Value => format!(" -> {t}"),
                Kind::Fails => format!(" -> {t} else Outside"),
                _ => format!(" -> optional[{t}]"),
            };
            let limits = if limits.is_empty() { String::new() } else { format!(" requires {}", limits.join(" && ")) };
            let head = format!("fn f{i}{}({}){result}{limits} {{", self.names, params.join(", "));
            self.say(0, if last { format!("pub {head}") } else { head });
            self.block(&f.body, 1, f, all);
            if let Some(g) = &f.gives {
                self.say(1, format!("return &mut {g};"));
            }
            self.say(0, "}".into());
        }
    }
}

struct One {
    /// Lines of the program in its file, and that of the claim, 0 where an operation fails in the run.
    from: usize,
    to: usize,
    at: usize,
}

const EACH: usize = 6;

/// With `beside` the claim is about a state that differs in one value, which most runs never reach.
fn file((seed, beside): (u64, bool)) -> (File, Vec<One>) {
    let mut r = Rng(seed);
    let mut t = Text { lines: vec![], names: String::new(), mark: None, at: 0 };
    let mut all = vec![];
    while all.len() < EACH {
        let f = program(&mut r);
        let main = f.last().unwrap();
        let mut found = None;
        for _ in 0..30 {
            let mut w = World::default();
            for (p, most) in main.params.iter().zip(&main.limits) {
                let (_, lo, hi, _) = TYPES[p.1];
                let v = [lo, hi, r.to(4) as i128, r.to(101) as i128, r.next() as i128][r.to(5)];
                w.n.insert(p.0.clone(), v.clamp(lo, (*most).min(hi)));
            }
            let mut run = Run { f: &f, fuel: 3000, seen: vec![] };
            match run.block(&main.body, &mut w) {
                Err(Stop::Trap) if run.seen.is_empty() => found = found.or(Some(None)),
                Err(Stop::Fuel) => {}
                _ if run.seen.is_empty() => {}
                _ => {
                    let m = r.of(&run.seen);
                    found = Some(Some(m));
                    break;
                }
            }
        }
        let Some(mut mark) = found else { continue };
        if beside {
            let Some((_, t)) = &mut mark else { continue };
            let (rest, last) = t.rsplit_once(" == ").unwrap_or(("", "0"));
            let last: i128 = last.parse().unwrap();
            *t = format!("{rest} == {}", if last > 0 { last - 1 } else { 1 });
        }
        let fails = mark.is_none();
        (t.names, t.mark, t.at) = (format!("_{}", all.len()), mark, 0);
        let from = t.lines.len() + 1;
        t.program(&f);
        all.push(One { from, to: t.lines.len(), at: if fails { 0 } else { t.at } });
    }
    ((format!("facts{seed}.gab"), t.lines.join("\n") + "\n"), all)
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, n: std::ops::Range<u64>) -> bool {
    let good = compare(d, reader, n.clone().map(|i| (seed * 1_000_000 + i, false)).collect());
    compare(d, reader, n.step_by(4).map(|i| (seed * 1_000_000 + i, true)).collect());
    good
}

fn compare(d: &Doc, reader: &Arc<Reader>, seeds: Vec<(u64, bool)>) -> bool {
    let beside = seeds[0].1;
    let made = work::each(seeds, file);
    let (files, ones): (Vec<File>, Vec<Vec<One>>) = made.into_iter().unzip();
    if let Ok(dir) = std::env::var("KEEP") {
        files.iter().for_each(|f| std::fs::write(format!("{dir}/{}", f.0), &f.1).expect("a file"));
    }
    let vc = Flags { files_only: true, ..Flags::default() };
    let q = Request { files, passes: vec!["sem".into(), "vc".into()], vc };
    let reports = check::run(d, reader, &q);
    let mut lines: BTreeMap<&str, Vec<(usize, &str, bool)>> = BTreeMap::new();
    for r in &reports {
        for x in &r.refusals {
            lines.entry(x.file).or_default().push((x.line, x.name, r.pass == "sem"));
        }
    }
    let mut unclear = 0;
    let (mut wrong, mut unread, mut claims, mut fails) = (0, 0, 0, 0);
    for ((name, text), ones) in q.files.iter().zip(&ones) {
        let mine = lines.get(name.as_str()).cloned().unwrap_or_default();
        for o in ones {
            let here: Vec<_> = mine.iter().filter(|l| l.0 >= o.from && l.0 <= o.to).collect();
            if let Some(l) = here.iter().find(|l| l.2) {
                unread += 1;
                if unread <= 3 {
                    println!("not read, {name}:{} {}: {}", l.0, l.1, text.lines().nth(l.0 - 1).unwrap_or(""));
                }
                continue;
            }
            let met = if o.at == 0 { !here.is_empty() } else { here.iter().any(|l| l.0 == o.at) };
            (claims, fails) = (claims + usize::from(o.at > 0), fails + usize::from(o.at == 0));
            if beside {
                wrong += usize::from(!met && here.is_empty());
                continue;
            }
            if !met {
                if o.at > 0 && !here.is_empty() {
                    unclear += 1;
                    continue;
                }
                wrong += 1;
                if wrong <= 3 {
                    let part: Vec<&str> = text.lines().skip(o.from - 1).take(o.to + 1 - o.from).collect();
                    println!("WRONG {name}:{}\n{}", o.at, part.join("\n"));
                }
            }
        }
    }
    if beside {
        println!("{claims} states beside those that were reached, {wrong} of them excluded by the facts");
        return true;
    }
    reports.iter().for_each(|r| println!("{} {}", r.pass, r.summary));
    println!("{claims} states that were reached, {fails} operations that fail, {wrong} not seen; {unclear} behind another refusal, {unread} not read");
    wrong == 0 && unread * 20 < claims
}
