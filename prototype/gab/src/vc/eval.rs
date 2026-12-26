//! What a formula is under given values: exact numbers, functions as tables. It decides nothing; both the search and the last word on
//! "it is false" ask it.
use super::{num::*, step::Count, term::*};
use crate::vc::fast::HashMap;
use std::{cell::RefCell, rc::Rc};
pub struct Table {
    pub rows: Vec<(Vec<N>, N, T)>,
    pub at: HashMap<Vec<N>, usize>,
}
#[derive(Default)]
pub struct Model {
    pub c: HashMap<T, N>,
    pub f: HashMap<(Rc<str>, usize), Table>,
    memo: RefCell<HashMap<T, N>>,
    far: RefCell<HashMap<(Rc<str>, Vec<N>), N>>,
    /// Terms computed, pairs of arguments compared.
    pub terms: Count,
    pub pairs: Count,
}
/// a place where a property is asked: its value and a term that has it
pub type Spot = (N, T);
fn b(x: bool) -> N {
    if x {
        ONE
    } else {
        ZERO
    }
}
/// A bit operation of two words; of numbers below 0 nothing is said (`word::signed` never asks for them).
fn word(f: &str, x: &N, y: &N) -> Option<N> {
    if x.sgn() < 0 || y.sgn() < 0 {
        return None;
    }
    if f == "f:shr" {
        return Some(match y {
            N::S(k @ 0..=4096) => x.divmod(&N::of(&super::big::Big::pow2(*k as usize))).0,
            _ => ZERO,
        });
    }
    let of = |u: i128, v: i128| match f {
        "f:and" => u & v,
        "f:w|" => u | v,
        _ => u ^ v,
    };
    let (mut x, mut y, m) = (x.clone(), y.clone(), N::S(1 << 32));
    let (mut r, mut p) = (ZERO, ONE);
    while !(x.is0() && y.is0()) {
        let ((a, N::S(u)), (c, N::S(v))) = (x.divmod(&m), y.divmod(&m)) else {
            return None;
        };
        r = r.add(&p.mul(&N::S(of(u, v))));
        p = p.mul(&m);
        (x, y) = (a, c);
    }
    Some(r)
}
pub fn is_exact(f: &str) -> bool {
    matches!(f, "mul!" | "div!" | "mod!" | "f:and" | "f:w|" | "f:w^" | "f:shr") || f.starts_with("f:mulw:")
}
/// the true value of an operation that the arithmetic knows only by some facts
pub fn exact(f: &str, a: &[N]) -> Option<N> {
    match f {
        "mul!" => Some(a[0].mul(&a[1])),
        "div!" if !a[1].is0() => Some(a[0].divmod(&a[1]).0),
        "mod!" if !a[1].is0() => Some(a[0].divmod(&a[1]).1),
        "f:and" | "f:w|" | "f:w^" | "f:shr" => word(f, &a[0], &a[1]),
        _ => f.strip_prefix("f:mulw:").and_then(|t| wrapped(t, a[0].mul(&a[1]))),
    }
}
/// The number of the type that equals `x` modulo two to the width.
fn wrapped(ty: &str, x: N) -> Option<N> {
    let w = super::prog::width(ty);
    let all = N::of(&super::big::Big::pow2(w));
    let half = N::of(&super::big::Big::pow2(w - 1));
    let r = x.divmod(&all).1;
    Some(if ty.starts_with('i') && r.sub(&half).sgn() >= 0 { r.sub(&all) } else { r })
}
impl Model {
    /// adds what a use of a function has as value; the other use where two with the same arguments differ
    pub fn put(&mut self, t: T, args: Vec<N>, v: N) -> Option<T> {
        let n = node(t);
        let Op::App(f) = &n.op else {
            return None;
        };
        self.pairs.add(args.len());
        let e = self.f.entry((f.clone(), args.len())).or_insert_with(|| Table { rows: vec![], at: HashMap::default() });
        if let Some(i) = e.at.get(&args) {
            let r = &e.rows[*i];
            return if r.1 == v { None } else { Some(r.2) };
        }
        e.at.insert(args.clone(), e.rows.len());
        e.rows.push((args, v, t));
        None
    }
    pub fn truth(&self, t: T) -> bool {
        self.ev(t) == ONE
    }
    pub fn ev(&self, t: T) -> N {
        self.at(t, &[])
    }
    pub fn at(&self, t: T, env: &[(T, N)]) -> N {
        let n = node(t);
        match &n.op {
            Op::Num(b) => return N::of(b),
            Op::Tru(v) => return b(*v),
            Op::Const(_) => return self.c.get(&t).cloned().unwrap_or(ZERO),
            Op::Bound(_) => return env.iter().rev().find(|e| e.0 == t).map_or(ZERO, |e| e.1.clone()),
            _ => {}
        }
        let ground = n.bound.is_empty();
        if ground {
            if let Some(v) = self.memo.borrow().get(&t) {
                return v.clone();
            }
        }
        self.terms.add(1);
        let e = |i: usize| self.at(n.a[i], env);
        let r = match &n.op {
            Op::App(_) if ground && self.c.contains_key(&t) => self.c[&t].clone(),
            Op::App(f) => {
                let a: Vec<N> = (0..n.a.len()).map(e).collect();
                self.call(f, a)
            }
            Op::Add => e(0).add(&e(1)),
            Op::Mul => e(0).mul(&e(1)),
            Op::Div => e(0).divmod(&e(1)).0,
            Op::Mod => e(0).divmod(&e(1)).1,
            Op::Le => b(e(0) <= e(1)),
            Op::Eq => b(e(0) == e(1)),
            Op::Not => b(e(0).is0()),
            Op::Ite => {
                if e(0) == ONE {
                    e(1)
                } else {
                    e(2)
                }
            }
            Op::And => b((0..n.a.len()).all(|i| e(i) == ONE)),
            Op::Or => b((0..n.a.len()).any(|i| e(i) == ONE)),
            Op::All(v) => b(self.broken(t, v, n.a[0], env, 1).is_empty()),
            _ => ZERO,
        };
        if ground {
            self.memo.borrow_mut().insert(t, r.clone());
        }
        r
    }
    fn call(&self, f: &Rc<str>, a: Vec<N>) -> N {
        let tab = self.f.get(&(f.clone(), a.len()));
        if let Some(t) = tab {
            if let Some(i) = t.at.get(&a) {
                return t.rows[*i].1.clone();
            }
        }
        if let Some(v) = exact(f, &a) {
            self.terms.add(if f.starts_with("f:") { v.big().bits() } else { 0 });
            return v;
        }
        let Some(t) = tab else {
            return ZERO;
        };
        let key = (f.clone(), a);
        if let Some(v) = self.far.borrow().get(&key) {
            return v.clone();
        }
        let a = &key.1;
        // as at the nearest place below, where all other arguments are the same, or at the first above
        let mut best: Option<(usize, bool, N, usize)> = None;
        self.pairs.add(t.rows.len() * a.len());
        for (i, r) in t.rows.iter().enumerate() {
            let same = a.iter().zip(&r.0).filter(|(x, y)| x == y).count();
            let k = a.iter().zip(&r.0).position(|(x, y)| x != y).expect("differs");
            let d = a[k].sub(&r.0[k]);
            let up = d.sgn() < 0;
            let d = d.abs();
            if best.as_ref().map_or(true, |b| same > b.0 || same == b.0 && (b.1 && !up || b.1 == up && d < b.2)) {
                best = Some((same, up, d, i));
            }
        }
        let v = best.map_or(ZERO, |b| t.rows[b.3].1.clone());
        self.far.borrow_mut().insert(key, v.clone());
        v
    }
    /// places where a property fails: first at the terms the functions are used at and at the bounds, then beside them
    pub fn broken(&self, _q: T, v: &[T], body: T, env: &[(T, N)], most: usize) -> Vec<Vec<Spot>> {
        let spots: Vec<Vec<Spot>> = v
            .iter()
            .map(|x| {
                let mut o = vec![];
                self.spots(body, *x, env, &mut o);
                if o.is_empty() {
                    o.push((ZERO, if sort(*x) == Sort::Bool { tru(false) } else { int(0) }));
                }
                o
            })
            .collect();
        let mut out = vec![];
        for tier in 0..2 {
            let s: Vec<Vec<Spot>> = spots
                .iter()
                .zip(v)
                .map(|(s, x)| {
                    let mut o: Vec<Spot> = vec![];
                    let mut seen = crate::vc::fast::HashSet::default();
                    for (k, t) in s {
                        if seen.insert(k.clone()) {
                            o.push((k.clone(), *t));
                        }
                    }
                    if tier == 1 && sort(*x) == Sort::Int {
                        for (k, t) in s {
                            for d in [1, -1] {
                                let k = k.add(&N::S(d));
                                if seen.insert(k.clone()) {
                                    o.push((k, add(*t, int(d as i64))));
                                }
                            }
                        }
                    }
                    o
                })
                .collect();
            if s.iter().map(|x| x.len()).product::<usize>() > 60_000 {
                return out;
            }
            // over a large grid the body is compiled once and read under four assignments at a
            // time; every candidate it names is still checked by `at` here before it counts
            if s.iter().map(|x| x.len()).product::<usize>() >= 64 {
                if let Some(found) = self.broken_lanes(body, v, env, &s, most) {
                    out.extend(found);
                    if !out.is_empty() {
                        return out;
                    }
                    continue;
                }
            }
            let mut i = vec![0; v.len()];
            'all: loop {
                let mut e = env.to_vec();
                for (k, x) in v.iter().enumerate() {
                    e.push((*x, s[k][i[k]].0.clone()));
                }
                if self.at(body, &e).is0() {
                    out.push(i.iter().enumerate().map(|(k, j)| s[k][*j].clone()).collect());
                    if out.len() >= most {
                        return out;
                    }
                }
                let mut k = 0;
                loop {
                    i[k] += 1;
                    if i[k] < s[k].len() {
                        break;
                    }
                    i[k] = 0;
                    k += 1;
                    if k == v.len() {
                        break 'all;
                    }
                }
            }
            if !out.is_empty() {
                return out;
            }
        }
        out
    }
    /// The same enumeration as the odometer in `broken`, four assignments per lane evaluation, in
    /// the same order and stopped at the same count. `None` where the body does not compile to
    /// lanes; the caller then takes the scalar way. A candidate counts only where `at` agrees.
    fn broken_lanes(&self, body: T, v: &[T], env: &[(T, N)], s: &[Vec<Spot>], most: usize) -> Option<Vec<Vec<Spot>>> {
        let mut vars: Vec<(T, super::flat::Iv)> = vec![];
        for k in 0..v.len() {
            let values: Vec<N> = s[k].iter().map(|sp| sp.0.clone()).collect();
            vars.push((v[k], super::flat::range_of(&values)?));
        }
        let flat = super::flat::Flat::compile(body, &vars, &self.c, env)?;
        let lens: Vec<usize> = s.iter().map(|x| x.len()).collect();
        let total: usize = lens.iter().product();
        let small = |n: &N| match n {
            N::S(x) if *x >= i64::MIN as i128 && *x <= i64::MAX as i128 => Some(*x as i64),
            _ => None,
        };
        let mut out: Vec<Vec<Spot>> = vec![];
        let mut slots = vec![[0i64; 4]; v.len()];
        let mut scratch: Vec<[i64; 4]> = vec![];
        let mut idx = 0usize;
        'groups: while idx < total {
            let group = (total - idx).min(4);
            let mut each: Vec<Vec<usize>> = vec![vec![]; v.len()];
            for lane in 0..group {
                let mut t = idx + lane;
                for k in 0..v.len() {
                    each[k].push(t % lens[k]);
                    t /= lens[k];
                }
            }
            for k in 0..v.len() {
                for lane in 0..group {
                    slots[k][lane] = small(&s[k][each[k][lane]].0)?;
                }
                for lane in group..4 {
                    // lanes past the group repeat the first, so no value outside the ranges is read
                    slots[k][lane] = slots[k][0];
                }
            }
            flat.eval4(&slots, &mut scratch);
            let root = flat.root(&scratch);
            for lane in 0..group {
                if root[lane] == 0 {
                    let mut e = env.to_vec();
                    for k in 0..v.len() {
                        e.push((v[k], s[k][each[k][lane]].0.clone()));
                    }
                    if self.at(body, &e).is0() {
                        out.push((0..v.len()).map(|k| s[k][each[k][lane]].clone()).collect());
                        if out.len() >= most {
                            break 'groups;
                        }
                    }
                }
            }
            idx += group;
        }
        Some(out)
    }
    fn spots(&self, t: T, x: T, env: &[(T, N)], o: &mut Vec<Spot>) {
        let n = node(t);
        let Op::Bound(me) = node(x).op else {
            return;
        };
        if !n.bound.contains(&me) {
            return;
        }
        match &n.op {
            Op::App(f) => {
                if let Some(tab) = self.f.get(&(f.clone(), n.a.len())) {
                    for (i, a) in n.a.iter().enumerate() {
                        if node(*a).bound.contains(&me) {
                            for r in &tab.rows {
                                let y = node(r.2).a[i];
                                self.solve(*a, x, (r.0[i].clone(), y), env, o);
                            }
                        }
                    }
                }
            }
            Op::Le | Op::Eq => {
                let (p, q) = (n.a[0], n.a[1]);
                for (p, q) in [(p, q), (q, p)] {
                    if node(q).bound.is_empty() {
                        self.solve(p, x, (self.ev(q), q), env, o);
                    }
                }
            }
            _ => {}
        }
        for c in n.a.iter() {
            self.spots(*c, x, env, o);
        }
    }
    /// the values of x with e == v
    fn solve(&self, e: T, x: T, v: Spot, env: &[(T, N)], o: &mut Vec<Spot>) {
        self.pairs.add(1);
        if e == x {
            o.push(v);
            return;
        }
        if o.len() > 4000 {
            return;
        }
        let n = node(e);
        match &n.op {
            Op::Add => {
                let (a, c) = (n.a[0], n.a[1]);
                for (a, c) in [(a, c), (c, a)] {
                    if node(c).bound.is_empty() {
                        return self.solve(a, x, (v.0.sub(&self.ev(c)), sub(v.1, c)), env, o);
                    }
                }
            }
            Op::Mul => {
                if let Some(k) = val(n.a[0]) {
                    let k = N::of(&k);
                    let (q, r) = v.0.divmod(&k);
                    if r.is0() || !matches!(sort(x), Sort::V) {
                        self.solve(n.a[1], x, (q, div(v.1, n.a[0])), env, o);
                    }
                }
            }
            Op::Div => {
                if let Some(k) = small(n.a[1]) {
                    if k > 0 && k <= 4 {
                        for d in 0..k {
                            self.solve(
                                n.a[0],
                                x,
                                (v.0.mul(&N::S(k as i128)).add(&N::S(d as i128)), add(mul(n.a[1], v.1), int(d))),
                                env,
                                o,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

impl Model {
    /// A copy without the memo tables: what the values say is unchanged
    /// (the memos only remember evaluations), for the question cache.
    pub fn fork(&self) -> Model {
        Model {
            c: self.c.clone(),
            f: self.f.iter().map(|(k, t)| (k.clone(), Table { rows: t.rows.clone(), at: t.at.clone() })).collect(),
            memo: RefCell::new(Default::default()),
            far: RefCell::new(Default::default()),
            terms: { let c = Count::default(); c.add(self.terms.get()); c },
            pairs: { let c = Count::default(); c.add(self.pairs.get()); c },
        }
    }
}
