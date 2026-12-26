//! The search of section 22.7 for one condition: values that make its formulas true, or a proof that there are none.
use super::{cert::*, eval::*, num::*, simplex::*, step::Steps, term::*};
use std::collections::BTreeMap;
use crate::vc::fast::{HashMap, HashSet};
const NONE: u32 = u32::MAX;
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum End {
    Holds,
    False,
    /// the steps are used up
    Steps,
    /// values were found, and only the true value of a product or of a word excludes them
    Form,
    /// values were found that only a given fact excludes, which gave no more instances
    Mixed,
}
#[derive(Clone)]
enum Kind {
    Truth,
    /// the variable, its bound, whether it is an upper one
    Le(u32, N, bool),
    /// the value, and whether the sum stands with the other sign
    Eq(u32, N, bool),
}
struct Mark {
    trail: usize,
    sx: usize,
    jp: usize,
    dh: usize,
    uh: usize,
}
/// The comparisons of one sum with a number, by that number.
#[derive(Default)]
struct On {
    at: BTreeMap<N, Vec<u32>>,
    /// Those that the bounds had decided when they were made; every new bound looks at them.
    outside: Vec<u32>,
}
impl On {
    /// What a bound that moves to `v` can decide, in the order in which it was made: what it passes.
    fn reached(&self, up: bool, v: &N, old: Option<&N>) -> Vec<u32> {
        use std::ops::Bound::{Included, Unbounded};
        let far = old.map_or(Unbounded, Included);
        let range = if up { (Included(v), far) } else { (far, Included(v)) };
        let mut o: Vec<u32> = self.at.range::<N, _>(range).flat_map(|x| x.1.iter().copied()).collect();
        o.extend(&self.outside);
        o.sort_unstable();
        o.dedup();
        o
    }
}

pub struct Dec {
    atoms: Vec<T>,
    var: HashMap<T, u32>,
    kind: Vec<Kind>,
    val: Vec<i8>,
    lev: Vec<u32>,
    why: Vec<u32>,
    pos: Vec<u32>,
    unit: Vec<u32>,
    trail: Vec<Lit>,
    marks: Vec<Mark>,
    qh: usize,
    th: usize,
    cl: Vec<Vec<Lit>>,
    steps: Vec<(Vec<Lit>, Step)>,
    occ: Vec<Vec<u32>>,
    roots: Vec<u32>,
    jp: usize,
    units: Vec<u32>,
    uh: usize,
    seen: Vec<bool>,
    pub sx: Simplex,
    pub lv: HashMap<T, u32>,
    leaves: Vec<(T, u32)>,
    forms: HashMap<Vec<(u32, N)>, u32>,
    on: Vec<On>,
    defs: Vec<(T, u32, N, N, bool)>,
    def_at: HashMap<u32, usize>,
    dh: usize,
    done: HashSet<T>,
    pub apps: Vec<T>,
    wits: HashSet<T>,
    cuts: usize,
    /// How often a number was a fraction.
    tries: HashMap<T, usize>,
    pub core: HashSet<T>,
    parts: Vec<Vec<u32>>,
    whose: HashMap<u32, u32>,
    pub broken: Option<u32>,
    pub settled: HashSet<(T, T, T)>,
    pub trace: bool,
    terms: Vec<Option<T>>,
    insts: HashSet<(T, Vec<T>)>,
    pub lemmas: HashSet<Vec<Lit>>,
    epoch: u32,
    visit: Vec<u32>,
    pub model: Option<Model>,
    pub(crate) choice_cache: HashMap<T, bool>,
    pub(crate) uses_cache: HashMap<String, (usize, Vec<(T, T, T)>)>,
    /// How often `open` was entered, and how often the products were asked for (counting only).
    pub open_calls: usize,
    pub prod_calls: usize,
    pub steps_done: Steps,
    pub limit: usize,
    pub given: Vec<T>,
    pub note: String,
}
fn lcm(a: &N, b: &N) -> N {
    a.divmod(&a.gcd(b)).0.mul(b)
}
impl Dec {
    pub fn new(limit: usize) -> Dec {
        Dec {
            atoms: vec![],
            var: HashMap::default(),
            kind: vec![],
            val: vec![],
            lev: vec![],
            why: vec![],
            pos: vec![],
            unit: vec![],
            trail: vec![],
            marks: vec![],
            qh: 0,
            th: 0,
            cl: vec![],
            steps: vec![],
            occ: vec![],
            roots: vec![],
            jp: 0,
            units: vec![],
            uh: 0,
            seen: vec![],
            sx: Simplex::default(),
            lv: HashMap::default(),
            leaves: vec![],
            forms: HashMap::default(),
            on: vec![],
            defs: vec![],
            def_at: HashMap::default(),
            dh: 0,
            done: HashSet::default(),
            apps: vec![],
            wits: HashSet::default(),
            cuts: 0,
            tries: HashMap::default(),
            core: HashSet::default(),
            parts: vec![],
            whose: HashMap::default(),
            broken: None,
            settled: HashSet::default(),
            trace: super::solve::qlog() == "4",
            choice_cache: HashMap::default(),
            uses_cache: HashMap::default(),
            terms: vec![],
            insts: HashSet::default(),
            lemmas: HashSet::default(),
            epoch: 0,
            visit: vec![],
            model: None,
            open_calls: 0,
            prod_calls: 0,
            steps_done: Steps::default(),
            limit,
            given: vec![],
            note: String::new(),
        }
    }
    fn level(&self) -> u32 {
        self.marks.len() as u32
    }
    pub fn is(&self, l: Lit) -> i8 {
        let v = self.val[(l >> 1) as usize];
        if l & 1 == 1 {
            -v
        } else {
            v
        }
    }
    // ---- numbers
    /// a sum over the variables of the table and a number
    fn lin(&mut self, t: T, k: &N, o: &mut Vec<(u32, N)>, c: &mut N) {
        let n = node(t);
        match &n.op {
            Op::Num(b) => *c = c.add(&k.mul(&N::of(b))),
            Op::Add => {
                self.lin(n.a[0], k, o, c);
                self.lin(n.a[1], k, o, c);
            }
            Op::Mul => {
                let q = k.mul(&N::of(&val(n.a[0]).expect("factor")));
                self.lin(n.a[1], &q, o, c);
            }
            Op::Mod => {
                let q = k.mul(&N::of(&val(n.a[1]).expect("divisor"))).neg();
                self.lin(n.a[0], k, o, c);
                let d = div(n.a[0], n.a[1]);
                self.lin(d, &q, o, c);
            }
            _ => {
                let v = self.leaf(t);
                o.push((v, k.clone()));
            }
        }
    }
    pub fn form(&mut self, a: T, b: T) -> (Vec<(u32, N)>, N) {
        let mut o = vec![];
        let mut c = ZERO;
        self.lin(a, &ONE, &mut o, &mut c);
        self.lin(b, &N::S(-1), &mut o, &mut c);
        self.steps_done.coefficients += o.len();
        o.sort_by_key(|x| x.0);
        let mut r: Vec<(u32, N)> = vec![];
        for (x, k) in o {
            match r.last_mut() {
                Some(l) if l.0 == x => l.1 = l.1.add(&k),
                _ => r.push((x, k)),
            }
        }
        r.retain(|x| !x.1.is0());
        (r, c)
    }
    /// the variable for a sum without a common factor, the factor taken out and its sign
    pub fn sum(&mut self, mut f: Vec<(u32, N)>) -> (u32, N) {
        let mut g = ZERO;
        for x in &f {
            g = g.gcd(&x.1);
        }
        if f[0].1.sgn() < 0 {
            g = g.neg();
        }
        for x in f.iter_mut() {
            x.1 = x.1.divmod(&g).0;
        }
        if f.len() == 1 {
            return (f[0].0, g);
        }
        if let Some(v) = self.forms.get(&f) {
            return (*v, g);
        }
        let v = self.sx.slack(&f);
        self.parts.push(f.iter().map(|x| x.0).collect());
        self.on.push(On::default());
        self.forms.insert(f, v);
        (v, g)
    }
    fn leaf(&mut self, t: T) -> u32 {
        if let Some(v) = self.lv.get(&t) {
            return *v;
        }
        let n = node(t);
        let v = self.sx.var();
        self.parts.push(vec![]);
        self.on.push(On::default());
        self.lv.insert(t, v);
        self.leaves.push((t, v));
        match &n.op {
            Op::App(f) => {
                for a in n.a.iter() {
                    self.term(*a);
                }
                self.apps.push(t);
                if matches!(&**f, "div!" | "mod!") {
                    let q = app("div!", n.a.to_vec(), Sort::Int);
                    if f.starts_with('d') {
                        let (a, d) = (n.a[0], n.a[1]);
                        let m = app("mod!", vec![a, d], Sort::Int);
                        let c = self.lit(not(lt(int(0), d)));
                        for (k, g) in [eq(a, add(mul(q, d), m)), le(int(0), m), lt(m, d)].into_iter().enumerate() {
                            let g = self.lit(g);
                            self.lemma(vec![c, g], Step::DivDef(q, k as u8));
                        }
                    } else {
                        self.term(q);
                    }
                }
            }
            Op::Div => {
                let (f, c) = {
                    let r = rem(n.a[0], n.a[1]);
                    self.form(r, int(0))
                };
                let k = N::of(&val(n.a[1]).expect("divisor")).abs();
                if !f.is_empty() {
                    let (x, g) = self.sum(f); // 0 <= g * x + c <= k - 1
                    let (lo, hi) = (c.neg(), k.sub(&ONE).sub(&c));
                    let neg = g.sgn() < 0;
                    let h = g.abs();
                    let up = |v: &N| v.neg().divmod(&h).0.neg();
                    let (l, u) = if neg { (up(&hi.neg()), lo.neg().divmod(&h).0) } else { (up(&lo), hi.divmod(&h).0) };
                    self.def_at.insert(t.0, self.defs.len());
                    self.defs.push((t, x, l, u, neg));
                    self.whose.insert(v, x);
                }
            }
            Op::Ite => {
                let c = self.lit(n.a[0]);
                for (i, l) in [(1, c ^ 1), (2, c)] {
                    let e = eq(t, n.a[i]);
                    if is_true(e) {
                        continue;
                    }
                    let e = self.lit(e);
                    self.lemma(vec![l, e], Step::Choice(t));
                }
            }
            _ => {}
        }
        v
    }
    fn term(&mut self, t: T) {
        if !self.done.insert(t) {
            return;
        }
        if sort(t) == Sort::Bool {
            self.lit(t);
            return;
        }
        let (mut o, mut c) = (vec![], ZERO);
        self.lin(t, &ONE, &mut o, &mut c);
    }
    // ---- truths
    pub fn lit(&mut self, t: T) -> Lit {
        // A `Not` term is never entered (this function returns for it before
        // `enter`), so a term already in the table is never a `Not`.
        if let Some(v) = self.var.get(&t) {
            return v * 2;
        }
        let n = node(t);
        if n.op == Op::Not {
            return self.lit(n.a[0]) ^ 1;
        }
        let kind = match &n.op {
            Op::Le | Op::Eq if sort(n.a[0]) != Sort::Bool => {
                let (f, c) = self.form(n.a[0], n.a[1]);
                let le = n.op == Op::Le;
                if f.is_empty() {
                    let v = self.enter(t, Kind::Truth);
                    let yes = if le { c.sgn() <= 0 } else { c.is0() };
                    let l = v * 2;
                    if yes {
                        if le {
                            self.lemma(vec![l], Step::Sum(vec![(N::S(1).big(), Prem::Lit(0, true))]));
                        } else {
                            let s = |u| vec![(N::S(1).big(), Prem::Lit(0, u))];
                            self.lemma(vec![l], Step::Split(0, s(true), s(false)));
                        }
                    } else {
                        let up = c.sgn() > 0;
                        self.lemma(vec![l ^ 1], Step::Sum(vec![(N::S(1).big(), Prem::Lit(0, up))]));
                    }
                    return l;
                }
                let (x, g) = self.sum(f);
                let m = c.neg(); // g * x <= m, or == m
                if le {
                    if g.sgn() > 0 {
                        Kind::Le(x, m.divmod(&g).0, true)
                    } else {
                        Kind::Le(x, m.divmod(&g.neg()).0.neg(), false)
                    }
                } else {
                    let (q, r) = m.divmod(&g);
                    if !r.is0() {
                        let v = self.enter(t, Kind::Truth);
                        let one = N::S(1).big();
                        self.lemma(
                            vec![v * 2 + 1],
                            Step::Sum(vec![(one.clone(), Prem::Lit(0, true)), (one, Prem::Lit(0, false))]),
                        );
                        return v * 2;
                    }
                    Kind::Eq(x, q, g.sgn() < 0)
                }
            }
            _ => Kind::Truth,
        };
        if let Some(v) = self.var.get(&t) {
            return v * 2;
        }
        let at = match &kind {
            Kind::Le(x, ..) | Kind::Eq(x, ..) => Some(*x),
            _ => None,
        };
        let v = self.enter(t, kind);
        if let Some(x) = at {
            let k = match &self.kind[v as usize] {
                Kind::Le(_, k, _) | Kind::Eq(_, k, _) => k.clone(),
                Kind::Truth => unreachable!("a comparison"),
            };
            let on = &mut self.on[x as usize];
            if !self.sx.between(x, &k) {
                on.outside.push(v);
            }
            on.at.entry(k).or_default().push(v);
        }
        let l = v * 2;
        match &n.op {
            Op::Tru(b) => {
                self.lemma(vec![if *b { l } else { l ^ 1 }], Step::Gate(t));
            }
            Op::And | Op::Or => {
                let a = n.op == Op::And;
                let s: Vec<Lit> = n.a.iter().map(|x| self.lit(*x)).collect();
                let me = if a { l } else { l ^ 1 };
                let mut all = vec![me];
                for x in &s {
                    let x = if a { *x } else { *x ^ 1 };
                    self.gate(vec![me ^ 1, x], t);
                    all.push(x ^ 1);
                }
                self.gate(all, t);
            }
            Op::Eq if sort(n.a[0]) == Sort::Bool => {
                let (a, b) = (self.lit(n.a[0]), self.lit(n.a[1]));
                for c in [vec![l ^ 1, a ^ 1, b], vec![l ^ 1, a, b ^ 1], vec![l, a, b], vec![l, a ^ 1, b ^ 1]] {
                    self.gate(c, t);
                }
            }
            Op::App(f) if &**f != "bit!" => {
                for a in n.a.iter() {
                    self.term(*a);
                }
                self.apps.push(t);
            }
            _ => {}
        }
        l
    }
    fn enter(&mut self, t: T, k: Kind) -> u32 {
        let v = self.atoms.len() as u32;
        self.atoms.push(t);
        self.var.insert(t, v);
        self.kind.push(k);
        self.val.push(0);
        self.lev.push(0);
        self.why.push(NONE);
        self.pos.push(0);
        self.unit.push(NONE);
        self.seen.push(false);
        self.visit.push(0);
        self.occ.push(vec![]);
        self.occ.push(vec![]);
        v
    }
    fn gate(&mut self, c: Vec<Lit>, t: T) {
        self.clause(c, Step::Gate(t));
    }
    /// a clause that the values must meet also by their numbers: one of its literals is chosen
    pub fn lemma(&mut self, c: Vec<Lit>, s: Step) -> bool {
        let mut k = c.clone();
        k.sort();
        if !self.lemmas.insert(k.clone()) {
            return false;
        }
        if let Some(i) = self.clause_sorted(k, c, s) {
            self.roots.push(i);
            return true;
        }
        false
    }
    fn clause(&mut self, c: Vec<Lit>, s: Step) -> Option<u32> {
        let mut l = c.clone();
        l.sort();
        self.clause_sorted(l, c, s)
    }
    /// `l` is `c` sorted, duplicates kept; the step keeps `c` as it was given.
    fn clause_sorted(&mut self, mut l: Vec<Lit>, c: Vec<Lit>, s: Step) -> Option<u32> {
        let i = self.cl.len() as u32;
        l.dedup();
        if l.windows(2).any(|w| w[0] ^ 1 == w[1]) {
            return None;
        }
        self.steps.push((c, s));
        self.enter_clause(&l);
        let (mut first, mut unassigned, mut others_false) = (0, 0, true);
        for x in &l {
            match self.is(*x) {
                0 => {
                    unassigned += 1;
                    if unassigned == 1 {
                        first = *x;
                    }
                }
                -1 => {}
                _ => others_false = false,
            }
        }
        let one = l.len() > 1 && unassigned == 1 && others_false;
        self.cl.push(l);
        if one {
            self.enqueue(first, i);
        }
        Some(i)
    }
    /// the next clause has these literals
    fn enter_clause(&mut self, l: &[Lit]) {
        let i = self.cl.len() as u32;
        if l.len() == 1 {
            self.units.push(i);
        } else {
            l.iter().for_each(|x| self.occ[*x as usize].push(i));
        }
    }
    fn enqueue(&mut self, l: Lit, why: u32) {
        let v = (l >> 1) as usize;
        self.val[v] = if l & 1 == 1 { -1 } else { 1 };
        self.lev[v] = self.level();
        self.why[v] = why;
        self.pos[v] = self.trail.len() as u32;
        self.trail.push(l);
        self.steps_done.literals += 1;
    }
    pub fn cancel(&mut self, l: u32) {
        if self.level() <= l {
            return;
        }
        let m = &self.marks[l as usize];
        let (t, s) = (m.trail, m.sx);
        self.jp = m.jp;
        self.dh = m.dh;
        self.uh = m.uh;
        self.marks.truncate(l as usize);
        self.steps_done.literals += self.trail.len() - t;
        for x in self.trail.drain(t..) {
            self.val[(x >> 1) as usize] = 0;
        }
        self.sx.undo(s);
        self.qh = t;
        self.th = self.th.min(t);
    }
    /// all that the chosen literals force; the clause that fails
    pub fn propagate(&mut self) -> Option<u32> {
        loop {
            while self.uh < self.units.len() {
                let i = self.units[self.uh];
                let l = self.cl[i as usize][0];
                self.uh += 1;
                match self.is(l) {
                    0 => self.enqueue(l, i),
                    -1 => return Some(i),
                    _ => {}
                }
            }
            while self.qh < self.trail.len() {
                let f = self.trail[self.qh] ^ 1;
                self.qh += 1;
                for k in 0..self.occ[f as usize].len() {
                    let i = self.occ[f as usize][k];
                    self.steps_done.literals += 1;
                    let mut open = None;
                    let mut more = false;
                    for x in &self.cl[i as usize] {
                        match self.is(*x) {
                            0 if open.is_none() => open = Some(*x),
                            -1 => {}
                            _ => {
                                more = true;
                                break;
                            }
                        }
                    }
                    match open {
                        _ if more => {}
                        None => return Some(i),
                        Some(x) => self.enqueue(x, i),
                    }
                }
            }
            if self.dh < self.defs.len() {
                let (t, x, l, u, _) = self.defs[self.dh].clone();
                self.dh += 1;
                for (up, v) in [(false, l), (true, u)] {
                    if let Err(i) = self.bound(x, up, &v, Why::Def(t.0)) {
                        return Some(i);
                    }
                }
                continue;
            }
            if self.th < self.trail.len() {
                let l = self.trail[self.th];
                self.th += 1;
                let yes = l & 1 == 0;
                let r = match self.kind[(l >> 1) as usize].clone() {
                    Kind::Truth => Ok(()),
                    Kind::Le(x, k, up) => {
                        let v = if yes {
                            k
                        } else if up {
                            k.add(&ONE)
                        } else {
                            k.sub(&ONE)
                        };
                        self.bound(x, up == yes, &v, Why::Lit(l))
                    }
                    Kind::Eq(x, k, _) => {
                        if yes {
                            self.bound(x, true, &k, Why::Lit(l)).and_then(|_| self.bound(x, false, &k, Why::Lit(l)))
                        } else {
                            Ok(())
                        }
                    }
                };
                if let Err(i) = r {
                    return Some(i);
                }
                continue;
            }
            if self.uh == self.units.len() {
                let r = self.within();
                return match r {
                    Ok(()) => None,
                    Err(c) => Some(self.clash(c)),
                };
            }
        }
    }
    fn bound(&mut self, x: u32, up: bool, v: &N, why: Why) -> Result<(), u32> {
        let old = self.sx.limit(x, up);
        match self.sx.assert(x, up, v, why) {
            Err(c) => Err(self.clash(c)),
            Ok(false) => Ok(()),
            Ok(true) => {
                // comparisons of the same number that follow
                for a in self.on[x as usize].reached(up, v, old.as_ref()) {
                    if self.val[a as usize] != 0 {
                        continue;
                    }
                    let l = match &self.kind[a as usize] {
                        Kind::Le(_, k, true) => {
                            if up && v <= k {
                                a * 2
                            } else if !up && v > k {
                                a * 2 + 1
                            } else {
                                continue;
                            }
                        }
                        Kind::Le(_, k, false) => {
                            if !up && v >= k {
                                a * 2
                            } else if up && v < k {
                                a * 2 + 1
                            } else {
                                continue;
                            }
                        }
                        Kind::Eq(_, k, _) => {
                            if up && v < k || !up && v > k {
                                a * 2 + 1
                            } else {
                                continue;
                            }
                        }
                        _ => continue,
                    };
                    let c = vec![(Q::int(ONE), x, up, why), (Q::int(ONE), x, !up, Why::Lit(l ^ 1))];
                    let i = self.clash(c);
                    if self.is(l) == 0 {
                        self.enqueue(l, i);
                    }
                }
                Ok(())
            }
        }
    }
    /// the clause of a sum of bounds that cannot be
    fn clash(&mut self, c: Clash) -> u32 {
        let mut d = ONE;
        for x in &c {
            d = lcm(&d, &x.0.d);
        }
        let (mut cl, mut s): (Vec<Lit>, Vec<_>) = (vec![], vec![]);
        for (k, _, up, why) in c {
            let k = k.mul(&Q::int(d.clone())).n.big();
            let p = match why {
                Why::Lit(l) => {
                    let i = cl.iter().position(|x| *x == l ^ 1).unwrap_or_else(|| {
                        cl.push(l ^ 1);
                        cl.len() - 1
                    });
                    let flip = matches!(self.kind[(l >> 1) as usize], Kind::Eq(_, _, true));
                    Prem::Lit(i, up != flip)
                }
                Why::Def(t) => {
                    let neg = self.defs[self.def_at[&t]].4;
                    if up != neg {
                        Prem::Hi(T(t))
                    } else {
                        Prem::Lo(T(t))
                    }
                }
            };
            s.push((k, p));
        }
        let i = self.cl.len() as u32;
        let mut l = cl.clone();
        l.sort();
        self.enter_clause(&l);
        self.cl.push(l);
        self.steps.push((cl, Step::Sum(s)));
        i
    }
    /// the clause of one literal that holds before every choice
    fn alone(&mut self, v: u32) -> u32 {
        if self.unit[v as usize] != NONE {
            return self.unit[v as usize];
        }
        let w = self.why[v as usize];
        let c = self.cl[w as usize].clone();
        let u = if c.len() == 1 {
            w
        } else {
            let mut h: Vec<u32> = c
                .iter()
                .map(|l| l >> 1)
                .filter(|x| *x != v)
                .collect::<Vec<_>>()
                .into_iter()
                .map(|x| self.alone(x))
                .collect();
            h.push(w);
            let l = c.iter().copied().find(|l| l >> 1 == v).expect("literal");
            self.steps.push((vec![l], Step::Follows(h)));
            self.cl.push(vec![l]);
            self.cl.len() as u32 - 1
        };
        self.unit[v as usize] = u;
        u
    }
    /// learns why a clause fails; false where nothing is left to choose
    fn learn(&mut self, bad: u32) -> bool {
        let top = self.cl[bad as usize].iter().map(|l| self.lev[(l >> 1) as usize]).max().unwrap_or(0);
        if top == 0 {
            let mut h: Vec<u32> = self.cl[bad as usize].clone().iter().map(|l| self.alone(l >> 1)).collect();
            h.push(bad);
            self.steps.push((vec![], Step::Follows(h)));
            return false;
        }
        self.cancel(top);
        let (mut out, mut used, mut zero, mut marked): (Vec<Lit>, Vec<u32>, Vec<u32>, Vec<u32>) =
            (vec![], vec![], vec![], vec![]);
        let mut open = 0;
        let mut c = bad;
        let mut at = self.trail.len();
        let uip;
        loop {
            self.steps_done.literals += self.cl[c as usize].len();
            for k in 0..self.cl[c as usize].len() {
                let l = self.cl[c as usize][k];
                let v = (l >> 1) as usize;
                if self.seen[v] || self.is(l) > 0 {
                    continue;
                }
                self.seen[v] = true;
                marked.push(v as u32);
                if self.lev[v] == 0 {
                    zero.push(v as u32);
                    continue;
                }
                if self.lev[v] == top {
                    open += 1;
                } else {
                    out.push(l);
                }
            }
            loop {
                at -= 1;
                if self.seen[(self.trail[at] >> 1) as usize] {
                    break;
                }
            }
            let p = self.trail[at];
            open -= 1;
            if open == 0 {
                uip = p ^ 1;
                break;
            }
            c = self.why[(p >> 1) as usize];
            used.push(p >> 1);
        }
        let mut kept = out;
        for v in marked {
            self.seen[v as usize] = false;
        }
        used.sort_by_key(|v| self.pos[*v as usize]);
        zero.sort();
        zero.dedup();
        let mut h: Vec<u32> = zero.into_iter().map(|v| self.alone(v)).collect();
        h.extend(used.iter().map(|v| self.why[*v as usize]));
        h.push(bad);
        kept.sort_by_key(|l| std::cmp::Reverse(self.lev[(l >> 1) as usize]));
        let back = kept.first().map_or(0, |l| self.lev[(l >> 1) as usize]);
        kept.insert(0, uip);
        self.cancel(back);
        let i = self.cl.len() as u32;
        self.steps.push((kept.clone(), Step::Follows(h)));
        let several = kept.len() > 1;
        self.enter_clause(&kept);
        self.cl.push(kept);
        if several && self.is(uip) == 0 {
            self.enqueue(uip, i);
        }
        true
    }
    /// what is still to be chosen so that a true literal is true by its parts
    fn open(&mut self, l: Lit) -> Option<Lit> {
        self.open_calls += 1;
        let v = l >> 1;
        match self.is(l) {
            0 => return Some(l),
            -1 => return None,
            _ => {}
        }
        if self.visit[v as usize] == self.epoch {
            return None;
        }
        self.visit[v as usize] = self.epoch;
        let n = node(self.atoms[v as usize]);
        self.steps_done.literals += n.a.len();
        let yes = l & 1 == 0;
        match &n.op {
            Op::And | Op::Or => {
                let s: Vec<Lit> = n.a.iter().map(|x| self.lit(*x)).collect();
                if (n.op == Op::And) == yes {
                    for x in s {
                        if let Some(o) = self.open(if yes { x } else { x ^ 1 }) {
                            return Some(o);
                        }
                    }
                    None
                } else {
                    let s: Vec<Lit> = s.into_iter().map(|x| if yes { x } else { x ^ 1 }).collect();
                    self.any(&s)
                }
            }
            Op::Eq if sort(n.a[0]) == Sort::Bool => {
                for x in [n.a[0], n.a[1]] {
                    let x = self.lit(x);
                    let x = if self.is(x) < 0 { x ^ 1 } else { x };
                    if let Some(o) = self.open(x) {
                        return Some(o);
                    }
                }
                None
            }
            _ => None,
        }
    }
    fn any(&mut self, s: &[Lit]) -> Option<Lit> {
        if let Some(x) = s.iter().find(|x| self.is(**x) > 0) {
            return self.open(*x);
        }
        s.iter().copied().find(|x| self.is(*x) == 0)
    }
    /// the next choice, or a clause whose literals are all false; from the first root that is still open, or from the start
    fn choose(&mut self, all: bool) -> Result<Option<Lit>, u32> {
        self.epoch += 1;
        let mut j = if all { 0 } else { self.jp };
        while j < self.roots.len() {
            let i = self.roots[j];
            self.steps_done.literals += self.cl[i as usize].len();
            let (mut sat, mut free) = (None, None);
            for k in 0..self.cl[i as usize].len() {
                let l = self.cl[i as usize][k];
                match self.is(l) {
                    0 => {
                        if free.is_none() {
                            free = Some(l);
                        }
                    }
                    -1 => {}
                    _ => {
                        sat = Some(l);
                        break;
                    }
                }
            }
            // `any` on the clause: a true literal opened, else the first free one.
            let picked = match sat {
                Some(l) => self.open(l),
                None => free,
            };
            if sat.is_none() && free.is_none() {
                return Err(i);
            }
            if let Some(l) = picked {
                return Ok(Some(l));
            }
            j += 1;
            self.jp = self.jp.max(j);
        }
        Ok(None)
    }
    /// The sums are brought within their bounds, for as many steps as are left.
    pub fn within(&mut self) -> Result<(), super::simplex::Clash> {
        let left = self.limit.saturating_sub(self.spent());
        let r = self.sx.check(left);
        if !self.sx.full {
            self.sx.left = None;
        }
        r
    }
    /// All steps up to now.
    pub fn spent(&mut self) -> usize {
        self.steps_done.coefficients += std::mem::take(&mut self.sx.written);
        self.steps_done.total()
    }
    fn count(&mut self, m: &Model) {
        self.steps_done.terms += m.terms.take();
        self.steps_done.pairs += m.pairs.take();
    }
    pub fn give(&mut self, t: T) {
        self.given.push(t);
        let l = self.lit(t);
        self.lemma(vec![l], Step::Given(t));
    }
    pub fn run(&mut self, pend: &[T]) -> End {
        let mut pend: Vec<T> = pend.to_vec();
        loop {
            let b = self.broken.take();
            let bad = b.or_else(|| self.propagate());
            if self.spent() > self.limit {
                return End::Steps;
            }
            if let Some(c) = bad {
                if !self.learn(c) {
                    return End::Holds;
                }
                continue;
            }
            match self.choose(false) {
                Err(c) => {
                    if !self.learn(c) {
                        return End::Holds;
                    }
                    continue;
                }
                Ok(Some(l)) => {
                    self.decide(l);
                    continue;
                }
                Ok(None) => {}
            }
            // every root again, to know what counts
            match self.choose(true) {
                Err(c) => {
                    if !self.learn(c) {
                        return End::Holds;
                    }
                    continue;
                }
                Ok(Some(l)) => {
                    self.decide(l);
                    continue;
                }
                Ok(None) => {}
            }
            if let Some(e) = self.last(&mut pend) {
                return e;
            }
        }
    }
    pub fn decide(&mut self, l: Lit) {
        if self.trace {
            eprintln!(
                "      {} {}{}",
                self.level(),
                if l & 1 == 1 { "!" } else { "" },
                tshow(self.atoms[(l >> 1) as usize])
            );
        }
        self.marks.push(Mark { trail: self.trail.len(), sx: self.sx.mark(), jp: self.jp, dh: self.dh, uh: self.uh });
        self.enqueue(l, NONE);
    }
    /// the numbers that count: those in comparisons that make a condition true, and what their quotients are made of
    fn needed(&self) -> Vec<bool> {
        let mut o = vec![false; self.on.len()];
        let mut todo: Vec<u32> = (0..self.atoms.len())
            .filter(|v| self.visit[*v] == self.epoch)
            .filter_map(|v| match &self.kind[v] {
                Kind::Le(x, ..) | Kind::Eq(x, ..) => Some(*x),
                _ => None,
            })
            .collect();
        while let Some(x) = todo.pop() {
            if std::mem::replace(&mut o[x as usize], true) {
                continue;
            }
            todo.extend(&self.parts[x as usize]);
            if let Some(d) = self.whose.get(&x) {
                todo.push(*d);
            }
        }
        o
    }
    /// all is chosen: whole numbers, functions, properties, the facts that were not looked at, products
    fn last(&mut self, pend: &mut Vec<T>) -> Option<End> {
        if self.sx.full {
            return Some(End::Steps);
        }
        if self.settle() {
            return None;
        }
        let need = self.needed();
        for i in 0..self.leaves.len() {
            let (t, x) = self.leaves[i];
            if !need[x as usize] {
                continue;
            }
            let q = self.sx.value(x).clone();
            if !q.whole() {
                let mut k = q.floor();
                // the middle between the lower bound and the value, twice of every four times, not one by one
                let n = self.tries.entry(t).or_insert(0);
                *n += 1;
                if *n % 4 > 1 {
                    let lo = self.sx.bound(x, false).map_or(ZERO, |b| b.v.clone());
                    let h = lo.add(&k).divmod(&N::S(2)).0;
                    if h < k {
                        let a = self.lit(mk_le(t, num(h.big())));
                        if self.is(a) == 0 {
                            k = h;
                        }
                    }
                }
                let a = mk_le(t, num(k.big()));
                let l = self.lit(a);
                if self.is(l) != 0 {
                    self.note = "a bound that is not kept".into();
                    return Some(End::Steps);
                }
                                // before anything is added about whole numbers, all that is known is looked at
                if !pend.is_empty() {
                    for f in std::mem::take(pend) {
                        self.give(f);
                    }
                    return None;
                }
                self.cuts += 1;
                if self.cuts % 6 < 4 && self.cut(x) {
                    return None;
                }
                self.decide(l);
                return None;
            }
        }
        let mut m = Model::default();
        let end = self.compare(&mut m, pend);
        self.count(&m);
        if let Some(m) = self.model.take() {
            self.count(&m);
            self.model = Some(m);
        }
        end
    }
    /// the formulas under the values that the parts have found
    fn compare(&mut self, m: &mut Model, pend: &mut Vec<T>) -> Option<End> {
        for (t, x) in &self.leaves {
            if matches!(node(*t).op, Op::Const(_) | Op::App(_)) {
                m.c.insert(*t, self.sx.value(*x).floor());
            }
        }
        for (i, t) in self.atoms.iter().enumerate() {
            if matches!(node(*t).op, Op::Const(_) | Op::App(_)) {
                m.c.insert(*t, if self.val[i] > 0 { ONE } else { ZERO });
            }
        }
        let mut more = false;
        for i in 0..self.apps.len() {
            let t = self.apps[i];
            let n = node(t);
            let v = m.c[&t].clone();
            let a: Vec<N> = n.a.iter().map(|x| m.ev(*x)).collect();
            if let Some(o) = m.put(t, a, v) {
                more |= self.same(t, o);
            }
        }
        for v in 0..self.atoms.len() {
            if self.visit[v] == self.epoch && self.val[v] < 0 {
                if let Kind::Eq(x, k, _) = &self.kind[v] {
                    if self.sx.value(*x).n == *k {
                        let t = self.atoms[v];
                        let n = node(t);
                        let (a, b) = (mk_le(n.a[0], n.a[1]), mk_le(n.a[1], n.a[0]));
                        let (a, b) = (self.lit(a), self.lit(b));
                        let one = N::S(1).big();
                        more |= self.lemma(
                            vec![v as u32 * 2, a ^ 1, b ^ 1],
                            Step::Split(
                                0,
                                vec![(one.clone(), Prem::Lit(0, true)), (one.clone(), Prem::Lit(2, true))],
                                vec![(one.clone(), Prem::Lit(0, false)), (one, Prem::Lit(1, true))],
                            ),
                        );
                    }
                }
            }
        }
        if more {
            return None;
        }
        for v in 0..self.atoms.len() {
            if self.visit[v] != self.epoch {
                continue;
            }
            let t = self.atoms[v];
            let n = node(t);
            if let Op::All(vs) = &n.op {
                if self.val[v] < 0 {
                    if self.wits.insert(t) {
                        let s: Vec<T> =
                            vs.iter().map(|x| cst(&format!("sk!{}:{}", t.0, node_id(*x)), sort(*x))).collect();
                        more |= self.instance(v as u32, t, s, true);
                    }
                } else {
                    for s in m.broken(t, vs, n.a[0], &[], 12) {
                        more |= self.instance(v as u32, t, s.into_iter().map(|x| x.1).collect(), false);
                    }
                }
            }
        }
        let mut keep = vec![];
        for t in std::mem::take(pend) {
            if m.truth(t) {
                keep.push(t);
            } else {
                self.give(t);
                more = true;
            }
        }
        *pend = keep;
        if more {
            return None;
        }
        let wrong = self.apps.iter().any(|t| {
            let n = node(*t);
            let Op::App(f) = &n.op else { return false };
            let a: Vec<N> = n.a.iter().map(|x| m.ev(*x)).collect();
            exact(f, &a).is_some_and(|v| v != m.c[t])
        });
        if wrong {
            if let Some(g) = self.guess(m, pend) {
                self.model = Some(g);
                return Some(End::False);
            }
        }
        if wrong && !pend.is_empty() {
            for f in std::mem::take(pend) {
                self.give(f);
            }
            return None;
        }
        if self.products(m) {
            return None;
        }
        // the last word: every formula, computed
        let exactly = self.apps.iter().all(|t| {
            let n = node(*t);
            let Op::App(f) = &n.op else {
                return true;
            };
            let a: Vec<N> = n.a.iter().map(|x| m.ev(*x)).collect();
            exact(f, &a).map_or(true, |v| v == m.c[t])
        });
        if !exactly {
            self.note = "the true value of a product or a word excludes the values".into();
            self.model = Some(std::mem::take(m));
            return Some(End::Form);
        }
        if let Some(t) = self.given.iter().find(|t| !m.truth(**t)) {
            self.note = format!("a condition that the values do not meet: {}", tshow(*t));
            return Some(End::Mixed);
        }
        self.model = Some(std::mem::take(m));
        Some(End::False)
    }
    /// a comparison that whole numbers keep and the fractions found do not
    fn cut(&mut self, x: u32) -> bool {
        let Some((f, lim, mut c)) = self.sx.cut(x) else {
            return false;
        };
        let mut t = int(0);
        for (y, k) in f {
            if k.big().bits() > 140 {
                return false;
            }
            let u = self.text(y);
            t = add(t, mul(num(k.big()), u));
        }
        let a = mk_le(t, num(lim.big()));
        if val(t).is_some() {
            return false;
        }
        let l = self.lit(a);
        if self.is(l) != 0 {
            return false;
        }
        let (f, _) = self.form(t, int(0));
        if f.is_empty() {
            return false;
        }
        let (y, g) = self.sum(f);
        c.push((Q::int(g.abs()), y, g.sgn() < 0, Why::Lit(l ^ 1)));
        let i = self.clash(c);
        self.roots.push(i);
        if self.is(l) == 0 {
            let one = self.cl[i as usize].iter().filter(|z| self.is(**z) >= 0).count() == 1;
            if one {
                self.enqueue(l, i);
            }
        }
        true
    }
    /// a variable of the table as a term
    fn text(&mut self, y: u32) -> T {
        while self.terms.len() < self.on.len() {
            self.terms.push(None);
        }
        if let Some(t) = self.terms[y as usize] {
            return t;
        }
        for (t, v) in &self.leaves {
            self.terms[*v as usize] = Some(*t);
        }
        let fs: Vec<(Vec<(u32, N)>, u32)> =
            self.forms.iter().filter(|x| self.terms[*x.1 as usize].is_none()).map(|x| (x.0.clone(), *x.1)).collect();
        for (f, v) in fs {
            let mut t = int(0);
            for (y, k) in f {
                t = add(t, mul(num(k.big()), self.terms[y as usize].expect("leaf")));
            }
            self.terms[v as usize] = Some(t);
        }
        self.terms[y as usize].expect("a sum of leaves")
    }
    /// the same values with the true products and words, and the bits that were chosen: enough where every formula is true with them
    fn guess(&self, m: &Model, pend: &[T]) -> Option<Model> {
        let mut g = Model::default();
        let mut bits: HashMap<T, N> = HashMap::default();
        for (v, t) in self.atoms.iter().enumerate() {
            let n = node(*t);
            if matches!(&n.op, Op::App(f) if &**f == "bit!") {
                let e = bits.entry(n.a[0]).or_insert(ZERO);
                if self.val[v] > 0 {
                    *e = e.add(&N::of(&super::big::Big::pow2(small(n.a[1]).expect("place") as usize)));
                }
            }
        }
        for (t, v) in &m.c {
            if !matches!(&node(*t).op, Op::App(f) if is_exact(f)) {
                g.c.insert(*t, bits.get(t).cloned().unwrap_or(v.clone()));
            }
        }
        for t in &self.apps {
            if let Some(v) = g.c.get(t).cloned() {
                let a: Vec<N> = node(*t).a.iter().map(|x| g.ev(*x)).collect();
                if g.put(*t, a, v).is_some() {
                    return None;
                }
            }
        }
        if self.given.iter().chain(pend).all(|t| g.truth(*t)) {
            Some(g)
        } else {
            None
        }
    }
    /// the equalities that count and do not hold
    pub fn unequal(&self) -> Vec<(T, T)> {
        (0..self.atoms.len())
            .filter(|v| self.visit[*v] == self.epoch && self.val[*v] < 0 && matches!(self.kind[*v], Kind::Eq(..)))
            .map(|v| {
                let n = node(self.atoms[v]);
                (n.a[0], n.a[1])
            })
            .collect()
    }
    fn same(&mut self, a: T, b: T) -> bool {
        let (x, y) = (node(a), node(b));
        let mut c = vec![];
        for (p, q) in x.a.iter().zip(y.a.iter()) {
            let e = eq(*p, *q);
            if !is_true(e) {
                c.push(self.lit(e) ^ 1);
            }
        }
        if x.sort == Sort::Bool {
            let (p, q) = (self.lit(a), self.lit(b));
            let mut d = c.clone();
            d.extend([p, q ^ 1]);
            c.extend([p ^ 1, q]);
            let r = self.lemma(d, Step::Same(a, b));
            self.lemma(c, Step::Same(a, b)) || r
        } else {
            c.push(self.lit(eq(a, b)));
            self.lemma(c, Step::Same(a, b))
        }
    }
    fn instance(&mut self, v: u32, q: T, ts: Vec<T>, wit: bool) -> bool {
        if !self.insts.insert((q, ts.clone())) {
            return false;
        }
        self.steps_done.pairs += ts.len();
        let n = node(q);
        let Op::All(vs) = &n.op else {
            return false;
        };
        let mut m: HashMap<T, T> = vs.iter().copied().zip(ts.iter().copied()).collect();
        let b = replace(n.a[0], &mut m);
        let l = self.lit(b);
        if wit {
            self.lemma(vec![v * 2, l ^ 1], Step::Witness(q, ts))
        } else {
            self.lemma(vec![v * 2 + 1, l], Step::Instance(q, ts))
        }
    }
    pub fn kinds(&self) -> String {
        let mut m: std::collections::BTreeMap<String, (usize, String)> = Default::default();
        for (c, s) in &self.steps {
            let k = format!("{s:?}");
            let k = k.split('(').next().unwrap_or("").to_string();
            let e = m.entry(k).or_default();
            e.0 += 1;
            if e.0 % 97 < 3 {
                e.1 = c
                    .iter()
                    .map(|l| format!("{}{}", if l & 1 == 1 { "!" } else { "" }, tshow(self.atoms[(l >> 1) as usize])))
                    .collect::<Vec<_>>()
                    .join(" || ")
                    .chars()
                    .take(700)
                    .collect();
            }
        }
        m.iter().map(|(k, v)| format!("\n          {k} {} {}", v.0, v.1)).collect::<String>()
            + &format!("\n   {} atoms {} pivots {} leaves", self.atoms.len(), self.sx.pivots, self.leaves.len())
    }
    pub fn proof(self) -> Proof {
        Proof { atoms: self.atoms, steps: self.steps }
    }
}
fn node_id(t: T) -> u32 {
    if let Op::Bound(i) = node(t).op {
        i
    } else {
        0
    }
}
/// a comparison of any two numbers, handles too
pub fn mk_le(a: T, b: T) -> T {
    le(a, b)
}
