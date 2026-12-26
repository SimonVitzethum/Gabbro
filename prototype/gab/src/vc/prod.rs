//! What the search knows of products and quotients of two unknowns: rule 3 of section 7.2, each fact where the values break it.
use super::{cert::*, dec::Dec, eval::*, num::*, term::*};
use crate::vc::fast::{HashMap, HashSet};
use std::collections::BTreeSet;
type Sum = Vec<(super::big::Big, Src, Src)>;
struct Fact {
    c: Vec<Lit>,
    s: Sum,
}
const I: i64 = 1;
/// the values of a choice between numbers
pub fn choices(t: T) -> Option<BTreeSet<N>> {
    let mut out: BTreeSet<N> = BTreeSet::new();
    let mut seen: HashSet<T> = HashSet::default();
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Some(v) = val(t) {
            out.insert(N::of(&v));
            if out.len() > 64 {
                return None;
            }
            continue;
        }
        let n = node(t);
        if n.op != Op::Ite {
            return None;
        }
        stack.push(n.a[1]);
        stack.push(n.a[2]);
    }
    Some(out)
}
impl Fact {
    fn new() -> Fact {
        Fact { c: vec![], s: vec![] }
    }
    /// a comparison that holds, as something that is not below 0 (or is 0)
    fn when(&mut self, d: &mut Dec, t: T, gap: T) -> Src {
        if is_true(t) {
            return Src::Term(gap);
        }
        let l = d.lit(t) ^ 1;
        let i = self.c.iter().position(|x| *x == l).unwrap_or_else(|| {
            self.c.push(l);
            self.c.len() - 1
        });
        Src::Lit(i)
    }
    fn le(&mut self, d: &mut Dec, a: T, b: T) -> Src {
        self.when(d, le(a, b), sub(b, a))
    }
    fn eq(&mut self, d: &mut Dec, a: T, b: T) -> Src {
        self.when(d, eq(a, b), int(0))
    }
    fn add(&mut self, k: i64, a: &Src, b: &Src) {
        self.s.push((super::big::Big::from(k), a.clone(), b.clone()));
    }
    fn scaled(&mut self, k: &N, a: &Src, b: &Src) {
        if !k.is0() {
            self.s.push((k.big(), a.clone(), b.clone()));
        }
    }
    /// the clause: all that was asked for gives a <= b; false where it is known already
    fn gives(mut self, d: &mut Dec, a: T, b: T) -> bool {
        let t = le(a, b);
        if is_true(t) {
            return false;
        }
        let l = d.lit(t);
        self.c.push(l);
        let i = self.c.len() - 1;
        self.s.push((super::big::Big::from(I), Src::Lit(i), Src::One));
        d.lemma(self.c, Step::Products(self.s))
    }
}
impl Dec {
    /// the numbers between which the chosen literals leave a term
    fn range(&mut self, t: T) -> (Option<N>, Option<N>) {
        if let Some(v) = val(t) {
            return (Some(N::of(&v)), Some(N::of(&v)));
        }
        let (f, c) = self.form(t, int(0));
        if f.is_empty() {
            return (Some(c.clone()), Some(c));
        }
        let (x, g) = self.sum(f);
        if self.within().is_err() {
            return (None, None);
        }
        let (lo, hi) = (self.sx.best(x, false), self.sx.best(x, true));
        let (lo, hi) = (lo.map(|q| q.neg().floor().neg()), hi.map(|q| q.floor()));
        let (lo, hi) = if g.sgn() < 0 { (hi, lo) } else { (lo, hi) };
        (lo.map(|v| v.mul(&g).add(&c)), hi.map(|v| v.mul(&g).add(&c)))
    }
    fn few(&mut self, t: T) -> bool {
        if *self.choice_cache.entry(t).or_insert_with(|| choices(t).is_some()) {
            return true;
        }
        let (l, h) = self.range(t);
        matches!((l, h), (Some(l), Some(h)) if h.sub(&l) < N::S(64))
    }
    /// first those of the goal, then all
    pub fn products(&mut self, m: &Model) -> bool {
        self.prod_calls += 1;
        if self.core.is_empty() {
            if let Some(g) = self.given.first() {
                let mut u = vec![];
                unknowns(*g, &mut crate::vc::fast::HashSet::default(), &mut u);
                self.core.extend(u);
                let mut v: Vec<T> = self.core.iter().copied().collect();
                v.sort();
                for t in v {
                    let n = node(t);
                    if matches!(&n.op, Op::App(f) if matches!(&**f, "div!" | "mod!")) {
                        let q = app("div!", n.a.to_vec(), Sort::Int);
                        self.core.insert(q);
                        self.core.insert(mul(q, n.a[1]));
                    }
                }
            }
        }
        self.stage(m, true) || self.stage(m, false)
    }
    fn stage(&mut self, m: &Model, core: bool) -> bool {
        let muls: Vec<(T, T, T)> = self.uses("mul!");
        let quots: Vec<(T, T, T)> = self.uses("div!");
        let mut more = false;
        let mine: Vec<(T, T, T)> = muls.iter().copied().filter(|x| !core || self.core.contains(&x.0)).collect();
        let one = int(1);
        for &(q, a, d) in &quots {
            if self.spent() > self.limit {
                return true;
            }
            if core && !self.core.contains(&q) {
                continue;
            }
            let r = rem(a, d);
            let (qv, av, dv, rv) = (m.ev(q), m.ev(a), m.ev(d), m.ev(r));
            if dv.sgn() <= 0 || dv.mul(&qv).add(&rv) == av && rv.sgn() >= 0 && rv < dv {
                continue;
            }
            if self.few(d) {
                let k = num(dv.big());
                let c = self.lit(eq(d, k)) ^ 1;
                let mut new = false;
                for (t, f) in [(q, div(a, k)), (r, rem(a, k))] {
                    let e = eq(t, f);
                    if is_true(e) {
                        continue;
                    }
                    let e = self.lit(e);
                    new |= self.lemma(vec![c, e], Step::DivBy(t, k));
                }
                more |= new;
                if new {
                    continue;
                }
            }
            if av.sgn() < 0 {
                continue;
            }
            let pos = le(d, int(0));
            if m.truth(pos) {
                continue;
            }
            let dl = self.lit(pos);
            let base = |s: &mut Dec| {
                let mut f = Fact::new();
                f.c.push(dl);
                let _ = s;
                f
            };
            let z = int(0);
            if qv.sgn() < 0 {
                let mut f = base(self);
                let (x, y) = (f.le(self, z, a), f.le(self, r, sub(d, one)));
                let n = f.c.len();
                let neg = Src::Lit(n);
                f.add(1, &neg, &Src::Lit(0));
                f.add(1, &x, &Src::One);
                f.add(-1, &Src::Div(q, 0), &Src::One);
                f.add(1, &y, &Src::One);
                more |= f.gives(self, z, q);
                continue;
            }
            if qv > av {
                let mut f = base(self);
                let (x, y) = (f.le(self, z, q), f.le(self, z, r));
                f.add(1, &Src::Div(q, 0), &Src::One);
                f.add(1, &x, &Src::Lit(0));
                f.add(1, &y, &Src::One);
                if f.gives(self, q, a) {
                    more = true;
                    continue;
                }
            }
            if rv > av {
                let mut f = base(self);
                let x = f.le(self, z, q);
                f.add(1, &Src::Div(q, 0), &Src::One);
                f.add(1, &x, &Src::Lit(0));
                f.add(1, &x, &Src::One);
                if f.gives(self, r, a) {
                    more = true;
                    continue;
                }
            }
            let mut new = false;
            for &(q2, c, e) in &quots {
                if q2 == q {
                    continue;
                }
                let r2 = rem(c, e);
                let (q2v, cv, ev) = (m.ev(q2), m.ev(c), m.ev(e));
                if ev.sgn() <= 0 || q2v.sgn() < 0 {
                    continue;
                }
                // a <= c, e <= d: a / d <= c / e
                for (q1, a, d, r1, q2, c, e, r2, bad) in [
                    (q, a, d, r, q2, c, e, r2, qv > q2v && av <= cv && ev <= dv),
                    (q2, c, e, r2, q, a, d, r, q2v > qv && cv <= av && dv <= ev),
                ] {
                    if !bad || new {
                        continue;
                    }
                    let mut f = Fact::new();
                    let l1 = self.lit(le(d, int(0)));
                    let l2 = self.lit(le(e, int(0)));
                    f.c.push(l1);
                    if l2 != l1 {
                        f.c.push(l2);
                    }
                    let i2 = f.c.len() - 1;
                    let ac = f.le(self, a, c);
                    let ed = f.le(self, e, d);
                    let q0 = f.le(self, z, q2);
                    let r0 = f.le(self, z, r1);
                    let rr = f.le(self, r2, sub(e, one));
                    let n = Src::Lit(f.c.len());
                    f.add(1, &n, &Src::Lit(0));
                    f.add(1, &q0, &ed);
                    f.add(1, &ed, &Src::One);
                    f.add(1, &Src::Div(q1, 0), &Src::One);
                    f.add(-1, &Src::Div(q2, i2), &Src::One);
                    f.add(1, &ac, &Src::One);
                    f.add(1, &r0, &Src::One);
                    f.add(1, &rr, &Src::One);
                    new |= f.gives(self, q1, q2);
                }
            }
            if !new {
                if let ((Some(l), Some(h)), (Some(dl_), Some(dh))) = (self.range(a), self.range(d)) {
                    if l.sgn() >= 0 && dl_.sgn() > 0 {
                        let (lo, hi) = (l.divmod(&dh).0, h.divmod(&dl_).0);
                        let nm = |x: &N| num(x.big());
                        if qv > hi {
                            let mut f = base(self);
                            let dlow = f.le(self, nm(&dl_), d);
                            let ah = f.le(self, a, nm(&h));
                            let r0 = f.le(self, z, r);
                            let n = Src::Lit(f.c.len());
                            f.add(1, &n, &dlow);
                            f.scaled(&dl_.sub(&ONE), &n, &Src::One);
                            f.scaled(&hi.add(&ONE), &dlow, &Src::One);
                            f.add(1, &Src::Div(q, 0), &Src::One);
                            f.add(1, &ah, &Src::One);
                            f.add(1, &r0, &Src::One);
                            new |= f.gives(self, q, nm(&hi));
                        } else if qv < lo {
                            let mut f = base(self);
                            let dlow = f.le(self, nm(&dl_), d);
                            let dhi = f.le(self, d, nm(&dh));
                            let al = f.le(self, nm(&l), a);
                            let rr = f.le(self, r, sub(d, one));
                            let n = Src::Lit(f.c.len());
                            f.add(1, &n, &dlow);
                            f.scaled(&dl_.sub(&ONE), &n, &Src::One);
                            f.add(-1, &Src::Div(q, 0), &Src::One);
                            f.add(1, &rr, &Src::One);
                            f.add(1, &al, &Src::One);
                            f.scaled(&lo, &dhi, &Src::One);
                            new |= f.gives(self, nm(&lo), q);
                        }
                    }
                }
            }
            more |= new;
        }
        for f in ["f:and", "f:w|", "f:w^", "f:shr"] {
            if self.spent() > self.limit {
                return true;
            }
            for (t, a, b) in self.uses(f) {
                if core && !self.core.contains(&t) {
                    continue;
                }
                let (av, bv) = (m.ev(a), m.ev(b));
                let Some(v) = exact(f, &[av.clone(), bv.clone()]) else {
                    continue;
                };
                let tv = m.ev(t);
                if v == tv {
                    continue;
                }
                if f != "f:shr" && !(self.few(a) && self.few(b)) {
                    more |= self.bits(m, f, t, a, b, &v, &tv);
                    continue;
                }
                let (x, y) = (num(av.big()), num(bv.big()));
                let mut c = vec![];
                for (u, k) in [(a, x), (b, y)] {
                    if u != k {
                        c.push(self.lit(eq(u, k)) ^ 1);
                    }
                }
                c.push(self.lit(eq(t, num(v.big()))));
                more |= self.lemma(c, Step::Word(t, x, y));
            }
        }
        if more {
            return true;
        }
        let mut all: Option<Vec<(T, T, T)>> = None;
        for &(p, a, b) in &mine {
            if self.spent() > self.limit {
                return true;
            }
            let (pv, av, bv) = (m.ev(p), m.ev(a), m.ev(b));
            let t = av.mul(&bv);
            if t != pv {
                let all = all.get_or_insert_with(|| {
                    let mut all = muls.to_vec();
                    let mut nums: Vec<T> = muls.iter().flat_map(|x| [x.1, x.2]).collect();
                    nums.sort();
                    nums.dedup();
                    all.extend(nums.into_iter().map(|x| (x, x, int(1))));
                    all
                });
                more |= self.product(m, all, p, a, b, pv > t);
            }
        }
        if more {
            return true;
        }
        if core {
            return false;
        }
        for &(p, a, b) in &mine {
            if self.spent() > self.limit {
                return true;
            }
            let (pv, av, bv) = (m.ev(p), m.ev(a), m.ev(b));
            let t = av.mul(&bv);
            if t != pv {
                more |= self.corners(m, p, a, b, pv > t);
            }
        }
        more
    }
    /// a product or quotient is a sum as soon as the literals leave one value to a factor or the divisor
    pub fn settle(&mut self) -> bool {
        let mut more = false;
        for f in ["mul!", "div!"] {
            for (p, a, b) in self.uses(f) {
                for (x, y) in [(a, b), (b, a)] {
                    if f == "div!" && y != b {
                        continue;
                    }
                    let (g, c) = self.form(y, int(0));
                    if g.is_empty() {
                        continue;
                    }
                    let (v, g) = self.sum(g);
                    let (Some(l), Some(h)) = (self.sx.bound(v, false), self.sx.bound(v, true)) else {
                        continue;
                    };
                    if l.v != h.v {
                        continue;
                    }
                    let k = num(l.v.mul(&g).add(&c).big());
                    if !self.settled.insert((p, y, k)) {
                        continue;
                    }
                    if f == "mul!" {
                        more |= self.by_value(p, x, y, k);
                    } else if !is_true(eq(k, int(0))) {
                        let c = self.lit(eq(y, k)) ^ 1;
                        for (t, f) in [(p, div(a, k)), (rem(a, b), rem(a, k))] {
                            let e = eq(t, f);
                            if is_true(e) {
                                continue;
                            }
                            let e = self.lit(e);
                            more |= self.lemma(vec![c, e], Step::DivBy(t, k));
                        }
                    }
                    break;
                }
            }
        }
        more
    }
    /// y == k gives p == k * x
    fn by_value(&mut self, p: T, x: T, y: T, k: T) -> bool {
        let mut more = false;
        let r = mul(k, x);
        for high in [true, false] {
            let mut f = Fact::new();
            let e = f.eq(self, y, k);
            f.add(if high { -1 } else { 1 } * side_sign(y, k), &e, &Src::Term(x));
            more |= if high { f.gives(self, p, r) } else { f.gives(self, r, p) };
        }
        more
    }
    /// the first bit in which a word operation has a wrong value
    fn bits(&mut self, m: &Model, f: &str, t: T, a: T, b: T, v: &N, tv: &N) -> bool {
        let z = int(0);
        let mut c = vec![];
        for x in [a, b] {
            let g = le(z, x);
            if !is_true(g) {
                c.push(self.lit(g) ^ 1);
            }
        }
        if tv.sgn() < 0 {
            c.push(self.lit(le(z, t)));
            return self.lemma(c, Step::Bit(t, 0, false));
        }
        let near = match f {
            "f:and" => vec![le(t, a), le(t, b)],
            "f:w|" => vec![le(a, t), le(b, t), le(t, add(a, b))],
            _ => vec![le(t, add(a, b))],
        };
        for g in near {
            if !m.truth(g) {
                c.push(self.lit(g));
                return self.lemma(c, Step::Near(t));
            }
        }
        let and = app("f:and", vec![a, b], Sort::Int);
        if f != "f:and" && self.lv.contains_key(&and) {
            let g = eq(t, add(add(a, b), mul(int(if f == "f:w|" { -1 } else { -2 }), and)));
            if !m.truth(g) {
                c.push(self.lit(g));
                return self.lemma(c, Step::Both(t));
            }
        }

        if self.differ() {
            return true;
        }
        let mut i = 0;
        let (mut p, mut q) = (v.clone(), tv.clone());
        loop {
            let ((x, r), (y, s)) = (p.divmod(&N::S(2)), q.divmod(&N::S(2)));
            if r != s {
                break;
            }
            i += 1;
            p = x;
            q = y;
        }
        let bit = |x: T| {
            let mut x = x;
            for _ in 0..i {
                x = div(x, int(2));
            }
            eq(rem(x, int(2)), int(1))
        };
        let (r, x, y) = (bit(t), bit(a), bit(b));
        self.gates(f, c, t, i, (r, x, y), false)
    }
    /// numbers that are said to be different and hold words are different in a bit
    fn differ(&mut self) -> bool {
        let mut more = false;
        for (x, y) in self.unequal() {
            if self.spent() > self.limit {
                return true;
            }
            let mut u = vec![];
            for t in [x, y] {
                unknowns(t, &mut Default::default(), &mut u);
            }
            if !u.iter().any(|t| matches!(&node(*t).op, Op::App(f) if matches!(&**f, "f:and" | "f:w|" | "f:w^"))) {
                continue;
            }
            if [x, y].iter().any(|t| matches!(node(*t).op, Op::Add | Op::Mul | Op::Ite)) {
                continue;
            }
            let (Some(h), Some(g)) = (self.range(x).1, self.range(y).1) else {
                continue;
            };
            let k = h.max(g).big().bits();
            if k > 128 {
                continue;
            }
            let first = self.settled.insert((x, y, x));
            if !first && !self.settled.insert((x, y, y)) {
                continue;
            }
            if !first {
                for t in u {
                    if sort(t) != Sort::Int {
                        continue;
                    }
                    let mut c = vec![];
                    for g in [le(int(0), t), lt(t, pow2(k))] {
                        if !is_true(g) {
                            c.push(self.lit(g) ^ 1);
                        }
                    }
                    let mut s = int(0);
                    for i in 0..k {
                        s = add(s, mul(pow2(i), ite(digit(t, i), int(1), int(0))));
                    }
                    let e = eq(t, s);
                    c.push(self.lit(e));
                    more |= self.lemma(c, Step::Digits(t, k));
                }
                continue;
            }
            let mut c = vec![self.lit(eq(x, y))];
            for t in [x, y] {
                for g in [le(int(0), t), lt(t, pow2(k))] {
                    if !is_true(g) {
                        c.push(self.lit(g) ^ 1);
                    }
                }
            }
            let mut sure = false;
            for i in 0..k {
                let e = eq(digit(x, i), digit(y, i));
                if is_false(e) {
                    sure = true;
                } else if !is_true(e) {
                    c.push(self.lit(e) ^ 1);
                }
            }
            if !sure {
                more |= self.lemma(c, Step::Differ(x, y, k));
            }
            // the bits of all words, and the numbers that they are
            for f in ["f:and", "f:w|", "f:w^"] {
                for (t, a, b) in self.uses(f) {
                    for i in 0..k {
                        let z = int(0);
                        let mut c = vec![];
                        for x in [a, b] {
                            let g = le(z, x);
                            if !is_true(g) {
                                c.push(self.lit(g) ^ 1);
                            }
                        }
                        more |= self.gates(f, c, t, i, (digit(t, i), digit(a, i), digit(b, i)), true);
                    }
                }
            }
        }
        more
    }
    /// the clauses of the bit: which bits of the arguments decide it
    fn gates(&mut self, f: &str, c: Vec<Lit>, t: T, i: usize, (r, x, y): (T, T, T), open: bool) -> bool {
        let mut more = false;
        let cl: Vec<Vec<(T, bool)>> = match f {
            "f:and" => {
                vec![vec![(r, false), (x, true)], vec![(r, false), (y, true)], vec![(r, true), (x, false), (y, false)]]
            }
            "f:w|" => {
                vec![vec![(r, true), (x, false)], vec![(r, true), (y, false)], vec![(r, false), (x, true), (y, true)]]
            }
            _ => vec![
                vec![(r, false), (x, true), (y, true)],
                vec![(r, false), (x, false), (y, false)],
                vec![(r, true), (x, false), (y, true)],
                vec![(r, true), (x, true), (y, false)],
            ],
        };
        for k in cl {
            let mut d = c.clone();
            let mut sure = false;
            for (u, w) in k {
                if is_true(u) || is_false(u) {
                    sure |= is_true(u) == w;
                } else {
                    d.push(self.lit(u) ^ !w as u32);
                }
            }
            if !sure {
                more |= self.lemma(d, Step::Bit(t, i, open));
            }
        }
        more
    }
    fn uses(&mut self, g: &str) -> Vec<(T, T, T)> {
        let start = self.uses_cache.get(g).map_or(0, |(at, _)| *at);
        let mut found = vec![];
        for t in &self.apps[start..] {
            let n = node(*t);
            if matches!(&n.op, Op::App(f) if &**f == g) {
                found.push((*t, n.a[0], n.a[1]));
            }
        }
        let at = self.apps.len();
        let out = self.uses_cache.entry(g.to_string()).or_insert((0, vec![]));
        out.1.extend(found);
        out.0 = at;
        out.1.clone()
    }
    /// p stands for a * b and is too high (too low)
    fn product(&mut self, m: &Model, all: &[(T, T, T)], p: T, a: T, b: T, high: bool) -> bool {
        let (z, one) = (int(0), int(1));
        let mut cache: HashMap<T, N> = HashMap::default();
        let mut v = |t: T| {
            if let Some(x) = cache.get(&t) {
                return x.clone();
            }
            let x = m.ev(t);
            cache.insert(t, x.clone());
            x
        };
        let side =
            |f: Fact, s: &mut Dec, x: T, y: T| if high { f.gives(s, x, y) } else { f.gives(s, y, x) };
        let sg = if high { 1 } else { -1 };
        for (x, y) in [(a, b), (b, a)] {
            if v(x).is0() {
                let mut f = Fact::new();
                let e = f.eq(self, x, z);
                f.add(-sg * side_sign(x, z), &e, &Src::Term(y));
                if side(f, self, p, z) {
                    return true;
                }
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            if self.few(y) {
                let k = num(v(y).big());
                let mut f = Fact::new();
                let e = f.eq(self, y, k);
                f.add(-sg * side_sign(y, k), &e, &Src::Term(x));
                if side(f, self, p, mul(k, x)) {
                    return true;
                }
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            for &(t, c, d) in all {
                for (u, w) in [(c, d), (d, c)] {
                    if v(y) == v(w) && v(x) == v(u).add(&ONE) && {
                        let r = v(t).add(&v(w));
                        if high {
                            v(p) > r
                        } else {
                            v(p) < r
                        }
                    } {
                        let mut f = Fact::new();
                        let e1 = f.eq(self, y, w);
                        let u1 = add(u, one);
                        let e2 = f.eq(self, x, u1);
                        if !is_true(eq(x, u1)) {
                            f.add(-sg * side_sign(x, u1), &e2, &Src::Term(y));
                        }
                        if !is_true(eq(y, w)) {
                            f.add(-sg * side_sign(y, w), &e1, &Src::Term(u1));
                        }
                        if side(f, self, p, add(t, w)) {
                            return true;
                        }
                    }
                }
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            for &(t, c, d) in all {
                if t == p {
                    continue;
                }
                for (u, w) in [(c, d), (d, c)] {
                    // 0 <= x <= u, 0 <= y <= w: x * y <= u * w
                    let (l, h) = if high { ((p, x, y), (t, u, w)) } else { ((t, u, w), (p, x, y)) };
                    if v(l.0) <= v(h.0) || v(l.1).sgn() < 0 || v(l.2).sgn() < 0 || v(l.1) > v(h.1) || v(l.2) > v(h.2) {
                        continue;
                    }
                    let mut f = Fact::new();
                    let (x0, y0) = (f.le(self, z, l.1), f.le(self, z, l.2));
                    let (xu, yw) = (f.le(self, l.1, h.1), f.le(self, l.2, h.2));
                    f.add(1, &xu, &yw);
                    f.add(1, &xu, &y0);
                    f.add(1, &x0, &yw);
                    if f.gives(self, l.0, h.0) {
                        return true;
                    }
                }
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            for &(t, c, d) in all {
                for (u, w) in [(c, d), (d, c)] {
                    // x < u, 0 <= y: x * y + y <= u * y, a whole row lies between two rows
                    let (l, h) = if high { ((p, x, y), (t, u, w)) } else { ((t, u, w), (p, x, y)) };
                    let fits = v(l.1) < v(h.1) && v(l.2) == v(h.2) && v(l.2).sgn() > 0;
                    if t == p || !fits || v(l.0).add(&v(l.2)) <= v(h.0) {
                        continue;
                    }
                    let mut f = Fact::new();
                    let (g, s) = (f.le(self, add(l.1, one), h.1), f.le(self, z, l.2));
                    let e = f.eq(self, l.2, h.2);
                    f.add(1, &g, &s);
                    if !is_true(eq(l.2, h.2)) {
                        f.add(-side_sign(l.2, h.2), &e, &Src::Term(h.1));
                    }
                    if f.gives(self, add(l.0, l.2), h.0) {
                        return true;
                    }
                }
            }
        }
        // a bound of one factor: k <= x gives k * y <= x * y for a y that is not below 0
        for (x, y) in [(a, b), (b, a)] {
            let up = high == (v(y).sgn() > 0);
            let (l, h) = self.range(x);
            let Some(k) = (if up { h } else { l }) else {
                continue;
            };
            if if high { v(p) <= k.mul(&v(y)) } else { v(p) >= k.mul(&v(y)) } {
                continue;
            }
            let k = num(k.big());
            let mut f = Fact::new();
            let g = if up { f.le(self, x, k) } else { f.le(self, k, x) };
            let s = if v(y).sgn() > 0 { f.le(self, z, y) } else { f.le(self, y, z) };
            f.add(1, &g, &s);
            if side(f, self, p, mul(k, y)) {
                return true;
            }
        }
        false
    }
    /// between the smallest and the largest product of the bounds
    fn corners(&mut self, m: &Model, p: T, a: T, b: T, high: bool) -> bool {
        let ((Some(l), Some(h)), (Some(n), Some(k))) = (self.range(a), self.range(b)) else {
            return false;
        };
        if l == h || n == k {
            return false;
        }
        let cs = [l.mul(&n), l.mul(&k), h.mul(&n), h.mul(&k)];
        let lim = if high { cs.iter().max() } else { cs.iter().min() }.expect("four").clone();
        if if high { m.ev(p) <= lim } else { m.ev(p) >= lim } {
            return false;
        }
        // (h - l) * (k - n) * a * b as the sum of the four corners
        let nm = |x: &N| num(x.big());
        let mut f = Fact::new();
        let (al, ah, bn, bk) =
            (f.le(self, nm(&l), a), f.le(self, a, nm(&h)), f.le(self, nm(&n), b), f.le(self, b, nm(&k)));
        let d = h.sub(&l).mul(&k.sub(&n));
        let g = |c: &N| if high { lim.sub(c) } else { c.sub(&lim) };
        f.scaled(&g(&cs[0]), &ah, &bk);
        f.scaled(&g(&cs[1]), &ah, &bn);
        f.scaled(&g(&cs[2]), &al, &bk);
        f.scaled(&g(&cs[3]), &al, &bn);
        let t = if high { le(p, nm(&lim)) } else { le(nm(&lim), p) };
        let i = self.lit(t);
        f.c.push(i);
        let i = f.c.len() - 1;
        f.scaled(&d, &Src::Lit(i), &Src::One);
        self.lemma(f.c, Step::Products(f.s))
    }
}
/// an equality of the table says `second - first == 0`: the sign of `x - y` in it
fn side_sign(x: T, y: T) -> i64 {
    let n = node(eq(x, y));
    if n.op == Op::Eq && n.a[0] == x {
        -1
    } else {
        1
    }
}
pub fn digit(x: T, i: usize) -> T {
    let n = node(x);
    let two = |k: T| {
        val(k).and_then(|k| {
            if !k.is_neg() && !k.is_zero() && k == super::big::Big::pow2(k.bits() - 1) {
                Some(k.bits() - 1)
            } else {
                None
            }
        })
    };
    match &n.op {
        Op::Num(v) => tru(v.bit(i)),
        Op::Div if two(n.a[1]).is_some() => digit(n.a[0], i + two(n.a[1]).expect("power")),
        Op::Mod if two(n.a[1]).is_some() => {
            if i < two(n.a[1]).expect("power") {
                digit(n.a[0], i)
            } else {
                tru(false)
            }
        }
        _ => app("bit!", vec![x, int(i as i64)], Sort::Bool),
    }
}
