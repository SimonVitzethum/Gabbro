//! Linear arithmetic over fractions: a table of rows, bounds with their reasons, and a conflict as a sum of bounds.
use super::num::*;
/// why a bound holds: a literal that is true, or the definition of a quotient by a constant
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    Lit(u32),
    Def(u32),
}
#[derive(Clone)]
pub struct Bd {
    pub v: N,
    pub why: Why,
}
/// each part: factor above 0, variable, whether it is the upper bound, the reason
pub type Clash = Vec<(Q, u32, bool, Why)>;
struct Row {
    b: u32,
    c: Vec<(u32, Q)>,
}
/// no variable
const NONE: u32 = u32::MAX;
#[derive(Default)]
pub struct Simplex {
    val: Vec<Q>,
    lo: Vec<Option<Bd>>,
    hi: Vec<Option<Bd>>,
    at: Vec<Option<u32>>,
    rows: Vec<Row>,
    /// Per variable the rows that have it, one bit each, and how many they are.
    has: Vec<Vec<u64>>,
    many: Vec<u32>,
    /// The variables that may be outside their bounds, one bit each: every row's variable that is outside is in it.
    out: Vec<u64>,
    /// Memory of the row that is written next.
    next: Vec<(u32, Q)>,
    trail: Vec<(u32, bool, Option<Bd>)>,
    pub pivots: usize,
    /// Coefficients and values that were written.
    pub written: usize,
    /// Those of the running `check`, and whether one stopped because it had no more left.
    own: usize,
    pub left: Option<usize>,
    pub full: bool,
    dirty: bool,
}
/// the smallest row from `from` on that is in the set
fn after(set: &[u64], from: usize) -> Option<usize> {
    let mut w = from / 64;
    let mut m = *set.get(w)? & (u64::MAX << (from % 64));
    while m == 0 {
        w += 1;
        m = *set.get(w)?;
    }
    Some(w * 64 + m.trailing_zeros() as usize)
}
fn put(set: &mut [u64], x: u32) {
    set[x as usize / 64] |= 1 << (x % 64);
}
/// a + k * b, without the number `skip` of a; `turn` tells which numbers came (true) and went
fn axpy(a: &mut Vec<(u32, Q)>, skip: u32, k: &Q, b: &[(u32, Q)], o: &mut Vec<(u32, Q)>, mut turn: impl FnMut(u32, bool)) {
    o.clear();
    o.reserve(a.len() + b.len());
    let mut j = 0;
    for (x, q) in a.drain(..) {
        if x == skip {
            continue;
        }
        while j < b.len() && b[j].0 < x {
            turn(b[j].0, true);
            o.push((b[j].0, k.mul(&b[j].1)));
            j += 1;
        }
        if j < b.len() && b[j].0 == x {
            let s = q.add(&k.mul(&b[j].1));
            if s.is0() {
                turn(x, false);
            } else {
                o.push((x, s));
            }
            j += 1;
        } else {
            o.push((x, q));
        }
    }
    for e in &b[j..] {
        turn(e.0, true);
        o.push((e.0, k.mul(&e.1)));
    }
    std::mem::swap(a, o);
}
/// `axpy` for a row of whole i64 numbers already scaled by the factor: the same entries, the same
/// `turn` calls, the same order of numbers turned; the products were checked to fit i64 by the caller,
/// so a scaled entry is the exact Q the general path would write.
fn axpy_fast(
    a: &mut Vec<(u32, Q)>,
    skip: u32,
    b: &[(u32, Q)],
    scaled: &[i64],
    o: &mut Vec<(u32, Q)>,
    mut turn: impl FnMut(u32, bool),
) {
    o.clear();
    o.reserve(a.len() + b.len());
    let mut j = 0;
    for (x, q) in a.drain(..) {
        if x == skip {
            continue;
        }
        while j < b.len() && b[j].0 < x {
            turn(b[j].0, true);
            o.push((b[j].0, Q::int(N::S(scaled[j] as i128))));
            j += 1;
        }
        if j < b.len() && b[j].0 == x {
            let s = q.add(&Q::int(N::S(scaled[j] as i128)));
            if s.is0() {
                turn(x, false);
            } else {
                o.push((x, s));
            }
            j += 1;
        } else {
            o.push((x, q));
        }
    }
    for e in j..b.len() {
        turn(b[e].0, true);
        o.push((b[e].0, Q::int(N::S(scaled[e] as i128))));
    }
    std::mem::swap(a, o);
}

/// notes that a row has a number, or has it no more
fn turn(has: &mut [Vec<u64>], many: &mut [u32], row: usize, x: u32, came: bool) {
    let set = &mut has[x as usize];
    if set.len() <= row / 64 {
        set.resize(row / 64 + 1, 0);
    }
    set[row / 64] ^= 1 << (row % 64);
    if came {
        many[x as usize] += 1;
    } else {
        many[x as usize] -= 1;
    }
}
impl Simplex {
    pub fn var(&mut self) -> u32 {
        self.val.push(Q::zero());
        self.lo.push(None);
        self.hi.push(None);
        self.at.push(None);
        self.has.push(vec![]);
        self.many.push(0);
        if self.val.len() > self.out.len() * 64 {
            self.out.push(0);
        }
        self.val.len() as u32 - 1
    }
    /// a variable for a sum of others
    pub fn slack(&mut self, f: &[(u32, N)]) -> u32 {
        let mut c: Vec<(u32, Q)> = vec![];
        let mut v = Q::zero();
        for (x, k) in f {
            let k = Q::int(k.clone());
            v = v.add(&k.mul(&self.val[*x as usize]));
            match self.at[*x as usize] {
                Some(r) => axpy(&mut c, NONE, &k, &self.rows[r as usize].c, &mut self.next, |_, _| ()),
                None => axpy(&mut c, NONE, &k, &[(*x, Q::int(ONE))], &mut self.next, |_, _| ()),
            }
        }
        let s = self.var();
        self.val[s as usize] = v;
        self.at[s as usize] = Some(self.rows.len() as u32);
        self.written += c.iter().map(|e| e.1.weight()).sum::<usize>();
        for (x, _) in &c {
            turn(&mut self.has, &mut self.many, self.rows.len(), *x, true);
        }
        self.rows.push(Row { b: s, c });
        s
    }
    pub fn value(&self, x: u32) -> &Q {
        &self.val[x as usize]
    }
    /// How many rows the table has, and how many entries they hold in all.
    pub fn shape(&self) -> (usize, usize) {
        (self.rows.len(), self.rows.iter().map(|r| r.c.len()).sum())
    }
    pub fn bound(&self, x: u32, up: bool) -> Option<&Bd> {
        if up {
            self.hi[x as usize].as_ref()
        } else {
            self.lo[x as usize].as_ref()
        }
    }
    pub fn mark(&self) -> usize {
        self.trail.len()
    }
    pub fn undo(&mut self, m: usize) {
        while self.trail.len() > m {
            let (x, up, b) = self.trail.pop().expect("trail");
            if up {
                self.hi[x as usize] = b
            } else {
                self.lo[x as usize] = b
            }
        }
        self.dirty = true;
    }
    /// Ok(true) where the bound is new
    pub fn limit(&self, x: u32, up: bool) -> Option<N> {
        if up { &self.hi[x as usize] } else { &self.lo[x as usize] }.as_ref().map(|b| b.v.clone())
    }
    /// Whether a number lies within the bounds.
    pub fn between(&self, x: u32, k: &N) -> bool {
        let i = x as usize;
        self.lo[i].as_ref().is_none_or(|b| b.v <= *k) && self.hi[i].as_ref().is_none_or(|b| b.v >= *k)
    }
    pub fn assert(&mut self, x: u32, up: bool, v: &N, why: Why) -> Result<bool, Clash> {
        let i = x as usize;
        let (same, other) = if up { (&self.hi[i], &self.lo[i]) } else { (&self.lo[i], &self.hi[i]) };
        if let Some(b) = same {
            if if up { b.v <= *v } else { b.v >= *v } {
                return Ok(false);
            }
        }
        if let Some(b) = other {
            if if up { b.v > *v } else { b.v < *v } {
                return Err(vec![(Q::int(ONE), x, up, why), (Q::int(ONE), x, !up, b.why)]);
            }
        }
        let n = Some(Bd { v: v.clone(), why });
        let old = if up { std::mem::replace(&mut self.hi[i], n) } else { std::mem::replace(&mut self.lo[i], n) };
        self.trail.push((x, up, old));
        if self.at[i].is_some() {
            put(&mut self.out, x);
        } else {
            let q = Q::int(v.clone());
            if if up { self.val[i] > q } else { self.val[i] < q } {
                self.set(x, q);
            }
        }
        self.dirty = true;
        Ok(true)
    }
    fn coef(r: &Row, x: u32) -> Option<&Q> {
        r.c.binary_search_by_key(&x, |e| e.0).ok().map(|i| &r.c[i].1)
    }
    fn set(&mut self, x: u32, q: Q) {
        let d = q.sub(&self.val[x as usize]);
        if d.is0() {
            return;
        }
        let set = &self.has[x as usize];
        let mut i = 0;
        while let Some(at) = after(set, i) {
            let r = &self.rows[at];
            let k = Self::coef(r, x).expect("coefficient");
            let b = r.b as usize;
            self.val[b] = self.val[b].add(&k.mul(&d));
            self.written += self.val[b].weight();
            put(&mut self.out, r.b);
            i = at + 1;
        }
        self.val[x as usize] = q;
    }
    fn off(&self, x: u32) -> Option<bool> {
        let i = x as usize;
        let v = &self.val[i];
        if let Some(b) = &self.lo[i] {
            if v.cmp_int(&b.v).is_lt() {
                return Some(false);
            }
        }
        if let Some(b) = &self.hi[i] {
            if v.cmp_int(&b.v).is_gt() {
                return Some(true);
            }
        }
        None
    }
    fn free(&self, x: u32, up: bool) -> bool {
        let i = x as usize;
        match if up { &self.hi[i] } else { &self.lo[i] } {
            None => true,
            Some(b) => {
                let c = self.val[i].cmp_int(&b.v);
                if up {
                    c.is_lt()
                } else {
                    c.is_gt()
                }
            }
        }
    }
    fn pivot(&mut self, r: usize, x: u32) {
        self.pivots += 1;
        let b = self.rows[r].b;
        let k = Self::coef(&self.rows[r], x).expect("pivot").inv();
        let mk = k.neg();
        let mut c: Vec<(u32, Q)> = self.rows[r].c.iter().filter(|e| e.0 != x).map(|e| (e.0, e.1.mul(&mk))).collect();
        let p = c.partition_point(|e| e.0 < b);
        c.insert(p, (b, k));
        // The new row as whole i64 numbers, for the rows that the pivot writes: most coefficients of
        // a question are whole and small, and a row of them is scaled in lanes at once. The check is
        // on the largest entry against each row's factor, in i128, once per row; where it fails, or
        // where a number is a fraction or does not fit, the general `axpy` below does the row.
        let c64: Option<(Vec<i64>, u128)> = {
            let mut nums: Vec<i64> = Vec::with_capacity(c.len());
            let mut top: u128 = 0;
            let mut all = true;
            for e in &c {
                match if e.1.whole() { e.1.n.i64() } else { None } {
                    Some(v) => {
                        top = top.max((v as i128).unsigned_abs());
                        nums.push(v);
                    }
                    None => {
                        all = false;
                        break;
                    }
                }
            }
            if all { Some((nums, top)) } else { None }
        };
        let mut scaled: Vec<i64> = Vec::new();
        let (has, many) = (&mut self.has, &mut self.many);
        turn(has, many, r, x, false);
        turn(has, many, r, b, true);
        let mut from = 0;
        while let Some(i) = after(&has[x as usize], from) {
            from = i + 1;
            let q = Self::coef(&self.rows[i], x).expect("coefficient").clone();
            turn(has, many, i, x, false);
            let row = &mut self.rows[i].c;
            let fast = c64.as_ref().zip(if q.whole() { q.n.i64() } else { None }).and_then(|((nums, top), qi)| {
                // every product qi*c fits i64 exactly when |qi| * max|c| <= i64::MAX: the positive
                // end of the products is that large, whatever the signs, and 2^63 itself is outside
                let prod = (qi as i128).unsigned_abs() * *top;
                if prod <= i64::MAX as u128 {
                    scaled.clear();
                    scaled.resize(nums.len(), 0);
                    crate::base::vecops::scale_i64(&mut scaled, nums, qi);
                    Some(())
                } else {
                    None
                }
            });
            if fast.is_some() {
                axpy_fast(row, x, &c, &scaled, &mut self.next, |y, came| turn(has, many, i, y, came));
            } else {
                axpy(row, x, &q, &c, &mut self.next, |y, came| turn(has, many, i, y, came));
            }
            let w = row.iter().map(|e| e.1.weight()).sum::<usize>();
            self.written += w;
            self.own += w;
            if self.left.is_some_and(|n| self.own > n) {
                // The question is given up, and the sums with it.
                break;
            }
        }
        let w = c.iter().map(|e| e.1.weight()).sum::<usize>();
        self.written += w;
        self.own += w;
        self.rows[r] = Row { b: x, c };
        put(&mut self.out, x);
        self.at[x as usize] = Some(r as u32);
        self.at[b as usize] = None;
    }
    /// `left` steps at most; `full` says that they did not suffice.
    pub fn check(&mut self, left: usize) -> Result<(), Clash> {
        if !self.dirty {
            return Ok(());
        }
        let mut n = 0;
        self.own = 0;
        self.left = Some(left);
        loop {
            // the smallest variable of a row that is outside its bounds
            let mut best = None;
            while let Some(x) = after(&self.out, 0) {
                if let Some((r, up)) = self.at[x].and_then(|r| Some((r as usize, self.off(x as u32)?))) {
                    best = Some((x as u32, r, up));
                    break;
                }
                self.out[x / 64] &= !(1 << (x % 64));
            }
            let Some((b, r, up)) = best else {
                self.dirty = false;
                return Ok(());
            };
            n += 1;
            if self.own > left {
                self.full = true;
                return Ok(());
            }
            // the value must fall where it is above its upper bound
            let mut pick: Option<(u32, u32)> = None;
            for (x, k) in &self.rows[r].c {
                let rise = (k.sgn() > 0) != up;
                if self.free(*x, rise) {
                    if n > 60 {
                        pick = Some((0, *x));
                        break;
                    }
                    let w = self.many[*x as usize];
                    if pick.map_or(true, |p| w < p.0) {
                        pick = Some((w, *x));
                    }
                }
            }
            let goal = Q::int(if up { &self.hi } else { &self.lo }[b as usize].as_ref().expect("bound").v.clone());
            match pick {
                None => {
                    let mut c = vec![(
                        Q::int(ONE),
                        b,
                        up,
                        if up { &self.hi } else { &self.lo }[b as usize].as_ref().expect("bound").why,
                    )];
                    for (x, k) in &self.rows[r].c {
                        let rise = (k.sgn() > 0) != up;
                        let w = if rise { &self.hi } else { &self.lo }[*x as usize].as_ref().expect("bound").why;
                        c.push((if k.sgn() < 0 { k.neg() } else { k.clone() }, *x, rise, w));
                    }
                    return Err(c);
                }
                Some((_, x)) => {
                    let k = Self::coef(&self.rows[r], x).expect("coefficient").clone();
                    let d = goal.sub(&self.val[b as usize]).mul(&k.inv());
                    let v = self.val[x as usize].add(&d);
                    self.set(x, v);
                    self.pivot(r, x);
                }
            }
        }
    }
    /// the largest (smallest) value of x under the bounds, None without one; the table must be checked
    pub fn best(&mut self, x: u32, up: bool) -> Option<Q> {
        if self.at[x as usize].is_none() {
            return if let Some(i) = after(&self.has[x as usize], 0) {
                self.pivot(i, x);
                self.best(x, up)
            } else {
                self.bound(x, up).map(|b| Q::int(b.v.clone()))
            };
        }
        for _ in 0..400 {
            let r = self.at[x as usize].expect("row") as usize;
            let Some((y, rise)) =
                self.rows[r].c.iter().map(|(y, k)| (*y, (k.sgn() > 0) == up)).find(|(y, rise)| self.free(*y, *rise))
            else {
                return Some(self.val[x as usize].clone());
            };
            // how far y can go
            let mut lim: Option<(Q, u32, Option<usize>)> =
                (if rise { &self.hi } else { &self.lo })[y as usize].as_ref().map(|b| {
                    let d = Q::int(b.v.clone()).sub(&self.val[y as usize]);
                    (if rise { d } else { d.neg() }, y, None)
                });
            let mut from = 0;
            while let Some(i) = after(&self.has[y as usize], from) {
                from = i + 1;
                let q = &self.rows[i];
                if let Some(k) = Self::coef(q, y) {
                    let u = (k.sgn() > 0) == rise;
                    if let Some(b) = if u { &self.hi } else { &self.lo }[q.b as usize].as_ref() {
                        let d = Q::int(b.v.clone()).sub(&self.val[q.b as usize]).mul(&k.inv());
                        let d = if rise { d } else { d.neg() };
                        if lim.as_ref().map_or(true, |l| d < l.0 || d == l.0 && q.b < l.1) {
                            lim = Some((d, q.b, Some(i)));
                        }
                    }
                }
            }
            let (d, _, i) = lim?;
            let v = self.val[y as usize].add(&if rise { d } else { d.neg() });
            self.set(y, v);
            if let Some(i) = i {
                if self.rows[i].b == x {
                    return Some(self.val[x as usize].clone());
                }
                self.pivot(i, y);
            }
        }
        None
    }
    /// for a number that is a fraction: a sum that whole numbers keep below it, with its limit, and the bounds it comes from
    pub fn cut(&self, x: u32) -> Option<(Vec<(u32, N)>, N, Clash)> {
        let r = &self.rows[self.at[x as usize]? as usize];
        let bd = |y: u32| {
            [(false, &self.lo[y as usize]), (true, &self.hi[y as usize])]
                .into_iter()
                .find_map(|(up, b)| b.as_ref().filter(|b| self.val[y as usize] == Q::int(b.v.clone())).map(|b| (up, b)))
        };
        // a number that is at no bound goes to the other side with its whole factor
        let mut v = self.val[x as usize].clone();
        for (y, k) in &r.c {
            if bd(*y).is_none() {
                if !k.whole() {
                    return None;
                }
                v = v.sub(&k.mul(&self.val[*y as usize]));
            }
        }
        if v.whole() {
            return None;
        }
        let (mut best, mut size): (Option<(Vec<(u32, N)>, N, Clash)>, usize) = (None, usize::MAX);
        // each number at its bound is the bound and a rest that is not below 0; the factors of the rests are made whole
        for down in [true, false] {
            let mut f = vec![(x, ONE)];
            let mut lim = if down { v.floor() } else { v.neg().floor().neg() };
            let mut c: Clash = vec![];
            for (y, k) in &r.c {
                let Some((up, b)) = bd(*y) else {
                    f.push((*y, k.n.neg()));
                    continue;
                };
                let a = if up { k.neg() } else { k.clone() };
                let w = if down { a.neg().floor().neg() } else { a.floor() };
                let l = Q::int(w.clone()).sub(&a);
                let l = if down { l } else { l.neg() };
                if !l.is0() {
                    c.push((l, *y, up, b.why));
                }
                // x - w * rest, the rest is y - b or b - y
                let e = if up { w.clone() } else { w.neg() };
                if !e.is0() {
                    lim = lim.add(&e.mul(&b.v));
                    f.push((*y, e));
                }
            }
            if c.len() < size {
                size = c.len();
                if !down {
                    for z in f.iter_mut() {
                        z.1 = z.1.neg();
                    }
                    lim = lim.neg();
                }
                best = Some((f, lim, c));
            }
        }
        best
    }
}
