//! One term as flat post-order arrays, evaluated over four candidate assignments at a time.
//!
//! `compile` answers `None` wherever the lane evaluation could differ from `Model::at`: a number
//! outside i64, a divisor that may be 0, a word operation of a possibly negative number, a function
//! whose value is not known here, an interval that leaves i64 at any node. The intervals are
//! computed over the assignments the caller will ask about, in i128, so where compilation succeeds
//! no lane operation overflows, divides by 0, or is undefined, and the four results are the four
//! scalar ones. The caller still checks every candidate it reports with `Model::at`.
use super::eval::is_exact;
use super::num::N;
use super::term::*;
use crate::base::vecops;
use crate::vc::fast::HashMap;

const CONST: u8 = 0;
const VAR: u8 = 1;
const ADD: u8 = 2;
const MUL: u8 = 3;
const DIV: u8 = 4;
const MOD: u8 = 5;
const LE: u8 = 6;
const EQ: u8 = 7;
const NOT: u8 = 8;
const AND: u8 = 9;
const OR: u8 = 10;
const ITE: u8 = 11;
const SHR: u8 = 12;
const WAND: u8 = 13;
const WOR: u8 = 14;
const WXOR: u8 = 15;
const MULWU: u8 = 16;
const MULWS: u8 = 17;

/// A term in post-order: children stand before their parents, in parallel arrays.
pub struct Flat {
    kind: Vec<u8>,
    x: Vec<u32>,
    y: Vec<u32>,
    z: Vec<u32>,
    val: Vec<i64>,
}

#[derive(Clone, Copy)]
pub struct Iv {
    pub lo: i128,
    pub hi: i128,
}
fn fits(v: Iv) -> Option<Iv> {
    if v.lo < i64::MIN as i128 || v.hi > i64::MAX as i128 {
        None
    } else {
        Some(v)
    }
}
fn iv_add(a: Iv, b: Iv) -> Option<Iv> {
    fits(Iv { lo: a.lo.checked_add(b.lo)?, hi: a.hi.checked_add(b.hi)? })
}
fn iv_mul(a: Iv, b: Iv) -> Option<Iv> {
    let ps = [a.lo, a.lo, a.hi, a.hi];
    let qs = [b.lo, b.hi, b.lo, b.hi];
    let (mut lo, mut hi) = (i128::MAX, i128::MIN);
    for i in 0..4 {
        let p = ps[i].checked_mul(qs[i])?;
        lo = lo.min(p);
        hi = hi.max(p);
    }
    fits(Iv { lo, hi })
}
fn iv_div(a: Iv, d: Iv) -> Option<(Iv, Iv)> {
    if d.lo <= 0 && 0 <= d.hi {
        return None;
    }
    let (mut lo, mut hi) = (i128::MAX, i128::MIN);
    for x in [a.lo, a.hi] {
        for y in [d.lo, d.hi, -1, 1] {
            if y < d.lo || y > d.hi || y == 0 {
                continue;
            }
            let q = x.checked_div_euclid(y)?;
            lo = lo.min(q);
            hi = hi.max(q);
        }
    }
    let q = fits(Iv { lo, hi })?;
    let top = d.lo.unsigned_abs().max(d.hi.unsigned_abs());
    if top == 0 {
        return None;
    }
    let r = fits(Iv { lo: 0, hi: (top - 1) as i128 })?;
    Some((q, r))
}
fn small(n: &N) -> Option<i64> {
    match n {
        N::S(v) if *v >= i64::MIN as i128 && *v <= i64::MAX as i128 => Some(*v as i64),
        _ => None,
    }
}

struct Build {
    kind: Vec<u8>,
    x: Vec<u32>,
    y: Vec<u32>,
    z: Vec<u32>,
    val: Vec<i64>,
    iv: Vec<Iv>,
}
impl Build {
    fn push(&mut self, kind: u8, x: u32, y: u32, z: u32, val: i64, iv: Iv) -> Option<u32> {
        let iv = fits(iv)?;
        self.kind.push(kind);
        self.x.push(x);
        self.y.push(y);
        self.z.push(z);
        self.val.push(val);
        self.iv.push(iv);
        Some(self.iv.len() as u32 - 1)
    }
    fn at(&mut self, t: T, vars: &[(T, Iv)], c: &HashMap<T, N>, env: &[(T, N)]) -> Option<u32> {
        let n = node(t);
        match &n.op {
            Op::Num(b) => {
                let v = small(&N::of(b))?;
                self.push(CONST, 0, 0, 0, v, Iv { lo: v as i128, hi: v as i128 })
            }
            Op::Tru(v) => {
                let v = i64::from(*v);
                self.push(CONST, 0, 0, 0, v, Iv { lo: v as i128, hi: v as i128 })
            }
            Op::Bound(_) => {
                if let Some(slot) = vars.iter().position(|(v, _)| *v == t) {
                    let iv = vars[slot].1;
                    let i = self.push(VAR, slot as u32, 0, 0, 0, iv)?;
                    return Some(i);
                }
                let v = env.iter().find(|e| e.0 == t).and_then(|e| small(&e.1))?;
                self.push(CONST, 0, 0, 0, v, Iv { lo: v as i128, hi: v as i128 })
            }
            Op::Const(_) => {
                let v = small(c.get(&t)?)?;
                self.push(CONST, 0, 0, 0, v, Iv { lo: v as i128, hi: v as i128 })
            }
            Op::App(f) => {
                if is_exact(f) {
                    return self.app_exact(t, f, vars, c, env);
                }
                let v = small(c.get(&t)?)?;
                self.push(CONST, 0, 0, 0, v, Iv { lo: v as i128, hi: v as i128 })
            }
            Op::Add | Op::Mul | Op::Div | Op::Mod | Op::Le | Op::Eq => {
                let (a, b) = (self.at(n.a[0], vars, c, env)?, self.at(n.a[1], vars, c, env)?);
                let (ia, ib) = (self.iv[a as usize], self.iv[b as usize]);
                match n.op {
                    Op::Add => self.push(ADD, a, b, 0, 0, iv_add(ia, ib)?),
                    Op::Mul => self.push(MUL, a, b, 0, 0, iv_mul(ia, ib)?),
                    Op::Div => self.push(DIV, a, b, 0, 0, iv_div(ia, ib)?.0),
                    Op::Mod => self.push(MOD, a, b, 0, 0, iv_div(ia, ib)?.1),
                    Op::Le => self.push(LE, a, b, 0, 0, Iv { lo: 0, hi: 1 }),
                    _ => self.push(EQ, a, b, 0, 0, Iv { lo: 0, hi: 1 }),
                }
            }
            Op::Not => {
                let a = self.at(n.a[0], vars, c, env)?;
                self.push(NOT, a, 0, 0, 0, Iv { lo: 0, hi: 1 })
            }
            Op::And | Op::Or => {
                let kind = if n.op == Op::And { AND } else { OR };
                let mut cur = self.at(n.a[0], vars, c, env)?;
                for &ch in &n.a[1..] {
                    let b = self.at(ch, vars, c, env)?;
                    cur = self.push(kind, cur, b, 0, 0, Iv { lo: 0, hi: 1 })?;
                }
                Some(cur)
            }
            Op::Ite => {
                let (cc, a, b) = (
                    self.at(n.a[0], vars, c, env)?,
                    self.at(n.a[1], vars, c, env)?,
                    self.at(n.a[2], vars, c, env)?,
                );
                let (ia, ib) = (self.iv[a as usize], self.iv[b as usize]);
                self.push(ITE, cc, a, b, 0, Iv { lo: ia.lo.min(ib.lo), hi: ia.hi.max(ib.hi) })
            }
            Op::All(_) => None,
        }
    }
    fn app_exact(&mut self, t: T, f: &str, vars: &[(T, Iv)], c: &HashMap<T, N>, env: &[(T, N)]) -> Option<u32> {
        let n = node(t);
        let (a, b) = (self.at(n.a[0], vars, c, env)?, self.at(n.a[1], vars, c, env)?);
        let (ia, ib) = (self.iv[a as usize], self.iv[b as usize]);
        match f {
            "mul!" => self.push(MUL, a, b, 0, 0, iv_mul(ia, ib)?),
            "div!" => self.push(DIV, a, b, 0, 0, iv_div(ia, ib)?.0),
            "mod!" => self.push(MOD, a, b, 0, 0, iv_div(ia, ib)?.1),
            "f:shr" => {
                if ia.lo < 0 || ib.lo < 0 {
                    return None;
                }
                self.push(SHR, a, b, 0, 0, Iv { lo: 0, hi: ia.hi })
            }
            "f:and" | "f:w|" | "f:w^" => {
                if ia.lo < 0 || ib.lo < 0 {
                    return None;
                }
                let hi = match f {
                    "f:and" => ia.hi.min(ib.hi),
                    _ => (ia.hi as u64 | ib.hi as u64) as i128,
                };
                let kind = match f {
                    "f:and" => WAND,
                    "f:w|" => WOR,
                    _ => WXOR,
                };
                self.push(kind, a, b, 0, 0, Iv { lo: 0, hi })
            }
            _ => {
                let ty = f.strip_prefix("f:mulw:")?;
                let w = super::prog::width(ty);
                let signed = ty.starts_with('i');
                // the result of wrapping lies in the full range of the type; outside i64 that is
                // unsigned widths of 64 and more and every width above 64 signed
                if w > 64 || !signed && w == 64 {
                    return None;
                }
                let (lo, hi) = if signed {
                    (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
                } else {
                    (0, (1i128 << w) - 1)
                };
                let kind = if signed { MULWS } else { MULWU };
                self.push(kind, a, b, 0, w as i64, Iv { lo, hi })
            }
        }
    }
}

impl Flat {
    /// The term over the given variables, each with the range its assignments stay in, the known
    /// values of ground terms, and the environment. `None` where lanes could differ from scalar.
    pub fn compile(t: T, vars: &[(T, Iv)], c: &HashMap<T, N>, env: &[(T, N)]) -> Option<Flat> {
        for (_, iv) in vars {
            fits(*iv)?;
        }
        let mut b = Build { kind: vec![], x: vec![], y: vec![], z: vec![], val: vec![], iv: vec![] };
        let root = b.at(t, vars, c, env)?;
        // only the part the root reaches is kept, which is all of it: children precede parents
        debug_assert_eq!(root as usize + 1, b.kind.len());
        Some(Flat { kind: b.kind, x: b.x, y: b.y, z: b.z, val: b.val })
    }
    /// The value under four assignments at once. `slots[s]` holds the four values of variable s;
    /// `vals` is scratch with one entry per node. The result is the root node's four values.
    pub fn eval4(&self, slots: &[[i64; 4]], vals: &mut Vec<[i64; 4]>) {
        vals.resize(self.kind.len(), [0; 4]);
        for i in 0..self.kind.len() {
            let (x, y, z) = (self.x[i] as usize, self.y[i] as usize, self.z[i] as usize);
            match self.kind[i] {
                CONST => vals[i] = [self.val[i]; 4],
                VAR => vals[i] = slots[x],
                ADD => {
                    let (a, b) = (vals[x], vals[y]);
                    vecops::add_i64(&mut vals[i], &a, &b);
                }
                MUL => {
                    let (a, b) = (vals[x], vals[y]);
                    vecops::mul_i64(&mut vals[i], &a, &b);
                }
                DIV => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = a[l].div_euclid(b[l]);
                    }
                }
                MOD => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = a[l].rem_euclid(b[l]);
                    }
                }
                LE => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = i64::from(a[l] <= b[l]);
                    }
                }
                EQ => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = i64::from(a[l] == b[l]);
                    }
                }
                NOT => {
                    let a = vals[x];
                    for l in 0..4 {
                        vals[i][l] = i64::from(a[l] == 0);
                    }
                }
                AND => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = i64::from(a[l] == 1 && b[l] == 1);
                    }
                }
                OR => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = i64::from(a[l] == 1 || b[l] == 1);
                    }
                }
                ITE => {
                    let (a, b, e) = (vals[x], vals[y], vals[z]);
                    for l in 0..4 {
                        vals[i][l] = if a[l] == 1 { b[l] } else { e[l] };
                    }
                }
                SHR => {
                    let (a, b) = (vals[x], vals[y]);
                    // a is not below 0 (compile demands it); a shift of 64 and more gives 0, as the
                    // scalar division by 2^k does, and past 4096 the scalar word operation gives 0 too
                    for l in 0..4 {
                        vals[i][l] = if b[l] >= 64 { 0 } else { a[l] >> b[l] };
                    }
                }
                WAND => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = a[l] & b[l];
                    }
                }
                WOR => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = a[l] | b[l];
                    }
                }
                WXOR => {
                    let (a, b) = (vals[x], vals[y]);
                    for l in 0..4 {
                        vals[i][l] = a[l] ^ b[l];
                    }
                }
                MULWU | MULWS => {
                    let (a, b) = (vals[x], vals[y]);
                    let w = self.val[i] as u32;
                    for l in 0..4 {
                        let p = a[l] as i128 * b[l] as i128;
                        let all = 1i128 << w;
                        let mut r = p.rem_euclid(all);
                        if self.kind[i] == MULWS && r >= all / 2 {
                            r -= all;
                        }
                        vals[i][l] = r as i64;
                    }
                }
                _ => unreachable!("a kind of compile"),
            }
        }
    }
    pub fn root(&self, vals: &[[i64; 4]]) -> [i64; 4] {
        vals[self.kind.len() - 1]
    }
}

/// The range of a variable over the spots it can take in a grid; `None` outside i64.
pub fn range_of(values: &[N]) -> Option<Iv> {
    let (mut lo, mut hi) = (i128::MAX, i128::MIN);
    for v in values {
        let v = small(v)?;
        lo = lo.min(v as i128);
        hi = hi.max(v as i128);
    }
    if values.is_empty() {
        return Some(Iv { lo: 0, hi: 0 });
    }
    Some(Iv { lo, hi })
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::vc::eval::Model;

    fn eval_both(t: T, var: T, vals: [i64; 4]) -> Option<[i64; 4]> {
        let c = HashMap::default();
        let iv = Iv { lo: *vals.iter().min().unwrap() as i128, hi: *vals.iter().max().unwrap() as i128 };
        let f = Flat::compile(t, &[(var, iv)], &c, &[])?;
        let mut m = Model::default();
        let slots = [vals];
        let mut got = [0i64; 4];
        let mut scratch = vec![];
        f.eval4(&slots, &mut scratch);
        got = f.root(&scratch);
        for l in 0..4 {
            let m_at = m.at(t, &[(var, N::S(vals[l] as i128))]);
            assert_eq!(N::S(got[l] as i128), m_at, "lane {l}");
        }
        Some(got)
    }
    #[test]
    fn lanes_match_scalar() {
        let x = bound(Sort::Int);
        let t = and(vec![le(int(0), add(mul(x, x), int(3))), le(x, int(100))]);
        // a boolean body over x*x+3 >= 0 and x <= 100: true on the lanes, false at 200
        eval_both(t, x, [0, 5, -7, 100]).unwrap();
        let t2 = app("div!", vec![add(x, int(10)), int(3)], Sort::Int);
        eval_both(t2, x, [0, 1, -20, 17]).unwrap();
        let t3 = app("f:and", vec![x, int(0b1011)], Sort::Int);
        eval_both(t3, x, [6, 12, 0, 255]).unwrap();
        let t4 = app("f:mulw:i8", vec![x, x], Sort::Int);
        eval_both(t4, x, [20, -30, 100, 3]).unwrap();
        let t5 = ite(le(x, int(0)), int(-1), mul(x, x));
        eval_both(t5, x, [-5, 0, 3, 9]).unwrap();
    }
    #[test]
    fn refuses_what_lanes_cannot() {
        let x = bound(Sort::Int);
        // division by a variable that may be 0
        let t = app("div!", vec![int(10), x], Sort::Int);
        let c = HashMap::default();
        let iv = Iv { lo: -2, hi: 3 };
        assert!(Flat::compile(t, &[(x, iv)], &c, &[]).is_none());
        // x*x may leave i64 over the full range
        let t2 = mul(x, x);
        assert!(Flat::compile(t2, &[(x, Iv { lo: i64::MIN as i128, hi: i64::MAX as i128 })], &c, &[]).is_none());
        // an unknown function without a known value
        let t3 = app("f:gabbro.pages.pages.len:usize", vec![x], Sort::Int);
        assert!(Flat::compile(t3, &[(x, iv)], &c, &[]).is_none());
    }
}
