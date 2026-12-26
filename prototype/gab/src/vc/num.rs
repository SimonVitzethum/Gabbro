//! Whole numbers and fractions of the search: small ones in 128 bits, others as `Big`.
use super::big::Big;
use std::cmp::Ordering;
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum N {
    S(i128),
    B(Big),
}
use N::*;
pub const ZERO: N = S(0);
pub const ONE: N = S(1);
fn gcd64(mut a: u64, mut b: u64) -> u64 {
    // Binary gcd: no divisions; measured about 1.7x the modulo Euclid on
    // 600k mixed pairs, and Q normalization calls this on every fraction
    // operation in the search.
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = a.trailing_zeros().min(b.trailing_zeros());
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}
fn gcds(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        if a >> 64 == 0 && b >> 64 == 0 {
            return gcd64(a as u64, b as u64) as u128;
        }
        (a, b) = (b, a % b);
    }
    a
}
impl N {
    pub fn of(b: &Big) -> N {
        b.i128().map_or_else(|| B(b.clone()), S)
    }
    pub fn i64(&self) -> Option<i64> {
        match self {
            S(x) if *x >= i64::MIN as i128 && *x <= i64::MAX as i128 => Some(*x as i64),
            _ => None,
        }
    }
    pub fn big(&self) -> Big {
        match self {
            S(x) => Big::from128(*x),
            B(b) => b.clone(),
        }
    }
    pub fn add(&self, o: &N) -> N {
        if let (S(a), S(b)) = (self, o) {
            if let Some(c) = a.checked_add(*b) {
                return S(c);
            }
        }
        N::of(&self.big().add(&o.big()))
    }
    pub fn neg(&self) -> N {
        if let S(a) = self {
            if let Some(c) = a.checked_neg() {
                return S(c);
            }
        }
        N::of(&self.big().neg())
    }
    pub fn sub(&self, o: &N) -> N {
        if let (S(a), S(b)) = (self, o) {
            if let Some(c) = a.checked_sub(*b) {
                return S(c);
            }
        }
        N::of(&self.big().sub(&o.big()))
    }
    pub fn mul(&self, o: &N) -> N {
        if let (S(a), S(b)) = (self, o) {
            // two of 64 bits have a product of 128
            if *a as i64 as i128 == *a && *b as i64 as i128 == *b {
                return S(a.wrapping_mul(*b));
            }
            if let Some(c) = a.checked_mul(*b) {
                return S(c);
            }
        }
        N::of(&self.big().mul(&o.big()))
    }
    /// quotient rounded so that 0 <= remainder < |d|
    pub fn divmod(&self, o: &N) -> (N, N) {
        if let (S(a), S(b)) = (self, o) {
            if let (Ok(a), Ok(b)) = (i64::try_from(*a), i64::try_from(*b)) {
                if let Some(q) = a.checked_div_euclid(b) {
                    return (S(q as i128), S(a.rem_euclid(b) as i128));
                }
            }
            if let Some(q) = a.checked_div_euclid(*b) {
                return (S(q), S(a.rem_euclid(*b)));
            }
        }
        let (q, r) = self.big().divmod(&o.big()).expect("divisor");
        (N::of(&q), N::of(&r))
    }
    pub fn sgn(&self) -> i32 {
        match self {
            S(a) => a.signum() as i32,
            B(b) => {
                if b.is_neg() {
                    -1
                } else {
                    1
                }
            }
        }
    }
    pub fn is0(&self) -> bool {
        matches!(self, S(0))
    }
    pub fn abs(&self) -> N {
        if self.sgn() < 0 {
            self.neg()
        } else {
            self.clone()
        }
    }
    pub fn gcd(&self, o: &N) -> N {
        if let (S(a), S(b)) = (self, o) {
            let g = gcds(a.unsigned_abs(), b.unsigned_abs());
            if g <= i128::MAX as u128 {
                return S(g as i128);
            }
        }
        let (mut a, mut b) = (self.abs(), o.abs());
        while !b.is0() {
            if let (S(_), S(_)) = (&a, &b) {
                return a.gcd(&b);
            }
            let r = a.divmod(&b).1;
            a = b;
            b = r;
        }
        a
    }
}
impl PartialOrd for N {
    fn partial_cmp(&self, o: &N) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for N {
    fn cmp(&self, o: &N) -> Ordering {
        if let (S(a), S(b)) = (self, o) {
            a.cmp(b)
        } else {
            self.big().cmp(&o.big())
        }
    }
}
/// a fraction in lowest terms, the lower number above 0
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Q {
    pub n: N,
    pub d: N,
}
impl Q {
    pub fn int(n: N) -> Q {
        Q { n, d: ONE }
    }
    /// What it costs to compute with it: 1 up to 128 bits, then the square of how many times 128 bits it has.
    pub fn weight(&self) -> usize {
        match (&self.n, &self.d) {
            (S(_), S(_)) => 1,
            (n, d) => n.big().bits().max(d.big().bits()).div_ceil(128).max(1).pow(2),
        }
    }
    pub fn zero() -> Q {
        Q { n: ZERO, d: ONE }
    }
    pub fn new(n: N, d: N) -> Q {
        if d == ONE {
            return Q { n, d };
        }
        let g = n.gcd(&d);
        let g = if d.sgn() < 0 { g.neg() } else { g };
        if g == ONE {
            return Q { n, d };
        }
        Q { n: n.divmod(&g).0, d: d.divmod(&g).0 }
    }
    /// Nothing has the lower number 1.
    fn zero_whole(self) -> Q {
        if self.is0() { Q::zero() } else { self }
    }
    pub fn whole(&self) -> bool {
        self.d == ONE
    }
    pub fn add(&self, o: &Q) -> Q {
        if self.whole() && o.whole() {
            return Q::int(self.n.add(&o.n));
        }
        // only what the two lower numbers share can be shared by the sum, so no divisor of a product is searched
        let g = self.d.gcd(&o.d);
        if g == ONE {
            return Q { n: self.n.mul(&o.d).add(&o.n.mul(&self.d)), d: self.d.mul(&o.d) }.zero_whole();
        }
        let (a, b) = (self.d.divmod(&g).0, o.d.divmod(&g).0);
        let n = self.n.mul(&b).add(&o.n.mul(&a));
        let h = n.gcd(&g);
        Q { n: n.divmod(&h).0, d: a.mul(&o.d.divmod(&h).0) }.zero_whole()
    }
    pub fn neg(&self) -> Q {
        Q { n: self.n.neg(), d: self.d.clone() }
    }
    pub fn sub(&self, o: &Q) -> Q {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Q) -> Q {
        if self.whole() && o.whole() {
            return Q::int(self.n.mul(&o.n));
        }
        let (g, h) = (self.n.gcd(&o.d), o.n.gcd(&self.d));
        let part = |x: &N, g: &N| if *g == ONE { x.clone() } else { x.divmod(g).0 };
        Q { n: part(&self.n, &g).mul(&part(&o.n, &h)), d: part(&self.d, &h).mul(&part(&o.d, &g)) }.zero_whole()
    }
    pub fn inv(&self) -> Q {
        if self.n.sgn() < 0 {
            Q { n: self.d.neg(), d: self.n.neg() }
        } else {
            Q { n: self.d.clone(), d: self.n.clone() }
        }
    }
    /// Compares with a whole number.
    pub fn cmp_int(&self, k: &N) -> Ordering {
        if self.whole() { self.n.cmp(k) } else { self.n.cmp(&k.mul(&self.d)) }
    }
    pub fn is0(&self) -> bool {
        self.n.is0()
    }
    pub fn sgn(&self) -> i32 {
        self.n.sgn()
    }
    pub fn floor(&self) -> N {
        if self.whole() {
            self.n.clone()
        } else {
            self.n.divmod(&self.d).0
        }
    }
}
impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        if self.d == o.d {
            self.n.cmp(&o.n)
        } else {
            self.n.mul(&o.d).cmp(&o.n.mul(&self.d))
        }
    }
}
