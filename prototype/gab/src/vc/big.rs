//! Exact whole numbers without a width.
use std::cmp::Ordering;
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Big {
    neg: bool,
    m: Vec<u32>,
}
fn trim(mut v: Vec<u32>) -> Vec<u32> {
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}
fn cmpm(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}
fn addm(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut r = Vec::new();
    let mut c = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = c + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
        r.push((s & 0xffff_ffff) as u32);
        c = s >> 32;
    }
    if c > 0 {
        r.push(c as u32);
    }
    r
}
fn subm(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut r = Vec::new();
    let mut c = 0i64;
    for i in 0..a.len() {
        let mut s = a[i] as i64 - c - *b.get(i).unwrap_or(&0) as i64;
        c = 0;
        if s < 0 {
            s += 1 << 32;
            c = 1;
        }
        r.push(s as u32);
    }
    trim(r)
}
/// long division of magnitudes, one digit of 32 bits at a time
fn divm(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    if cmpm(a, b) == Ordering::Less {
        return (vec![], a.to_vec());
    }
    if b.len() == 1 {
        let mut q = vec![0; a.len()];
        let mut c = 0u64;
        for i in (0..a.len()).rev() {
            let x = c << 32 | a[i] as u64;
            q[i] = (x / b[0] as u64) as u32;
            c = x % b[0] as u64;
        }
        return (trim(q), trim(vec![c as u32]));
    }
    let s = b[b.len() - 1].leading_zeros();
    let sh = |v: &[u32]| -> Vec<u32> {
        let mut r = vec![0u32; v.len() + 1];
        for (i, x) in v.iter().enumerate() {
            let y = (*x as u64) << s;
            r[i] |= y as u32;
            r[i + 1] |= (y >> 32) as u32;
        }
        r
    };
    let mut u = sh(a);
    let v = trim(sh(b));
    let n = v.len();
    let m = u.len() - n;
    let mut q = vec![0u32; m];
    for j in (0..m).rev() {
        let x = (u[j + n] as u64) << 32 | u[j + n - 1] as u64;
        let mut e = x / v[n - 1] as u64;
        let mut r = x % v[n - 1] as u64;
        while e >> 32 != 0 || e * v[n - 2] as u64 > (r << 32 | u[j + n - 2] as u64) {
            e -= 1;
            r += v[n - 1] as u64;
            if r >> 32 != 0 {
                break;
            }
        }
        let (mut c, mut w) = (0u64, 0i64);
        for i in 0..n {
            let p = e * v[i] as u64 + c;
            c = p >> 32;
            let t = u[i + j] as i64 - w - (p & 0xffff_ffff) as i64;
            u[i + j] = t as u32;
            w = (t < 0) as i64;
        }
        let t = u[j + n] as i64 - w - c as i64;
        u[j + n] = t as u32;
        if t < 0 {
            e -= 1;
            let mut c = 0u64;
            for i in 0..n {
                let t = u[i + j] as u64 + v[i] as u64 + c;
                u[i + j] = t as u32;
                c = t >> 32;
            }
            u[j + n] = (u[j + n] as u64 + c) as u32;
        }
        q[j] = e as u32;
    }
    let mut r = vec![0u32; n];
    for i in 0..n {
        r[i] = ((u[i] as u64 | (u[i + 1] as u64) << 32) >> s) as u32;
    }
    (trim(q), trim(r))
}
impl Big {
    fn mk(neg: bool, m: Vec<u32>) -> Big {
        let m = trim(m);
        Big { neg: neg && !m.is_empty(), m }
    }
    pub fn from(n: i64) -> Big {
        let a = n.unsigned_abs();
        Big::mk(n < 0, vec![(a & 0xffff_ffff) as u32, (a >> 32) as u32])
    }
    pub fn parse(s: &str) -> Option<Big> {
        let (neg, t) = match s.strip_prefix('-') {
            Some(t) => (true, t),
            None => (false, s),
        };
        if t.is_empty() || !t.bytes().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let mut m: Vec<u32> = vec![];
        for c in t.bytes() {
            let mut k = (c - b'0') as u64;
            for d in m.iter_mut() {
                let x = *d as u64 * 10 + k;
                *d = (x & 0xffff_ffff) as u32;
                k = x >> 32;
            }
            if k > 0 {
                m.push(k as u32);
            }
        }
        Some(Big::mk(neg, m))
    }
    pub fn pow2(n: usize) -> Big {
        let mut m = vec![0; n / 32 + 1];
        m[n / 32] = 1u32 << (n % 32);
        Big::mk(false, m)
    }
    pub fn is_zero(&self) -> bool {
        self.m.is_empty()
    }
    pub fn is_neg(&self) -> bool {
        self.neg
    }
    pub fn neg(&self) -> Big {
        Big::mk(!self.neg, self.m.clone())
    }
    pub fn add(&self, o: &Big) -> Big {
        if self.neg == o.neg {
            return Big::mk(self.neg, addm(&self.m, &o.m));
        }
        match cmpm(&self.m, &o.m) {
            Ordering::Equal => Big::from(0),
            Ordering::Greater => Big::mk(self.neg, subm(&self.m, &o.m)),
            Ordering::Less => Big::mk(o.neg, subm(&o.m, &self.m)),
        }
    }
    pub fn sub(&self, o: &Big) -> Big {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Big) -> Big {
        let mut r = vec![0u32; self.m.len() + o.m.len() + 1];
        for (i, &a) in self.m.iter().enumerate() {
            let mut c = 0u64;
            let mut j = i;
            for &b in &o.m {
                let x = a as u64 * b as u64 + r[j] as u64 + c;
                r[j] = (x & 0xffff_ffff) as u32;
                c = x >> 32;
                j += 1;
            }
            while c > 0 {
                let x = r[j] as u64 + c;
                r[j] = (x & 0xffff_ffff) as u32;
                c = x >> 32;
                j += 1;
            }
        }
        Big::mk(self.neg != o.neg, r)
    }
    pub fn bits(&self) -> usize {
        match self.m.last() {
            None => 0,
            Some(t) => self.m.len() * 32 - t.leading_zeros() as usize,
        }
    }
    pub fn bit(&self, i: usize) -> bool {
        self.m.get(i / 32).map_or(false, |w| w >> (i % 32) & 1 == 1)
    }
    /// quotient and remainder with 0 <= remainder < |d|
    pub fn divmod(&self, d: &Big) -> Option<(Big, Big)> {
        if d.is_zero() {
            return None;
        }
        let (q, r) = divm(&self.m, &d.m);
        let (mut q, mut r) = (Big::mk(false, q), Big::mk(false, r));
        if self.neg {
            q = q.neg();
            if !r.is_zero() {
                q = q.sub(&Big::from(1));
                r = Big::mk(false, d.m.clone()).sub(&r);
            }
        }
        Some((if d.neg { q.neg() } else { q }, r))
    }
    pub fn from128(n: i128) -> Big {
        let a = n.unsigned_abs();
        Big::mk(n < 0, (0..4).map(|i| (a >> (32 * i)) as u32).collect())
    }
    pub fn i128(&self) -> Option<i128> {
        if self.bits() > 127 {
            return None;
        }
        let v = self.m.iter().rev().fold(0i128, |a, x| a << 32 | *x as i128);
        Some(if self.neg { -v } else { v })
    }
    pub fn small(&self) -> Option<i64> {
        if self.m.len() > 1 {
            return None;
        }
        let v = *self.m.first().unwrap_or(&0) as i64;
        Some(if self.neg { -v } else { v })
    }
    pub fn text(&self) -> String {
        if self.m.is_empty() {
            return "0".into();
        }
        let mut m = self.m.clone();
        let mut o = vec![];
        while !m.is_empty() {
            let mut c = 0u64;
            for d in m.iter_mut().rev() {
                let x = (c << 32) | *d as u64;
                *d = (x / 10) as u32;
                c = x % 10;
            }
            o.push(b'0' + c as u8);
            m = trim(m);
        }
        if self.neg {
            o.push(b'-');
        }
        o.reverse();
        o.into_iter().map(|c| c as char).collect()
    }
}
impl PartialOrd for Big {
    fn partial_cmp(&self, o: &Big) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Big {
    fn cmp(&self, o: &Big) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmpm(&self.m, &o.m),
            _ => cmpm(&o.m, &self.m),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Big;
    use crate::base::rng::Rng;

    fn part(rng: &mut Rng) -> i128 {
        let any = ((rng.next() as u128) << 64 | rng.next() as u128) as i128;
        any >> (1 + rng.to(127))
    }

    /// Against the numbers of the machine where they fit, and against the law of the quotient where they do not.
    #[test]
    fn numbers() {
        let mut rng = Rng(7);
        for _ in 0..200_000 {
            let (x, y) = (part(&mut rng), part(&mut rng));
            let (a, b) = (Big::from128(x), Big::from128(y));
            assert_eq!(a.add(&b).i128(), x.checked_add(y));
            assert_eq!(a.sub(&b).i128(), x.checked_sub(y));
            assert_eq!(a < b, x < y);
            assert_eq!(a.text(), x.to_string());
            assert_eq!(a.bits() as u32, 128 - x.unsigned_abs().leading_zeros());
            if let Some(p) = x.checked_mul(y) {
                assert_eq!(a.mul(&b).i128(), Some(p));
            }
            if let (Some(q), Some((s, r))) = (x.checked_div_euclid(y), a.divmod(&b)) {
                assert_eq!((s.i128(), r.i128()), (Some(q), Some(x.rem_euclid(y))));
            }
            let (long, by) = (a.mul(&b).mul(&a).add(&b), b.mul(&b).add(&a));
            let Some((q, r)) = long.divmod(&by) else { continue };
            assert!(!r.is_neg() && q.mul(&by).add(&r) == long);
            assert!(r < if by.is_neg() { by.neg() } else { by });
        }
    }
}
