//! Float table test: run corner bit patterns through every float operation
//! of the language and compare the result bits against an independent oracle
//! written from SYNTAX section 6.3 (NaN takes the other operand in min/max,
//! -0.0 below 0.0, directed rounding modes, saturate truncates toward zero
//! with zero for a NaN). Exit status 0 iff every result matches.
//! Usage: gab float-table [GAB] [FORMAT] [--release] [--check]
//! GAB defaults to this binary; FORMAT one of f16 bf16 f32 f64.
use std::cmp::Ordering;
use std::process::Command;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Nearest,
    Up,
    Down,
    TowardZero,
}
use Mode::*;

fn mode_of(s: &str) -> Mode {
    match s {
        "up" => Up,
        "down" => Down,
        "toward_zero" => TowardZero,
        _ => Nearest,
    }
}
const MODES: [&str; 4] = ["nearest", "up", "down", "toward_zero"];

// ---------- big unsigned integers (little-endian u32 limbs, trimmed) ----------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Big {
    v: Vec<u32>,
}

impl Big {
    fn zero() -> Big {
        Big { v: vec![] }
    }
    fn one() -> Big {
        Big { v: vec![1] }
    }
    fn from_u64(x: u64) -> Big {
        let mut b = Big { v: vec![x as u32, (x >> 32) as u32] };
        b.trim();
        b
    }
    fn from_u128(x: u128) -> Big {
        let mut b = Big { v: vec![x as u32, (x >> 32) as u32, (x >> 64) as u32, (x >> 96) as u32] };
        b.trim();
        b
    }
    fn trim(&mut self) {
        while self.v.last() == Some(&0) {
            self.v.pop();
        }
    }
    fn is_zero(&self) -> bool {
        self.v.is_empty()
    }
    fn bit_len(&self) -> i64 {
        match self.v.last() {
            None => 0,
            Some(&top) => (self.v.len() as i64 - 1) * 32 + (32 - top.leading_zeros() as i64),
        }
    }
    fn get_bit(&self, i: i64) -> bool {
        let limb = (i / 32) as usize;
        limb < self.v.len() && (self.v[limb] >> (i % 32)) & 1 == 1
    }
    fn set_bit(&mut self, i: i64) {
        let limb = (i / 32) as usize;
        if limb >= self.v.len() {
            self.v.resize(limb + 1, 0);
        }
        self.v[limb] |= 1u32 << (i % 32);
    }
    fn cmp_big(&self, o: &Big) -> Ordering {
        if self.v.len() != o.v.len() {
            return self.v.len().cmp(&o.v.len());
        }
        for i in (0..self.v.len()).rev() {
            if self.v[i] != o.v[i] {
                return self.v[i].cmp(&o.v[i]);
            }
        }
        Ordering::Equal
    }
    fn add(&self, o: &Big) -> Big {
        let n = self.v.len().max(o.v.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.v.get(i).unwrap_or(&0) as u64;
            let b = *o.v.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut r = Big { v: out };
        r.trim();
        r
    }
    /// self - o, requires self >= o.
    fn sub(&self, o: &Big) -> Big {
        let mut out = Vec::with_capacity(self.v.len());
        let mut borrow: i64 = 0;
        for i in 0..self.v.len() {
            let a = self.v[i] as i64;
            let b = *o.v.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += 1 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        let mut r = Big { v: out };
        r.trim();
        r
    }
    fn mul(&self, o: &Big) -> Big {
        if self.is_zero() || o.is_zero() {
            return Big::zero();
        }
        let mut out = vec![0u32; self.v.len() + o.v.len()];
        for (i, &a) in self.v.iter().enumerate() {
            if a == 0 {
                continue;
            }
            let mut carry: u64 = 0;
            for (j, &b) in o.v.iter().enumerate() {
                let cur = out[i + j] as u64 + a as u64 * b as u64 + carry;
                out[i + j] = cur as u32;
                carry = cur >> 32;
            }
            let mut k = i + o.v.len();
            while carry > 0 {
                let cur = out[k] as u64 + carry;
                out[k] = cur as u32;
                carry = cur >> 32;
                k += 1;
            }
        }
        let mut r = Big { v: out };
        r.trim();
        r
    }
    fn shl(&self, bits: u32) -> Big {
        if self.is_zero() {
            return Big::zero();
        }
        let limbs = (bits / 32) as usize;
        let rem = bits % 32;
        let mut out = vec![0u32; limbs];
        if rem == 0 {
            out.extend_from_slice(&self.v);
        } else {
            let mut carry: u32 = 0;
            for &l in &self.v {
                out.push((l << rem) | carry);
                carry = l >> (32 - rem);
            }
            if carry > 0 {
                out.push(carry);
            }
        }
        let mut r = Big { v: out };
        r.trim();
        r
    }
    fn shr1(&self) -> Big {
        let mut out = Vec::with_capacity(self.v.len());
        let mut carry: u32 = 0;
        for &l in self.v.iter().rev() {
            out.push((l >> 1) | (carry << 31));
            carry = l & 1;
        }
        out.reverse();
        let mut r = Big { v: out };
        r.trim();
        r
    }
    fn divmod(&self, d: &Big) -> (Big, Big) {
        assert!(!d.is_zero(), "division by zero");
        if self.cmp_big(d) == Ordering::Less {
            return (Big::zero(), self.clone());
        }
        let k = self.bit_len() - d.bit_len();
        let mut ds = d.shl(k as u32);
        let mut q = Big::zero();
        let mut r = self.clone();
        for i in (0..=k).rev() {
            if r.cmp_big(&ds) != Ordering::Less {
                r = r.sub(&ds);
                q.set_bit(i);
            }
            ds = ds.shr1();
        }
        (q, r)
    }
    fn to_u64(&self) -> u64 {
        let lo = *self.v.get(0).unwrap_or(&0) as u64;
        let hi = *self.v.get(1).unwrap_or(&0) as u64;
        lo | (hi << 32)
    }
    fn to_u128(&self) -> u128 {
        let mut out: u128 = 0;
        for i in (0..self.v.len().min(4)).rev() {
            out = (out << 32) | self.v[i] as u128;
        }
        out
    }
    fn is_even(&self) -> bool {
        !self.get_bit(0)
    }
}

// ---------- exact rationals: (-1)^neg * num/den * 2^exp, den > 0 ----------

#[derive(Clone, Debug)]
struct Rat {
    neg: bool,
    num: Big,
    den: Big,
    exp: i32,
}

impl Rat {
    fn zero() -> Rat {
        Rat { neg: false, num: Big::zero(), den: Big::one(), exp: 0 }
    }
    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
    fn negated(&self) -> Rat {
        Rat { neg: !self.neg, num: self.num.clone(), den: self.den.clone(), exp: self.exp }
    }
}

fn cmp_abs_rat(a: &Rat, b: &Rat) -> Ordering {
    let mut lhs = a.num.mul(&b.den);
    let mut rhs = b.num.mul(&a.den);
    let e = a.exp - b.exp;
    if e >= 0 {
        lhs = lhs.shl(e as u32);
    } else {
        rhs = rhs.shl((-e) as u32);
    }
    lhs.cmp_big(&rhs)
}

fn cmp_rat_signed(a: &Rat, b: &Rat) -> Ordering {
    if a.is_zero() && b.is_zero() {
        return Ordering::Equal;
    }
    if a.is_zero() {
        return if b.neg { Ordering::Greater } else { Ordering::Less };
    }
    if b.is_zero() {
        return if a.neg { Ordering::Less } else { Ordering::Greater };
    }
    if a.neg != b.neg {
        return if a.neg { Ordering::Less } else { Ordering::Greater };
    }
    let m = cmp_abs_rat(a, b);
    if a.neg { m.reverse() } else { m }
}

fn add_rat(a: &Rat, b: &Rat) -> Rat {
    if a.is_zero() {
        return b.clone();
    }
    if b.is_zero() {
        return a.clone();
    }
    let emin = a.exp.min(b.exp);
    let t1 = a.num.mul(&b.den).shl((a.exp - emin) as u32);
    let t2 = b.num.mul(&a.den).shl((b.exp - emin) as u32);
    let den = a.den.mul(&b.den);
    if a.neg == b.neg {
        Rat { neg: a.neg, num: t1.add(&t2), den, exp: emin }
    } else {
        match t1.cmp_big(&t2) {
            Ordering::Equal => Rat { neg: false, num: Big::zero(), den, exp: emin },
            Ordering::Greater => Rat { neg: a.neg, num: t1.sub(&t2), den, exp: emin },
            Ordering::Less => Rat { neg: b.neg, num: t2.sub(&t1), den, exp: emin },
        }
    }
}

fn mul_rat(a: &Rat, b: &Rat) -> Rat {
    Rat {
        neg: a.neg ^ b.neg,
        num: a.num.mul(&b.num),
        den: a.den.mul(&b.den),
        exp: a.exp + b.exp,
    }
}

fn div_rat(a: &Rat, b: &Rat) -> Rat {
    assert!(!b.is_zero());
    Rat {
        neg: a.neg ^ b.neg,
        num: a.num.mul(&b.den),
        den: a.den.mul(&b.num),
        exp: a.exp - b.exp,
    }
}

/// Compare |a| against x * 2^t.
fn cmp_rat_pow2(a: &Rat, x: &Big, t: i32) -> Ordering {
    let e = a.exp - t;
    let rhs0 = x.mul(&a.den);
    if e >= 0 {
        a.num.shl(e as u32).cmp_big(&rhs0)
    } else {
        a.num.cmp_big(&rhs0.shl((-e) as u32))
    }
}

/// floor(log2(|a|)) for a != 0.
fn floor_log2abs(a: &Rat) -> i32 {
    let mut e = (a.num.bit_len() - a.den.bit_len()) as i32 + a.exp;
    if cmp_rat_pow2(a, &Big::one(), e) == Ordering::Less {
        e -= 1;
    }
    e
}

/// Round a / 2^shift to an integer under mode; returns (negative, magnitude).
fn round_scaled(a: &Rat, shift: i32, mode: Mode) -> (bool, Big) {
    let s = a.exp - shift;
    let (n, d) = if s >= 0 {
        (a.num.shl(s as u32), a.den.clone())
    } else {
        (a.num.clone(), a.den.shl((-s) as u32))
    };
    let (quo, rem) = n.divmod(&d);
    if rem.is_zero() {
        return (a.neg, quo);
    }
    let mag = match mode {
        Down => {
            if a.neg { quo.add(&Big::one()) } else { quo }
        }
        Up => {
            if a.neg { quo } else { quo.add(&Big::one()) }
        }
        TowardZero => quo,
        Nearest => {
            let twice = rem.add(&rem);
            match twice.cmp_big(&d) {
                Ordering::Less => quo,
                Ordering::Greater => quo.add(&Big::one()),
                Ordering::Equal => {
                    if quo.is_even() { quo } else { quo.add(&Big::one()) }
                }
            }
        }
    };
    (a.neg, mag)
}

/// floor(|a|) as a big unsigned integer (truncation magnitude).
fn floor_int_mag(a: &Rat) -> Big {
    if a.exp >= 0 {
        a.num.shl(a.exp as u32).divmod(&a.den).0
    } else {
        a.num.divmod(&a.den.shl((-a.exp) as u32)).0
    }
}

// ---------- float formats ----------

#[derive(Clone, Debug)]
struct Fmt {
    name: &'static str,
    m: u32,
    e: u32,
    bias: i32,
    sign_bit: u64,
    exp_mask: u64,
    frac_mask: u64,
    quiet_bit: u64,
    emin: i32,
}

#[derive(Clone, Debug)]
enum Unp {
    Nan(u32, u64),
    Inf(u32),
    Zero(u32),
    Num(Rat),
}

fn sign_of(u: &Unp) -> u32 {
    match u {
        Unp::Nan(s, _) | Unp::Inf(s) | Unp::Zero(s) => *s,
        Unp::Num(r) => u32::from(r.neg),
    }
}

impl Fmt {
    fn new(name: &'static str, m: u32, e: u32) -> Fmt {
        let bias = (1i32 << (e - 1)) - 1;
        Fmt {
            name,
            m,
            e,
            bias,
            sign_bit: 1u64 << (m + e),
            exp_mask: (1u64 << e) - 1,
            frac_mask: (1u64 << m) - 1,
            quiet_bit: 1u64 << (m - 1),
            emin: 1 - bias,
        }
    }
    fn unpack(&self, bits: u64) -> Unp {
        let s = u32::from(bits & self.sign_bit != 0);
        let ex = (bits >> self.m) & self.exp_mask;
        let fr = bits & self.frac_mask;
        if ex == self.exp_mask {
            return if fr != 0 { Unp::Nan(s, fr) } else { Unp::Inf(s) };
        }
        if ex == 0 && fr == 0 {
            return Unp::Zero(s);
        }
        let (mant, exp) = if ex == 0 {
            (fr, self.emin - self.m as i32)
        } else {
            ((1u64 << self.m) | fr, ex as i32 - self.bias - self.m as i32)
        };
        Unp::Num(Rat { neg: s == 1, num: Big::from_u64(mant), den: Big::one(), exp })
    }
    fn pack(&self, sign: u32, ex: u64, fr: u64) -> u64 {
        (sign as u64 * self.sign_bit) | (ex << self.m) | fr
    }
    fn max_finite_bits(&self, sign: u32) -> u64 {
        self.pack(sign, self.exp_mask - 1, self.frac_mask)
    }
    fn inf_bits(&self, sign: u32) -> u64 {
        self.pack(sign, self.exp_mask, 0)
    }
    fn quiet(&self, bits: u64) -> u64 {
        bits | self.quiet_bit
    }
    fn round_int(&self, v: &Rat, mode: Mode) -> (bool, Big) {
        round_scaled(v, 0, mode)
    }
    fn overflow(&self, sign: u32, mode: Mode) -> u64 {
        let to_inf = mode == Nearest || (mode == Up && sign == 0) || (mode == Down && sign == 1);
        if to_inf {
            self.inf_bits(sign)
        } else {
            self.max_finite_bits(sign)
        }
    }
    /// Round exact rational v to this format under mode; return bits.
    /// Caller handles NaN/inf inputs; v finite (may overflow).
    fn encode(&self, v: &Rat, mode: Mode, zero_sign: u32) -> u64 {
        if v.is_zero() {
            return self.pack(zero_sign, 0, 0);
        }
        let sign = u32::from(v.neg);
        let e = floor_log2abs(v);
        let mut q = (e - self.m as i32).max(self.emin - self.m as i32);
        let (_neg, mag_big) = round_scaled(v, q, mode);
        if mag_big.is_zero() {
            // Rounded to zero: the sign of the exact value stands.
            return self.pack(sign, 0, 0);
        }
        let mut mag = mag_big.to_u64();
        if mag >= (1u64 << (self.m + 1)) {
            mag /= 2;
            q += 1;
        }
        if mag >= (1u64 << self.m) {
            let ex = q + self.m as i32 + self.bias;
            if ex > self.exp_mask as i32 - 1 {
                return self.overflow(sign, mode);
            }
            self.pack(sign, ex as u64, mag - (1u64 << self.m))
        } else {
            self.pack(sign, 0, mag)
        }
    }
    fn encode_sqrt(&self, a: &Rat, mode: Mode, zero_sign: u32) -> u64 {
        if a.is_zero() {
            return self.pack(zero_sign, 0, 0);
        }
        let e = floor_log2abs(a);
        let mut es = e.div_euclid(2);
        if cmp_rat_pow2(a, &Big::one(), 2 * es + 2) != Ordering::Less {
            es += 1;
        }
        let mut q = (es - self.m as i32).max(self.emin - self.m as i32);
        let scaled = Rat { neg: false, num: a.num.clone(), den: a.den.clone(), exp: a.exp - 2 * q };
        let n = isqrt_u128(floor_int_mag(&scaled).to_u128()) as u64;
        let unit_sq_cmp = |k: u128| cmp_rat_pow2(a, &Big::from_u128(k), 2 * q);
        let cand: u64 = if unit_sq_cmp((n as u128) * (n as u128)) == Ordering::Equal {
            n
        } else {
            match mode {
                TowardZero | Down => n,
                Up => n + 1,
                Nearest => {
                    let mid = (2u128 * n as u128 + 1) * (2u128 * n as u128 + 1);
                    match cmp_rat_pow2(a, &Big::from_u128(mid), 2 * q - 2) {
                        Ordering::Greater => n + 1,
                        Ordering::Less => n,
                        Ordering::Equal => {
                            if n % 2 == 0 { n } else { n + 1 }
                        }
                    }
                }
            }
        };
        if cand >= (1u64 << (self.m + 1)) {
            // cand after the /= 2 below fits the u64 shift guard above
            let c = cand / 2;
            q += 1;
            if c >= (1u64 << self.m) {
                let ex = q + self.m as i32 + self.bias;
                if ex > self.exp_mask as i32 - 1 {
                    return self.overflow(0, if mode == Nearest { Up } else { mode });
                }
                return self.pack(0, ex as u64, c - (1u64 << self.m));
            }
            return self.pack(0, 0, c);
        }
        if cand >= (1u64 << self.m) {
            let ex = q + self.m as i32 + self.bias;
            if ex > self.exp_mask as i32 - 1 {
                return self.overflow(0, if mode == Nearest { Up } else { mode });
            }
            self.pack(0, ex as u64, cand - (1u64 << self.m))
        } else {
            self.pack(0, 0, cand)
        }
    }
}

fn isqrt_u128(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    let mut g: u128 = 1u128 << ((128 - x.leading_zeros()) / 2 + 1);
    loop {
        let y = (g + x / g) / 2;
        if y >= g {
            return g;
        }
        g = y;
    }
}

fn int_bits(name: &str) -> &'static str {
    match name {
        "f16" | "bf16" => "u16",
        "f32" => "u32",
        _ => "u64",
    }
}

fn is_nan(f: &Fmt, bits: u64) -> bool {
    (bits >> f.m) & f.exp_mask == f.exp_mask && bits & f.frac_mask != 0
}

// ---------- oracle ----------

#[derive(Clone, Copy, Debug)]
enum Tok {
    Bits(u64),
    BitsOrUnquiet(u64),
    NanAny,
    NanProp(u64),
    Int(i128),
}

fn val_rat(u: &Unp) -> Rat {
    match u {
        Unp::Zero(_) => Rat::zero(),
        Unp::Num(r) => r.clone(),
        _ => panic!("val of non-finite"),
    }
}

fn arith(f: &Fmt, op: char, xb: u64, yb: u64, mode: Mode) -> Tok {
    let x = f.unpack(xb);
    let y = f.unpack(yb);
    let xnan = matches!(x, Unp::Nan(_, _));
    let ynan = matches!(y, Unp::Nan(_, _));
    if xnan && ynan {
        return Tok::NanAny;
    }
    if xnan || ynan {
        let src = if xnan { xb } else { yb };
        return Tok::NanProp(f.quiet(src));
    }
    let xs = sign_of(&x);
    let ys = sign_of(&y);
    let xinf = matches!(x, Unp::Inf(_));
    let yinf = matches!(y, Unp::Inf(_));
    if xinf || yinf {
        match op {
            '+' | '-' => {
                if xinf && yinf {
                    let same = if op == '+' { xs == ys } else { xs != ys };
                    if same {
                        return Tok::Bits(f.inf_bits(xs));
                    }
                    return Tok::NanAny;
                }
                if xinf {
                    return Tok::Bits(f.inf_bits(xs));
                }
                return Tok::Bits(f.inf_bits(if op == '+' { ys } else { 1 - ys }));
            }
            '*' => {
                if matches!(x, Unp::Zero(_)) || matches!(y, Unp::Zero(_)) {
                    return Tok::NanAny;
                }
                return Tok::Bits(f.inf_bits(xs ^ ys));
            }
            '/' => {
                if yinf {
                    if xinf {
                        return Tok::NanAny;
                    }
                    return Tok::Bits(f.pack(xs ^ ys, 0, 0));
                }
                return Tok::Bits(f.inf_bits(xs ^ ys));
            }
            _ => unreachable!(),
        }
    }
    if matches!(y, Unp::Zero(_)) && op == '/' {
        if matches!(x, Unp::Zero(_)) {
            return Tok::NanAny;
        }
        return Tok::Bits(f.inf_bits(xs ^ ys));
    }
    let xv = val_rat(&x);
    let yv = val_rat(&y);
    let r = match op {
        '+' => add_rat(&xv, &yv),
        '-' => add_rat(&xv, &yv.negated()),
        '*' => mul_rat(&xv, &yv),
        _ => div_rat(&xv, &yv),
    };
    if r.is_zero() {
        if op == '*' || op == '/' {
            return Tok::Bits(f.pack(xs ^ ys, 0, 0));
        }
        if op == '+' {
            let zs = if xs == 1 && ys == 1 {
                1
            } else if xs == 0 && ys == 0 {
                0
            } else if mode == Down {
                1
            } else {
                0
            };
            return Tok::Bits(f.pack(zs, 0, 0));
        }
        let zs = if xs == 0 && ys == 1 {
            0
        } else if xs == 1 && ys == 0 {
            1
        } else if mode == Down {
            1
        } else {
            0
        };
        return Tok::Bits(f.pack(zs, 0, 0));
    }
    Tok::Bits(f.encode(&r, mode, 0))
}

fn fma_oracle(f: &Fmt, xb: u64, yb: u64, zb: u64, mode: Mode) -> Tok {
    let x = f.unpack(xb);
    let y = f.unpack(yb);
    let z = f.unpack(zb);
    let nans = [matches!(x, Unp::Nan(_, _)), matches!(y, Unp::Nan(_, _)), matches!(z, Unp::Nan(_, _))];
    if nans.iter().filter(|b| **b).count() > 1 {
        return Tok::NanAny;
    }
    for (u, b) in [(&x, xb), (&y, yb), (&z, zb)] {
        if matches!(u, Unp::Nan(_, _)) {
            return Tok::NanProp(f.quiet(b));
        }
    }
    let xs = sign_of(&x);
    let ys = sign_of(&y);
    let zs = sign_of(&z);
    if matches!(x, Unp::Inf(_)) || matches!(y, Unp::Inf(_)) {
        if matches!(x, Unp::Zero(_)) || matches!(y, Unp::Zero(_)) {
            return Tok::NanAny;
        }
        let ps = xs ^ ys;
        if matches!(z, Unp::Inf(_)) && zs != ps {
            return Tok::NanAny;
        }
        return Tok::Bits(f.inf_bits(ps));
    }
    if matches!(z, Unp::Inf(_)) {
        return Tok::Bits(f.inf_bits(zs));
    }
    let xv = val_rat(&x);
    let yv = val_rat(&y);
    let zv = val_rat(&z);
    let prod = mul_rat(&xv, &yv);
    let r = add_rat(&prod, &zv);
    if r.is_zero() {
        let zsign = if prod.is_zero() && zv.is_zero() {
            let ps = xs ^ ys;
            if ps == zs { ps } else if mode == Down { 1 } else { 0 }
        } else if zv.is_zero() {
            xs ^ ys
        } else {
            zs
        };
        return Tok::Bits(f.pack(zsign, 0, 0));
    }
    Tok::Bits(f.encode(&r, mode, 0))
}

fn sqrt_oracle(f: &Fmt, xb: u64, mode: Mode) -> Tok {
    let x = f.unpack(xb);
    match x {
        Unp::Nan(_, _) => Tok::NanProp(f.quiet(xb)),
        Unp::Inf(s) => {
            if s == 1 {
                Tok::NanAny
            } else {
                Tok::Bits(f.inf_bits(0))
            }
        }
        Unp::Zero(s) => Tok::Bits(f.pack(s, 0, 0)),
        Unp::Num(ref r) => {
            if r.neg {
                Tok::NanAny
            } else {
                Tok::Bits(f.encode_sqrt(r, mode, 0))
            }
        }
    }
}

fn key_rank(u: &Unp) -> i32 {
    match u {
        Unp::Inf(1) => 0,
        Unp::Inf(_) => 2,
        _ => 1,
    }
}

fn key_cmp(a: &Unp, b: &Unp) -> Ordering {
    let (ra, rb) = (key_rank(a), key_rank(b));
    if ra != rb {
        return ra.cmp(&rb);
    }
    if ra != 1 {
        return Ordering::Equal;
    }
    let va = val_rat(a);
    let vb = val_rat(b);
    let c = cmp_rat_signed(&va, &vb);
    if c != Ordering::Equal {
        return c;
    }
    // -0 below +0
    let za = match a {
        Unp::Zero(s) => Some(*s),
        _ => None,
    };
    let zb = match b {
        Unp::Zero(s) => Some(*s),
        _ => None,
    };
    match (za, zb) {
        (Some(sa), Some(sb)) => {
            let ka = if sa == 1 { -1 } else { 1 };
            let kb = if sb == 1 { -1 } else { 1 };
            ka.cmp(&kb)
        }
        _ => Ordering::Equal,
    }
}

fn minmax_oracle(f: &Fmt, xb: u64, yb: u64, least: bool) -> u64 {
    let x = f.unpack(xb);
    let y = f.unpack(yb);
    if matches!(x, Unp::Nan(_, _)) {
        return yb;
    }
    if matches!(y, Unp::Nan(_, _)) {
        return xb;
    }
    let c = key_cmp(&x, &y);
    if c == Ordering::Equal {
        return xb;
    }
    let (smaller, larger) = if c == Ordering::Less { (xb, yb) } else { (yb, xb) };
    if least { smaller } else { larger }
}

fn cmp_oracle(f: &Fmt, xb: u64, yb: u64, op: &str) -> i128 {
    let x = f.unpack(xb);
    let y = f.unpack(yb);
    if matches!(x, Unp::Nan(_, _)) || matches!(y, Unp::Nan(_, _)) {
        return i128::from(op == "!=");
    }
    let c = key_cmp(&x, &y);
    // key_cmp ranks -0 below +0, but == compares equal there; the rank-1
    // values with equal rational value are cmp-equal except the zero pair,
    // and for the zero pair key_cmp's tiebreak is not a value order.
    let both_zero = matches!(x, Unp::Zero(_)) && matches!(y, Unp::Zero(_));
    let ord = if both_zero { Ordering::Equal } else { c };
    let r = match op {
        "==" => ord == Ordering::Equal,
        "!=" => ord != Ordering::Equal,
        "<" => ord == Ordering::Less,
        "<=" => ord != Ordering::Greater,
        ">" => ord == Ordering::Greater,
        _ => ord != Ordering::Less,
    };
    i128::from(r)
}

fn saturate_oracle(f: &Fmt, xb: u64, w: u32, signed: bool) -> i128 {
    let x = f.unpack(xb);
    let (lo, hi): (i128, i128) = if signed {
        (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
    } else {
        (0, (1i128 << w) - 1)
    };
    match x {
        Unp::Nan(_, _) => 0,
        Unp::Inf(s) => {
            if s == 1 { lo } else { hi }
        }
        Unp::Zero(_) => 0,
        Unp::Num(ref r) => {
            let mag = floor_int_mag(r);
            if mag.bit_len() > 70 {
                return if r.neg { lo } else { hi };
            }
            let t = mag.to_u128() as i128;
            let t = if r.neg { -t } else { t };
            t.clamp(lo, hi)
        }
    }
}

fn to_integer_oracle(f: &Fmt, xb: u64, w: u32, signed: bool, mode: Mode) -> Option<i128> {
    let x = f.unpack(xb);
    let v = match x {
        Unp::Nan(_, _) | Unp::Inf(_) => return None,
        Unp::Zero(_) => Rat::zero(),
        Unp::Num(r) => r,
    };
    let (neg, mag) = f.round_int(&v, mode);
    if mag.is_zero() {
        return Some(0);
    }
    if signed {
        let lim = Big::one().shl(w - 1);
        if neg {
            if mag.cmp_big(&lim) == Ordering::Greater {
                return None;
            }
            Some(-(mag.to_u128() as i128))
        } else {
            let hi = Big::one().shl(w - 1).sub(&Big::one());
            if mag.cmp_big(&hi) == Ordering::Greater {
                return None;
            }
            Some(mag.to_u128() as i128)
        }
    } else {
        if neg {
            return None;
        }
        let hi = Big::one().shl(w).sub(&Big::one());
        if mag.cmp_big(&hi) == Ordering::Greater {
            return None;
        }
        Some(mag.to_u128() as i128)
    }
}

fn round_to_int_oracle(f: &Fmt, xb: u64, mode: Mode) -> Tok {
    let x = f.unpack(xb);
    match x {
        Unp::Nan(_, _) => Tok::NanProp(f.quiet(xb)),
        Unp::Inf(s) => Tok::Bits(f.inf_bits(s)),
        Unp::Zero(s) => Tok::Bits(f.pack(s, 0, 0)),
        Unp::Num(r) => {
            let (neg, mag) = f.round_int(&r, mode);
            if mag.is_zero() {
                return Tok::Bits(f.pack(sign_of(&Unp::Num(r)), 0, 0));
            }
            let n = Rat { neg, num: mag, den: Big::one(), exp: 0 };
            Tok::Bits(f.encode(&n, Nearest, 0))
        }
    }
}

fn cast_oracle(src: &Fmt, dst: &Fmt, xb: u64, mode: Mode) -> Tok {
    let x = src.unpack(xb);
    match x {
        Unp::Nan(s, fr) => {
            let mut f2: u64 = if dst.m >= src.m {
                fr << (dst.m - src.m)
            } else {
                fr >> (src.m - dst.m)
            };
            if f2 == 0 {
                f2 = dst.quiet_bit;
            }
            if src.name == "bf16" && dst.name == "f32" {
                return Tok::BitsOrUnquiet(dst.pack(s, dst.exp_mask, f2 | dst.quiet_bit));
            }
            f2 |= dst.quiet_bit;
            Tok::Bits(dst.pack(s, dst.exp_mask, f2))
        }
        Unp::Inf(s) => Tok::Bits(dst.inf_bits(s)),
        Unp::Zero(s) => Tok::Bits(dst.pack(s, 0, 0)),
        Unp::Num(r) => Tok::Bits(dst.encode(&r, mode, 0)),
    }
}

fn corner_patterns(f: &Fmt) -> Vec<u64> {
    let m = f.m;
    let b = f.bias as u64;
    vec![
        f.pack(0, 0, 0),
        f.pack(1, 0, 0),
        f.pack(0, b, 1 << (m - 1)),
        f.pack(1, b, 1 << (m - 1)),
        f.pack(0, b + 1, 0),
        f.pack(0, f.exp_mask - 1, f.frac_mask),
        f.pack(1, f.exp_mask - 1, f.frac_mask),
        f.pack(0, 1, 0),
        f.pack(0, 0, f.frac_mask),
        f.pack(0, 0, 1),
        f.pack(1, 0, 1),
        f.inf_bits(0),
        f.inf_bits(1),
        f.pack(0, f.exp_mask, f.quiet_bit | 1),
        f.pack(1, f.exp_mask, f.quiet_bit | (0x123 & f.frac_mask)),
        f.pack(0, f.exp_mask, 1),
        f.pack(0, b - 1, 0),
    ]
}

fn fmts() -> Vec<Fmt> {
    vec![
        Fmt::new("f16", 10, 5),
        Fmt::new("bf16", 7, 8),
        Fmt::new("f32", 23, 8),
        Fmt::new("f64", 52, 11),
    ]
}

// ---------- program generation ----------

fn pr_line(indent: &str, expr: &str) -> String {
    format!("{indent}files.print(\"{{{expr}}}\\n\") else {{ return; }}")
}

fn label_line(indent: &str, s: &str) -> String {
    format!("{indent}files.print(\"{s}\\n\") else {{ return; }}")
}

fn gen_program(f: &Fmt, all: &[Fmt]) -> String {
    let t = f.name;
    let ib = int_bits(t);
    let pats = corner_patterns(f);
    let n = pats.len();
    let mut lines: Vec<String> = vec![];
    lines.push("use std.files;".into());
    lines.push("declare app: domain(memory: 8 * MiB);".into());
    for mode in MODES {
        lines.push(format!("fn ti64_{mode}(x: {t}) -> i64 {{"));
        lines.push(format!("    return float.to_integer::[i64](x, .{mode}) else {{ return -987654321; }}"));
        lines.push("}".into());
        lines.push(format!("fn tu64_{mode}(x: {t}) -> u64 {{"));
        lines.push(format!("    return float.to_integer::[u64](x, .{mode}) else {{ return 987654321111111111; }}"));
        lines.push("}".into());
    }
    lines.push("fn main() on start {".into());
    lines.push(format!("    let mut xs: [{n}]{t} = [0.0; {n}];"));
    for (i, p) in pats.iter().enumerate() {
        lines.push(format!("    let p{i}: {ib} = {p};"));
        lines.push(format!("    xs[{i}] = bits_as::[{t}](p{i});"));
    }
    let bits_of = |tyname: &str, expr: &str| format!("bits_as::[{}]({expr})", int_bits(tyname));
    let binops: [(&str, &str); 13] = [
        ("add", "a + b"),
        ("sub", "a - b"),
        ("mul", "a * b"),
        ("div", "a / b"),
        ("min", "a.min(b)"),
        ("max", "a.max(b)"),
        ("copysign", "math.copy_sign(a, b)"),
        ("fma", "float.fma(a, b, a, .nearest)"),
        ("add_up", "float.add(a, b, .up)"),
        ("add_down", "float.add(a, b, .down)"),
        ("add_tz", "float.add(a, b, .toward_zero)"),
        ("mul_up", "float.mul(a, b, .up)"),
        ("div_down", "float.div(a, b, .down)"),
    ];
    for (lab, expr) in binops {
        lines.push(label_line("        ", &format!("op {lab}")));
        lines.push(format!("        for i in 0 ..< {n} {{"));
        lines.push(format!("            for j in 0 ..< {n} {{"));
        lines.push("                let a = xs[i];".into());
        lines.push("                let b = xs[j];".into());
        lines.push(format!("                let r = {expr};"));
        lines.push(pr_line("                ", &bits_of(t, "r")));
        lines.push("            }".into());
        lines.push("        }".into());
    }
    for (lab, op) in [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")] {
        lines.push(label_line("        ", &format!("cmp {lab}")));
        lines.push(format!("        for i in 0 ..< {n} {{"));
        lines.push(format!("            for j in 0 ..< {n} {{"));
        lines.push("                let a = xs[i];".into());
        lines.push("                let b = xs[j];".into());
        lines.push("                let mut cc: u32 = 0;".into());
        lines.push(format!("                if a {op} b {{ cc = 1; }}"));
        lines.push(pr_line("                ", "cc"));
        lines.push("            }".into());
        lines.push("        }".into());
    }
    let unops: [(&str, &str); 10] = [
        ("abs", "math.abs(a)"),
        ("sqrt", "math.sqrt(a)"),
        ("sqrt_up", "float.sqrt(a, .up)"),
        ("sqrt_down", "float.sqrt(a, .down)"),
        ("sqrt_tz", "float.sqrt(a, .toward_zero)"),
        ("sqrt_nearest", "float.sqrt(a, .nearest)"),
        ("rti_nearest", "float.round_to_int(a, .nearest)"),
        ("rti_up", "float.round_to_int(a, .up)"),
        ("rti_down", "float.round_to_int(a, .down)"),
        ("rti_tz", "float.round_to_int(a, .toward_zero)"),
    ];
    for (lab, expr) in unops {
        lines.push(label_line("        ", &format!("op {lab}")));
        lines.push(format!("        for i in 0 ..< {n} {{"));
        lines.push("            let a = xs[i];".into());
        lines.push(format!("            let r = {expr};"));
        lines.push(pr_line("            ", &bits_of(t, "r")));
        lines.push("        }".into());
    }
    for (lab, ty) in [("sat_i32", "i32"), ("sat_u32", "u32"), ("sat_i64", "i64"), ("sat_u64", "u64")] {
        lines.push(label_line("        ", &format!("op {lab}")));
        lines.push(format!("        for i in 0 ..< {n} {{"));
        lines.push("            let a = xs[i];".into());
        lines.push(format!("            let r = saturate::[{ty}](a);"));
        lines.push(pr_line("            ", "r"));
        lines.push("        }".into());
    }
    for mode in MODES {
        for (lab, fnh) in [(format!("toi64_{mode}"), format!("ti64_{mode}")), (format!("tou64_{mode}"), format!("tu64_{mode}"))] {
            lines.push(label_line("        ", &format!("op {lab}")));
            lines.push(format!("        for i in 0 ..< {n} {{"));
            lines.push("            let a = xs[i];".into());
            lines.push(format!("            let r = {fnh}(a);"));
            lines.push(pr_line("            ", "r"));
            lines.push("        }".into());
        }
    }
    for other in all {
        if other.name == f.name {
            continue;
        }
        lines.push(label_line("        ", &format!("cast {}", other.name)));
        lines.push(format!("        for i in 0 ..< {n} {{"));
        lines.push("            let a = xs[i];".into());
        if other.m >= f.m && other.e >= f.e {
            lines.push(format!("            let r = a as {};", other.name));
        } else {
            lines.push(format!("            let r = float.round_to::[{}](a, .nearest);", other.name));
        }
        lines.push(pr_line("            ", &bits_of(other.name, "r")));
        lines.push("        }".into());
        for mode in MODES {
            lines.push(label_line("        ", &format!("cast {}_{mode}", other.name)));
            lines.push(format!("        for i in 0 ..< {n} {{"));
            lines.push("                let a = xs[i];".into());
            lines.push(format!("                let r = float.round_to::[{}](a, .{mode});", other.name));
            lines.push(pr_line("                ", &bits_of(other.name, "r")));
            lines.push("        }".into());
        }
    }
    lines.push("        files.print(\"sum_nearest\\n\") else { return; }".into());
    lines.push(format!("        let mut s: {t} = 0.0;"));
    lines.push(format!("        for i in 0 ..< {n} {{ s = s + xs[i]; }}"));
    lines.push("        files.print(\"{bits_as::[".to_string() + ib + "](s)}\\n\") else { return; }");
    lines.push("        files.print(\"sum_up\\n\") else { return; }".into());
    lines.push(format!("        let mut s2: {t} = 0.0;"));
    lines.push(format!("        for i in 0 ..< {n} {{ s2 = float.add(s2, xs[i], .up); }}"));
    lines.push("        files.print(\"{bits_as::[".to_string() + ib + "](s2)}\\n\") else { return; }");
    lines.push("}".into());
    lines.join("\n") + "\n"
}

// ---------- expected sections ----------

fn expected_sections(f: &Fmt, all: &[Fmt]) -> Vec<(String, Vec<Tok>)> {
    let pats = corner_patterns(f);
    let mut seq: Vec<(String, Vec<Tok>)> = vec![];
    for (label, op) in [("add", '+'), ("sub", '-'), ("mul", '*'), ("div", '/')] {
        seq.push((format!("op {label}"), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, op, a, b, Nearest))).collect()));
    }
    seq.push(("op min".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| Tok::Bits(minmax_oracle(f, a, b, true)))).collect()));
    seq.push(("op max".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| Tok::Bits(minmax_oracle(f, a, b, false)))).collect()));
    let cs: Vec<Tok> = pats.iter().flat_map(|&a| pats.iter().map(move |&b| Tok::Bits((a & !f.sign_bit) | (b & f.sign_bit)))).collect();
    seq.push(("op copysign".into(), cs));
    seq.push(("op fma".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| fma_oracle(f, a, b, a, Nearest))).collect()));
    seq.push(("op add_up".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, '+', a, b, Up))).collect()));
    seq.push(("op add_down".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, '+', a, b, Down))).collect()));
    seq.push(("op add_tz".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, '+', a, b, TowardZero))).collect()));
    seq.push(("op mul_up".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, '*', a, b, Up))).collect()));
    seq.push(("op div_down".into(), pats.iter().flat_map(|&a| pats.iter().map(move |&b| arith(f, '/', a, b, Down))).collect()));
    for (label, op) in [("eq", "=="), ("ne", "!="), ("lt", "<"), ("le", "<="), ("gt", ">"), ("ge", ">=")] {
        seq.push((format!("cmp {label}"), pats.iter().flat_map(|&a| pats.iter().map(move |&b| Tok::Int(cmp_oracle(f, a, b, op)))).collect()));
    }
    let half = f.name == "f16" || f.name == "bf16";
    let abssec: Vec<Tok> = pats
        .iter()
        .map(|&a| {
            if half && is_nan(f, a) {
                Tok::BitsOrUnquiet(a & !f.sign_bit)
            } else {
                Tok::Bits(a & !f.sign_bit)
            }
        })
        .collect();
    seq.push(("op abs".into(), abssec));
    seq.push(("op sqrt".into(), pats.iter().map(|&a| sqrt_oracle(f, a, Nearest)).collect()));
    seq.push(("op sqrt_up".into(), pats.iter().map(|&a| sqrt_oracle(f, a, Up)).collect()));
    seq.push(("op sqrt_down".into(), pats.iter().map(|&a| sqrt_oracle(f, a, Down)).collect()));
    seq.push(("op sqrt_tz".into(), pats.iter().map(|&a| sqrt_oracle(f, a, TowardZero)).collect()));
    seq.push(("op sqrt_nearest".into(), pats.iter().map(|&a| sqrt_oracle(f, a, Nearest)).collect()));
    for (label, ms) in [("nearest", "nearest"), ("up", "up"), ("down", "down"), ("tz", "toward_zero")] {
        let mode = mode_of(ms);
        seq.push((format!("op rti_{label}"), pats.iter().map(|&a| round_to_int_oracle(f, a, mode)).collect()));
    }
    for (label, w, signed) in [("sat_i32", 32, true), ("sat_u32", 32, false), ("sat_i64", 64, true), ("sat_u64", 64, false)] {
        seq.push((format!("op {label}"), pats.iter().map(|&a| Tok::Int(saturate_oracle(f, a, w, signed))).collect()));
    }
    for ms in MODES {
        let mode = mode_of(ms);
        seq.push((
            format!("op toi64_{ms}"),
            pats
                .iter()
                .map(|&a| Tok::Int(to_integer_oracle(f, a, 64, true, mode).unwrap_or(-987654321)))
                .collect(),
        ));
        seq.push((
            format!("op tou64_{ms}"),
            pats
                .iter()
                .map(|&a| Tok::Int(to_integer_oracle(f, a, 64, false, mode).unwrap_or(987654321111111111)))
                .collect(),
        ));
    }
    for other in all {
        if other.name == f.name {
            continue;
        }
        seq.push((format!("cast {}", other.name), pats.iter().map(|&a| cast_oracle(f, other, a, Nearest)).collect()));
        for ms in MODES {
            let mode = mode_of(ms);
            seq.push((format!("cast {}_{ms}", other.name), pats.iter().map(|&a| cast_oracle(f, other, a, mode)).collect()));
        }
    }
    let fold = |mode: Mode| -> Tok {
        let mut bits = f.pack(0, 0, 0);
        for &a in &pats {
            match arith(f, '+', bits, a, mode) {
                Tok::Bits(b) => bits = b,
                other => return other,
            }
        }
        Tok::Bits(bits)
    };
    seq.push(("sum_nearest".into(), vec![fold(Nearest)]));
    seq.push(("sum_up".into(), vec![fold(Up)]));
    seq
}

fn token_ok(f: &Fmt, exp: Tok, got: i128) -> bool {
    match exp {
        Tok::Int(v) => v == got,
        Tok::Bits(b) => b as i128 == got,
        Tok::BitsOrUnquiet(b) => {
            got == b as i128 || got == (b | f.quiet_bit) as i128 || got == (b & !f.quiet_bit) as i128
        }
        Tok::NanAny => got >= 0 && is_nan(f, got as u64),
        Tok::NanProp(b) => {
            if f.name == "f32" || f.name == "f64" {
                got == b as i128
            } else {
                got >= 0
                    && is_nan(f, got as u64)
                    && ((got as u64 >> (f.m + f.e)) & 1) == ((b >> (f.m + f.e)) & 1)
            }
        }
    }
}

pub fn run(args: &[String]) -> bool {
    let mut gab: Option<String> = None;
    let mut only: Option<String> = None;
    let mut want_release = false;
    let mut want_check = false;
    for a in args {
        match a.as_str() {
            "--release" => want_release = true,
            "--check" => want_check = true,
            _ => {
                if gab.is_none() {
                    gab = Some(a.clone());
                } else if only.is_none() {
                    only = Some(a.clone());
                }
            }
        }
    }
    let gab_path = gab.unwrap_or_else(|| {
        std::env::current_exe()
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_else(|_| "gab".to_string())
    });
    let work = std::env::var("FLOATTABLE_WORK").unwrap_or_else(|_| "prototype/emit-out/floattable".to_string());
    let _ = std::fs::create_dir_all(&work);
    let all = fmts();
    let mut modes_run: Vec<Vec<&str>> = vec![];
    if want_release {
        modes_run.push(vec!["run", "--release"]);
    }
    if want_check {
        modes_run.push(vec!["run", "--check"]);
    }
    if modes_run.is_empty() {
        modes_run = vec![vec!["run"], vec!["run", "--release"]];
    }
    let mut total_fail: i64 = 0;
    for f in &all {
        if let Some(o) = &only {
            if f.name != o {
                continue;
            }
        }
        let src = gen_program(f, &all);
        let path = format!("{work}/tbl_{}.gab", f.name);
        if let Err(e) = std::fs::write(&path, &src) {
            println!("[{}] cannot write {}: {e}", f.name, path);
            total_fail += 1;
            continue;
        }
        let secs = expected_sections(f, &all);
        for margs in &modes_run {
            let label = margs.join(" ");
            let out = Command::new(&gab_path).args(margs.iter()).arg(&path).output();
            let out = match out {
                Ok(o) => o,
                Err(e) => {
                    println!("[{} {label}] RUN FAILED spawn: {e}", f.name);
                    total_fail += 1;
                    continue;
                }
            };
            let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
            let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
            let rc = out.status.code().unwrap_or(-1);
            if rc != 0 || stdout.contains("refused") || stdout.contains("not translated") || stdout.contains("verifier") {
                println!("[{} {label}] RUN FAILED rc={rc}", f.name);
                let joined = format!("{stdout}{stderr}");
                let all_lines: Vec<&str> = joined.lines().collect();
                let start = all_lines.len().saturating_sub(15);
                for ln in &all_lines[start..] {
                    println!("{ln}");
                }
                total_fail += 1;
                continue;
            }
            let mut got_secs: Vec<(String, Vec<i128>)> = vec![];
            let mut cur: Option<usize> = None;
            for raw in stdout.lines() {
                let ln = raw.trim();
                if ln.is_empty() {
                    continue;
                }
                if ln.starts_with("op ") || ln.starts_with("cmp ") || ln.starts_with("cast ") || ln.starts_with("sum_") {
                    got_secs.push((ln.to_string(), vec![]));
                    cur = Some(got_secs.len() - 1);
                } else if let Some(c) = cur {
                    match ln.parse::<i128>() {
                        Ok(v) => got_secs[c].1.push(v),
                        Err(_) => {
                            println!("[{} {label}] unparsable line {ln:?} in {}", f.name, got_secs[c].0);
                            total_fail += 1;
                        }
                    }
                }
            }
            let mut fails: i64 = 0;
            let mut shown = 0;
            for (label2, exps) in &secs {
                let gots = got_secs.iter().find(|(l, _)| l == label2).map(|(_, v)| v);
                let gots = match gots {
                    Some(g) => g,
                    None => {
                        println!("[{} {label}] missing section {label2}", f.name);
                        fails += 1;
                        continue;
                    }
                };
                if gots.len() != exps.len() {
                    println!("[{} {label}] section {label2}: {} lines, expected {}", f.name, gots.len(), exps.len());
                    fails += 1;
                    continue;
                }
                let f2: &Fmt = if let Some(rest) = label2.strip_prefix("cast ") {
                    let tname = rest.split('_').next().unwrap_or("");
                    all.iter().find(|x| x.name == tname).unwrap_or(f)
                } else {
                    f
                };
                for (idx, (e, g)) in exps.iter().zip(gots.iter()).enumerate() {
                    if !token_ok(f2, *e, *g) {
                        fails += 1;
                        if shown < 25 {
                            let mask: i128 = (1i128 << (f2.m + f2.e + 1)) - 1;
                            println!(
                                "[{} {label}] {label2}[{idx}] expected {e:?} got {g} (0x{:x})",
                                f.name,
                                g & mask
                            );
                            shown += 1;
                        }
                    }
                }
            }
            if fails == 0 {
                println!("[{} {label}] OK", f.name);
            } else {
                println!("[{} {label}] {fails} FAILURES", f.name);
            }
            total_fail += fails;
        }
    }
    println!("FAILURES: {total_fail}");
    total_fail == 0
}
