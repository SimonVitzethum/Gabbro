//! Words as numbers: what an operation of a machine word of `w` bits is, written with whole numbers. Every function
//! here is held against the operation itself by `audit::words`, in every width, signed and unsigned.
use super::{big::Big, term::*};

/// The numbers a word can hold, the first and the last.
pub fn limits(w: usize, signed: bool) -> (T, T) {
    if signed {
        return (num(Big::pow2(w - 1).neg()), sub(pow2(w - 1), int(1)));
    }
    (int(0), sub(pow2(w), int(1)))
}

/// `+%` and its like: the number that has the same last `w` bits and fits.
pub fn wrap(x: T, w: usize, signed: bool) -> T {
    if !signed {
        return rem(x, pow2(w));
    }
    let half = pow2(w - 1);
    sub(rem(add(x, half), pow2(w)), half)
}

/// `+|` and its like: the nearest number that fits.
pub fn clamp(x: T, w: usize, signed: bool) -> T {
    let (lo, hi) = limits(w, signed);
    ite(lt(hi, x), hi, ite(lt(x, lo), lo, x))
}

/// `~x`
pub fn complement(x: T, w: usize, signed: bool) -> T {
    let last = if signed { int(-1) } else { sub(pow2(w), int(1)) };
    sub(last, x)
}

/// `x << y` before it is held against the type, for `0 <= y < w`.
pub fn shift_left(x: T, y: T, w: usize) -> T {
    if let Some(k @ 0..=1023) = small(y) {
        return mul(x, pow2(k as usize));
    }
    let factor = val(x);
    let at = |i: usize| factor.as_ref().map_or(pow2(i), |c| num(c.mul(&Big::pow2(i))));
    let all = (0..w).rev().fold(at(w), |rest, i| ite(eq(y, int(i as i64)), at(i), rest));
    if factor.is_some() {
        all
    } else {
        mul(x, all)
    }
}

/// `x & c` for a constant `c` of ones only.
fn low_bits(x: T, y: T) -> Option<T> {
    let ones = |c: &Big| !c.is_neg() && *c == Big::pow2(c.bits()).sub(&Big::from(1));
    let by = |x: T, c: T| val(c).filter(ones).map(|c| rem(x, pow2(c.bits())));
    by(x, y).or_else(|| by(y, x))
}

/// In `x & c` only as many bits of `x` count as the constant `c` has, so the other side can be made one that is not
/// below 0.
fn cut_to_mask(x: T, y: T) -> Option<(T, T)> {
    let bits = |c: T| val(c).filter(|c| !c.is_neg()).map(|c| c.bits());
    match (bits(x), bits(y)) {
        (_, Some(n)) => Some((rem(x, pow2(n)), y)),
        (Some(n), None) => Some((x, rem(y, pow2(n)))),
        _ => None,
    }
}

/// The last `w` bits of a signed number, as a word.
fn pattern(x: T, w: usize) -> T {
    rem(x, pow2(w))
}

/// The signed number with these `w` bits.
fn from_pattern(x: T, w: usize) -> T {
    ite(lt(x, pow2(w - 1)), x, sub(x, pow2(w)))
}

/// `x >> y`, which keeps the sign, by `shr`, the shift of a word that is not below 0: `~(~x >> y)` for one below 0.
pub fn shift(x: T, y: T, signed: bool, shr: impl FnOnce(T, T) -> T) -> T {
    if let Some(k @ 0..=1023) = small(y) {
        return div(x, pow2(k as usize));
    }
    if !signed {
        return shr(x, y);
    }
    let below = lt(x, int(0));
    let flip = |x: T| sub(int(-1), x);
    let moved = shr(ite(below, flip(x), x), y);
    ite(below, flip(moved), moved)
}

/// `x & y` and its like by `op`, the operation of words that are not below 0. `signed` has the width of signed numbers.
pub fn bitwise(name: &str, x: T, y: T, signed: Option<usize>, op: impl FnOnce(T, T) -> T) -> T {
    let and = name == "f:and";
    if let Some(r) = low_bits(x, y).filter(|_| and) {
        return r;
    }
    let Some(w) = signed else {
        return op(x, y);
    };
    if let Some((x, y)) = cut_to_mask(x, y).filter(|_| and) {
        return op(x, y);
    }
    from_pattern(op(pattern(x, w), pattern(y, w)), w)
}

/// `x / y` and `x % y` of signed numbers for `y > 0`: towards 0, the rest with the sign of `x`.
pub fn toward_zero(x: T, y: T) -> (T, T) {
    let below = lt(x, int(0));
    let size = div(ite(below, mul(int(-1), x), x), y);
    let q = ite(below, mul(int(-1), size), size);
    if val(y).is_none() {
        let rest = rem(ite(below, mul(int(-1), x), x), y);
        return (q, ite(below, mul(int(-1), rest), rest));
    }
    (q, sub(x, mul(q, y)))
}
