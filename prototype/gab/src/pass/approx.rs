//! The bounds of `std.approx` and of sums of products can be met: by the correctly rounded result, and by a method in the
//! next wider type that loses eight bits on its way. The bounds speak only of the exact value, so any value in the place
//! of a result stands for every function. All numbers are whole: a value is a mantissa of 120 bits.
use super::Report;
use crate::sem::Refusal;

/// Name, bits that the type holds, bits of the next wider type (a pair for `f64`).
const TYPES: [(&str, u32, u32); 4] = [("bf16", 8, 24), ("f16", 11, 24), ("f32", 24, 53), ("f64", 53, 106)];
const MANTISSA: u32 = 120;
const LOST: u32 = 8;
const VALUES: usize = 2000;

/// Reproducible numbers.
struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// Exactly `bits` bits; some are close to a tie between two numbers of `p` bits.
    fn mantissa(&mut self, bits: u32, p: u32) -> u128 {
        let wide = (self.next() as u128) << 64 | self.next() as u128;
        let m = wide >> (128 - bits) | 1 << (bits - 1);
        if self.next() % 4 != 0 {
            return m;
        }
        let half = 1u128 << (bits - p - 1);
        (m >> (bits - p) << (bits - p)) + half - 1 + self.next() as u128 % 3
    }
}

/// The nearest number with `p` bits, of two the even one.
fn rounded(m: u128, p: u32) -> u128 {
    let bits = 128 - m.leading_zeros();
    if bits <= p {
        return m;
    }
    let (cut, half) = (bits - p, 1u128 << (bits - p - 1));
    let (n, rest) = (m >> cut, m & ((1 << cut) - 1));
    (n + u128::from(rest > half || rest == half && n & 1 == 1)) << cut
}

/// The error of the two methods in units of `2^-(p - 2)` of the value, the unit that all bounds are at least.
fn worst(r: &mut Random, p: u32, wide: u32) -> f64 {
    let mut worst: f64 = 0.0;
    for i in 0..VALUES {
        let exact = r.mantissa(MANTISSA, p);
        let off = exact >> (wide - LOST);
        let reached = if i % 2 == 0 { exact + off } else { exact - off };
        for z in [rounded(exact, p), rounded(reached, p)] {
            // error / (exact / 2^(p - 2)), where both fit 120 bits
            worst = worst.max(z.abs_diff(exact) as f64 * 2f64.powi(p as i32 - 2) / exact as f64);
        }
    }
    worst
}

fn signed(x: i128, p: u32) -> i128 {
    let m = rounded(x.unsigned_abs(), p) as i128;
    if x < 0 { -m } else { m }
}

/// `count` terms added one by one: the error in units of `((1 + 2^-p)^count - 1) * sum of the absolute values`.
fn sum_error(r: &mut Random, p: u32, count: usize) -> f64 {
    let term = |r: &mut Random| {
        let m = r.mantissa(p, p.min(7)) << 60 >> (r.next() % 30);
        let x = rounded(m, p) as i128;
        if r.next() % 2 == 0 { x } else { -x }
    };
    let mut xs: Vec<i128> = (0..count).map(|_| term(r)).collect();
    let (exact, size): (i128, u128) = (xs.iter().sum(), xs.iter().map(|x| x.unsigned_abs()).sum());
    let allowed = ((count as f64) * 2f64.powi(-(p as i32)).ln_1p()).exp_m1() * size as f64;
    let mut worst: f64 = 0.0;
    for _ in 0..2 {
        let got = xs.iter().fold(0, |a, x| signed(a + x, p));
        worst = worst.max(got.abs_diff(exact) as f64 / allowed);
        xs.sort_by_key(|x| std::cmp::Reverse(x.unsigned_abs()));
    }
    worst
}

pub fn run() -> Report {
    let mut r = Report::new("approx");
    let mut g = Random(5);
    let mut shown = vec![];
    for (name, p, wide) in TYPES {
        let one = worst(&mut g, p, wide);
        let sum = [4, 64, 1024].map(|k| (0..20).map(|_| sum_error(&mut g, p, k)).fold(0.0, f64::max));
        let sums = sum.map(|x| format!("{x:.3}")).join(" ");
        shown.push(format!("{name} {one:.2} of the bound, sums of 4, 64, 1024 terms {sums}"));
        if one > 1.0 || sum.iter().any(|x| *x > 1.0) {
            let text = format!("{name}: a bound that no method meets");
            r.refusals.push(Refusal { file: "SYNTAX", line: 0, name: "bound-not-met", text, site: 0 });
        }
    }
    r.summary = shown.join("; ");
    r
}
