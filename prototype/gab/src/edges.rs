//! Writes `t/negedges.gab`: every operator of a clause and the same operator in the program, on the smallest and the
//! largest number, zero, one, minus one and their like, in every width, signed and unsigned. The results are computed
//! here with `i128` and nothing of the checker; each is asserted of both, and another result is refused.
use std::fmt::Write;

struct Ty {
    name: String,
    w: u32,
    lo: i128,
    hi: i128,
}

impl Ty {
    fn new(signed: bool, w: u32) -> Ty {
        let name = format!("{}{w}", if signed { "i" } else { "u" });
        let (lo, hi) = if signed { (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1) } else { (0, (1i128 << w) - 1) };
        Ty { name, w, lo, hi }
    }
    fn fits(&self, x: i128) -> bool {
        self.lo <= x && x <= self.hi
    }
    /// The number of this type with the same last bits.
    fn wrap(&self, x: i128) -> i128 {
        (x - self.lo).rem_euclid(1i128 << self.w) + self.lo
    }
    fn edges(&self) -> Vec<i128> {
        let half = 1i128 << (self.w / 2);
        let mut v = vec![self.lo, self.lo + 1, -7, -1, 0, 1, 2, 6, half, self.hi - 1, self.hi];
        v.retain(|x| self.fits(*x));
        v.sort();
        v.dedup();
        v
    }
}

/// The result of the operator without a width, and whether the program may ask for it.
fn exact(op: &str, a: i128, b: i128, t: &Ty) -> Option<(i128, bool)> {
    let shift = 0 <= b && b < t.w as i128;
    let r = match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a.checked_mul(b)?,
        "/" if b != 0 => a / b,
        "%" if b != 0 => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "+%" => t.wrap(a + b),
        "-%" => t.wrap(a - b),
        "*%" => t.wrap(a.checked_mul(b)?),
        ">>" if shift => a >> b,
        "<<" if shift => a.checked_mul(1i128 << b)?,
        "<<%" if shift => t.wrap(a.checked_mul(1i128 << b)?),
        _ => return None,
    };
    let quotient = !matches!(op, "/" | "%") || t.fits(a / b);
    Some((r, t.fits(r) && quotient))
}

fn number(x: i128) -> String {
    x.to_string()
}

/// Questions whose search does not end within the steps of the tool: said as undecided, never as refuted.
const LONG: [(&str, i128, i128, &str); 4] = [
    ("|", 65536, 2147483646, "i32"),
    ("|", 2147483646, 65536, "i32"),
    ("^", 2147483647, 2147483647, "i32"),
    ("|", 9223372036854775807, 4294967296, "i64"),
];

fn text(t: &Ty) -> String {
    let mut o = String::from("// Made by `gab edges`.\n");
    let mut n = 0;
    let ops = ["+", "-", "*", "/", "%", "&", "|", "^", "+%", "-%", "*%", ">>", "<<", "<<%"];
    {
        for op in ops {
            for (a, b) in t.edges().iter().flat_map(|a| t.edges().into_iter().map(|b| (*a, b))) {
                let Some((r, runs)) = exact(op, a, b, t) else { continue };
                // The shift of a word is a word, so where the program refuses it there is nothing to compare.
                if op == "<<" && !runs {
                    continue;
                }
                n += 1;
                let (ty, count) = (&t.name, if op.contains("<<") || op == ">>" { " as u32" } else { "" });
                let place = if t.lo < 0 && !count.is_empty() { "" } else { count };
                let _ = write!(o, "fn e{n}(a: {ty}, b: {ty}) requires a == {} && b == {} {{ ", number(a), number(b));
                if runs {
                    let _ = write!(o, "let r = a {op} b{place}; assert r == {}; ", number(r));
                }
                let _ = writeln!(o, "assert (a {op} b{place}) == {}; }}{}", number(r),
                    if LONG.contains(&(op, a, b, ty.as_str())) { " // clause-undecided" } else { "" });
                let other = if t.fits(r + 1) { r + 1 } else { r - 1 };
                if (n % 7) == 0 {
                    let _ = writeln!(o, "fn w{n}(a: {ty}, b: {ty}) requires a == {} && b == {} {{ assert (a {op} b{place}) \
                        == {}; }} // assert-unproven", number(a), number(b), number(other));
                }
            }
        }
        for a in t.edges() {
            n += 1;
            let ty = &t.name;
            let not = -1 - a + if t.lo < 0 { 0 } else { t.hi + 1 };
            let _ = write!(o, "fn e{n}(a: {ty}) requires a == {} {{ let r = ~a; assert r == {not}; assert ~a == {not}; ", number(a));
            if t.lo < 0 {
                if t.fits(-a) {
                    let _ = write!(o, "let m = -a; assert m == {}; ", -a);
                }
                let _ = write!(o, "assert -a == {}; ", -a);
            }
            let _ = writeln!(o, "if a < {0} {{ assert {1}; }} else {{ assert !{1}; }} }}", t.hi / 2, a < t.hi / 2);
        }
    }
    o
}

pub fn run() -> bool {
    [true, false].iter().flat_map(|s| [8, 16, 32, 64].map(|w| Ty::new(*s, w))).all(|ty| {
        let t = text(&ty);
        println!("negedge_{}.gab: {} functions", ty.name, t.matches("\nfn ").count());
        std::fs::write(format!("prototype/tests/negedge_{}.gab", ty.name), t).is_ok()
    })
}
