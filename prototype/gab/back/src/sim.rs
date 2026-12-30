//! What a graph does, step by step, on one group of lanes after another: the yardstick for what comes back from the
//! card. It reads the graph as it was written, before any pass, and shares nothing with the passes.
use crate::gir::*;
use std::arch::asm;
use std::collections::HashMap;

/// The numbers of the rounding of `mode` in the control word of the processor.
fn control(r: Rnd) -> u32 { 0x1f80 | match r { Rnd::Near => 0, Rnd::Down => 1 << 13, Rnd::Up => 2 << 13, Rnd::Zero => 3 << 13 } }
macro_rules! two { ($name:ident, $t:ty, $i:literal) => {
    fn $name(r: Rnd, a: $t, b: $t) -> $t {
        let (mut x, c, d) = (a, control(r), 0x1f80u32);
        // The control word is set and set back around the one operation.
        unsafe { asm!("ldmxcsr [{c}]", concat!($i, " {x}, {y}"), "ldmxcsr [{d}]", c = in(reg) &c, d = in(reg) &d, x = inout(xmm_reg) x, y = in(xmm_reg) b) };
        x
    }
} }
two!(add32, f32, "addss"); two!(mul32, f32, "mulss"); two!(div32, f32, "divss"); two!(root32, f32, "sqrtss");
two!(add64, f64, "addsd"); two!(mul64, f64, "mulsd"); two!(div64, f64, "divsd"); two!(root64, f64, "sqrtsd");
macro_rules! three { ($name:ident, $t:ty, $i:literal) => {
    fn $name(r: Rnd, a: $t, b: $t, e: $t) -> $t {
        let (mut x, c, d) = (a, control(r), 0x1f80u32);
        unsafe { asm!("ldmxcsr [{c}]", concat!($i, " {x}, {y}, {z}"), "ldmxcsr [{d}]", c = in(reg) &c, d = in(reg) &d, x = inout(xmm_reg) x, y = in(xmm_reg) b, z = in(xmm_reg) e) };
        x
    }
} }
three!(fma32, f32, "vfmadd213ss"); three!(fma64, f64, "vfmadd213sd");

/// `m` times two to the `e`, rounded to the type: bits of the significand and the least exponent that has all of them.
fn rounded(t: T, r: Rnd, minus: bool, m: u128, e: i32) -> u64 {
    let (p, least, most, bits) = match t { T::F16 => (11, -14, 15, 16), T::F32 => (24, -126, 127, 32), _ => (53, -1022, 1023, 64) };
    let sign = (minus as u64) << (bits - 1);
    if m == 0 { return sign; }
    let top = 127 - m.leading_zeros() as i32 + e;
    // The place of the last bit that stays.
    let last = top.max(least) - (p - 1);
    let k = last - e;
    let (mut q, rest, half) = if k <= 0 { (m << -k, 0, 1) } else if k > 127 { (0, 1, 2) } else { (m >> k, m & ((1 << k) - 1), 1u128 << (k - 1)) };
    let up = match r { Rnd::Near => rest > half || rest == half && q & 1 == 1, Rnd::Down => minus && rest != 0, Rnd::Up => !minus && rest != 0, Rnd::Zero => false };
    q += up as u128;
    let mut last = last;
    if q >> p != 0 { q >>= 1; last += 1; }
    let normal = q >> (p - 1) != 0;
    let field = if normal { (last + p - 1 + most) as u64 } else { 0 };
    let inf = (2 * most + 1) as u64;
    if normal && last + p - 1 > most {
        let stays = matches!((r, minus), (Rnd::Zero, _) | (Rnd::Down, false) | (Rnd::Up, true));
        return sign | if stays { (inf << (p - 1)) - 1 } else { inf << (p - 1) };
    }
    sign | field << (p - 1) | q as u64 & ((1 << (p - 1)) - 1)
}
/// A float of the type as one of 64 bits, which holds each of them.
pub fn wide(t: T, v: u64) -> f64 {
    match t {
        T::F64 => f64::from_bits(v),
        T::F32 => f32::from_bits(v as u32) as f64,
        _ => {
            let (s, e, m) = (v >> 15 & 1, v >> 10 & 31, v & 1023);
            let x = match e { 0 => m as f64 * 2f64.powi(-24), 31 => if m == 0 { f64::INFINITY } else { f64::NAN }, _ => (1024 + m) as f64 * 2f64.powi(e as i32 - 25) };
            if s == 1 { -x } else { x }
        }
    }
}
fn to(t: T, r: Rnd, x: f64) -> u64 {
    if t == T::F64 { return x.to_bits(); }
    if x.is_nan() { return if t == T::F16 { 0x7e00 } else { 0x7fc0_0000 }; }
    if x.is_infinite() { return (if t == T::F16 { 0x7c00 } else { 0x7f80_0000 }) | if x < 0.0 { 1 << (t.bits() - 1) } else { 0 }; }
    let b = x.to_bits();
    let (e, m) = ((b >> 52 & 2047) as i32, b & ((1 << 52) - 1));
    let (m, e) = if e == 0 { (m, -1074) } else { (m | 1 << 52, e - 1075) };
    rounded(t, r, x.is_sign_negative(), m as u128, e)
}
fn signed(v: u64, t: T) -> i64 { let k = 64 - t.bits(); ((v << k) as i64) >> k }

pub struct Memory { /** Where each part begins, and its bytes. */ pub parts: Vec<(u64, Vec<u8>)> }
impl Memory {
    fn at(&mut self, a: u64, n: usize) -> &mut [u8] {
        for (from, b) in &mut self.parts { if a >= *from && a - *from + n as u64 <= b.len() as u64 { let k = (a - *from) as usize; return &mut b[k..k + n]; } }
        panic!("no memory at {a:#x}")
    }
    fn get(&mut self, a: u64, n: usize) -> u64 { let mut x = [0; 8]; x[..n].copy_from_slice(self.at(a, n)); u64::from_le_bytes(x) }
    fn put(&mut self, a: u64, n: usize, v: u64) { self.at(a, n).copy_from_slice(&v.to_le_bytes()[..n]) }
}

struct Lane { v: Vec<u64>, seen: Vec<u32>, turn: u32, b: B, i: usize, done: bool, id: [u32; 4], steps: u64 }
/// Who wrote and who read a byte since all met last: a lane, or many.
#[derive(Clone, Copy, Default)]
struct Seen { wrote: Option<u32>, read: Option<u32> }
struct Run<'a> { /** The last bit of a NaN that is computed. */ odd: u64, seen: &'a mut HashMap<u64, Seen>, g: &'a Gir, args: &'a [u8], mem: &'a mut Memory, group: u32, groups: u32 }

/// Runs the kernel for `groups` groups in one row; the memory of each group begins with zeros at `SHARED`.
pub const SHARED: u64 = 0;
/// Here the frame of the first lane begins, and those of the others behind it.
const FRAMES: u64 = 1 << 20;
pub fn run(g: &Gir, args: &[u8], mem: &mut Memory, groups: u32, odd: u64) {
    let [x, y, z] = g.group;
    let mut seen = HashMap::new();
    for group in 0..groups {
        let size = g.obj.iter().map(|o| o.size as usize + 64).sum::<usize>();
        mem.parts.retain(|p| p.0 != SHARED && p.0 != FRAMES);
        seen.retain(|a, _| *a >= 1 << 32);
        mem.parts.push((SHARED, vec![0; size]));
        mem.parts.push((FRAMES, vec![0x55 ^ odd as u8; (g.frame * x * y * z) as usize]));
        let mut r = Run { odd, seen: &mut seen, g, args, mem, group, groups };
        let mut all: Vec<Lane> = (0..x * y * z).map(|k| Lane { v: vec![0; g.n.len()], seen: vec![0; g.n.len()], turn: 1, b: 0, i: 0, done: false, id: [k % x, k / x % y, k / x / y, k], steps: 0 }).collect();
        loop {
            for l in &mut all { r.until_met(l); }
            if all.iter().all(|l| l.done) { break; }
            let (b, i) = (all[0].b, all[0].i);
            assert!(all.iter().all(|l| !l.done && (l.b, l.i) == (b, i)), "lanes meet at different places");
            r.meet(&mut all, g.b[b].i[i]);
            for l in &mut all { l.i += 1; }
        }
    }
}

impl Run<'_> {
    fn meet(&mut self, all: &mut [Lane], n: N) {
        let a = self.g.n[n as usize].a;
        if self.g.op(n) == (Op::Meet { warp: false }) { self.seen.retain(|a, _| *a >= 1 << 32); }
        let had: Vec<[u64; 2]> = all.iter_mut().map(|l| [0, 1].map(|k| if a[k] == NO { 0 } else { self.value(l, a[k]) })).collect();
        for k in 0..all.len() {
            let from = k / 32 * 32;
            let bits = |f: &dyn Fn(usize) -> bool| (0..32).filter(|j| from + j < all.len() && f(from + j)).map(|j| 1u64 << j).sum::<u64>();
            let v = match self.g.op(n) {
                Op::Ballot => bits(&|j| had[j][0] != 0),
                Op::Same => bits(&|j| had[j][0] == had[k][0]),
                Op::Shuffle => had[from + had[k][1] as usize][0],
                _ => 0,
            };
            all[k].v[n as usize] = v;
        }
    }
    fn until_met(&mut self, l: &mut Lane) {
        while !l.done {
            let b = &self.g.b[l.b];
            if l.i < b.i.len() {
                if matches!(self.g.op(b.i[l.i]), Op::Meet { .. } | Op::Ballot | Op::Shuffle | Op::Same) { return; }
                self.effect(l, b.i[l.i]);
                l.i += 1;
                continue;
            }
            let e = match &b.t { Term::Ret => { l.done = true; return; } Term::Jump(e) => e, Term::Br(c, x, y) => if self.value(l, *c) != 0 { x } else { y } };
            let v: Vec<u64> = e.a.iter().map(|a| self.value(l, *a)).collect();
            for (p, v) in self.g.b[e.to].p.iter().zip(v) { l.v[*p as usize] = v; self.fact(*p, v); }
            (l.b, l.i) = (e.to, 0);
            l.turn += 1;
            l.steps += 1;
            assert!(l.steps < 2_000_000, "the graph does not end");
        }
    }
    /// What the graph says of a value holds.
    fn fact(&self, n: N, v: u64) { let r = self.g.rng[n as usize]; assert!(self.g.ty(n).float() || r.0 <= v && v <= r.1, "node {n} is {v}, outside {r:?}"); }
    /// No two lanes use a byte of which one of them changes it.
    fn alone(&mut self, l: &Lane, a: u64, n: u64, writes: bool) {
        let me = self.group << 16 | l.id[3];
        for a in a..a + n {
            let s = self.seen.entry(a).or_default();
            assert!(s.wrote.is_none_or(|w| w == me) && (!writes || s.read.is_none_or(|r| r == me)), "two lanes at {a:#x}");
            if writes { s.wrote = Some(me); } else { s.read = Some(if s.read.is_none_or(|r| r == me) { me } else { u32::MAX }); }
        }
    }
    fn effect(&mut self, l: &mut Lane, n: N) {
        let nd = self.g.n[n as usize];
        let a = nd.a.map(|a| if a == NO { 0 } else { self.value(l, a) });
        match nd.op {
            Op::Load { .. } => self.alone(l, a[0], nd.ty.bytes() as u64, false),
            Op::Store { .. } => self.alone(l, a[0], self.g.ty(nd.a[1]).bytes() as u64, true),
            _ => {}
        }
        let old = match nd.op {
            Op::Load { .. } | Op::ALoad { .. } => self.mem.get(a[0], nd.ty.bytes() as usize),
            Op::Store { .. } | Op::AStore { .. } => { self.mem.put(a[0], self.g.ty(nd.a[1]).bytes() as usize, a[1]); 0 }
            Op::Atom { op, .. } => {
                let t = self.g.ty(nd.a[1]);
                let old = self.mem.get(a[0], t.bytes() as usize);
                let (s, o) = (signed(a[1], t), signed(old, t));
                let new = match op { At::Add => old.wrapping_add(a[1]), At::Min => old.min(a[1]), At::Max => old.max(a[1]), At::SMin => o.min(s) as u64, At::SMax => o.max(s) as u64, At::And => old & a[1], At::Or => old | a[1], At::Xor => old ^ a[1], At::Xchg => a[1] };
                self.mem.put(a[0], t.bytes() as usize, new & t.mask());
                old
            }
            Op::Fence { .. } => 0,
            o => panic!("no rule for {o:?}"),
        };
        l.v[n as usize] = old;
        if nd.ty != T::None { self.fact(n, old); }
    }
    fn value(&mut self, l: &mut Lane, n: N) -> u64 {
        let nd = self.g.n[n as usize];
        if nd.op.effect() || matches!(nd.op, Op::Param(_)) { return l.v[n as usize]; }
        if l.seen[n as usize] == l.turn { return l.v[n as usize]; }
        // Of a choice only the value that it takes is asked for: a fact on the other way need not hold. The same for a
        // truth that the first one decides.
        let a = if nd.op == Op::Sel { let c = self.value(l, nd.a[0]); let v = self.value(l, nd.a[if c != 0 { 1 } else { 2 }]); [c, v, v] } else if nd.ty == T::B && matches!(nd.op, Op::And | Op::Or) { let c = self.value(l, nd.a[0]); let v = if (c != 0) == (nd.op == Op::Or) { c } else { self.value(l, nd.a[1]) }; [c, v, 0] } else { nd.a.map(|a| if a == NO { 0 } else { self.value(l, a) }) };
        let at = if nd.a[0] == NO { nd.ty } else { self.g.ty(nd.a[0]) };
        let mut v = self.pure(l, nd.op, nd.ty, at, a) & nd.ty.mask();
        let moves = matches!(nd.op, Op::Const(_) | Op::Arg(_) | Op::Bits | Op::Sel);
        if nd.ty.float() && !moves && wide(nd.ty, v).is_nan() { v = match nd.ty { T::F16 => 0x7e00, T::F32 => 0x7fc0_0000, _ => 0x7ff8 << 48 } | self.odd; }
        l.seen[n as usize] = l.turn;
        l.v[n as usize] = v;
        self.fact(n, v);
        v
    }
    fn pure(&self, l: &Lane, op: Op, t: T, at: T, [a, b, c]: [u64; 3]) -> u64 {
        let (sa, sb) = (signed(a, at), signed(b, at));
        let shown = |x: X, u: i128, s: i128| {
            let holds = match x { X::Wraps => true, X::U => u >= 0 && u <= t.mask() as i128, X::S => s == signed(s as u64 & t.mask(), t) as i128 };
            assert!(holds, "{op:?} leaves its type");
            u as u64
        };
        let (ua, ub, za, zb) = (a as i128, b as i128, sa as i128, sb as i128);
        let x = |v: u64| wide(at, v);
        let single = |v: u64| f32::from_bits(v as u32);
        match op {
            Op::Const(v) => v,
            Op::Add(x) => shown(x, ua + ub, za + zb), Op::Sub(x) => shown(x, ua - ub, za - zb),
            Op::Mul(x) => if x == X::Wraps { a.wrapping_mul(b) } else { shown(x, ua * ub, za * zb) },
            Op::MulHi { s } => if s { (za * zb >> t.bits()) as u64 } else { (a as u128 * b as u128 >> t.bits()) as u64 },
            Op::Div { s } | Op::Rem { s } => {
                assert!(b != 0 && !(s && sb == -1 && a == 1 << (t.bits() - 1)), "a division without a result");
                match (op, s) { (Op::Div { .. }, false) => a / b, (Op::Div { .. }, true) => (sa / sb) as u64, (_, false) => a % b, _ => (sa % sb) as u64 }
            }
            Op::And => a & b, Op::Or => a | b, Op::Xor => a ^ b,
            Op::Shl => { assert!(b < t.bits() as u64); a << b }
            Op::Shr { s } => { assert!(b < t.bits() as u64); if s { (sa >> b) as u64 } else { a >> b } }
            Op::Min { s } => if s { sa.min(sb) as u64 } else { a.min(b) }, Op::Max { s } => if s { sa.max(sb) as u64 } else { a.max(b) },
            Op::Eq => (a == b) as u64, Op::Lt { s } => (if s { sa < sb } else { a < b }) as u64,
            Op::Sel => if a != 0 { b } else { c },
            Op::Zext | Op::Trunc | Op::Bits => a, Op::Sext => sa as u64,
            Op::Popc => a.count_ones() as u64, Op::Clz => (a.leading_zeros() - (64 - at.bits())) as u64, Op::Brev => a.reverse_bits() >> (64 - at.bits()),
            Op::Fadd(r) | Op::Fmul(r) | Op::Fdiv(r) | Op::Fsqrt(r) if t == T::F64 => {
                let (a, b) = (f64::from_bits(a), f64::from_bits(b));
                match op { Op::Fadd(_) => add64(r, a, b), Op::Fmul(_) => mul64(r, a, b), Op::Fdiv(_) => div64(r, a, b), _ => root64(r, a, a) }.to_bits()
            }
            Op::Fadd(r) | Op::Fmul(r) | Op::Fdiv(r) | Op::Fsqrt(r) => {
                let (p, q) = if t == T::F32 { (single(a), single(b)) } else { (x(a) as f32, x(b) as f32) };
                let v = match op { Op::Fadd(_) => add32(r, p, q), Op::Fmul(_) => mul32(r, p, q), Op::Fdiv(_) => div32(r, p, q), _ => root32(r, p, p) };
                if t == T::F32 { v.to_bits() as u64 } else { to(t, r, v as f64) }
            }
            Op::Fma(r) => if t == T::F64 { fma64(r, f64::from_bits(a), f64::from_bits(b), f64::from_bits(c)).to_bits() } else { assert!(t == T::F32); fma32(r, single(a), single(b), single(c)).to_bits() as u64 },
            Op::Fneg => a ^ 1 << (t.bits() - 1), Op::Fabs => a & t.mask() >> 1,
            Op::Fmin | Op::Fmax => {
                let (p, q) = (x(a), x(b));
                let less = p < q || p == q && p.is_sign_negative();
                if p.is_nan() || !q.is_nan() && less != (op == Op::Fmin) { b } else { a }
            }
            Op::Feq => (x(a) == x(b)) as u64, Op::Flt => (x(a) < x(b)) as u64, Op::Fle => (x(a) <= x(b)) as u64,
            Op::Fcvt(r) => to(t, r, x(a)),
            Op::I2f { s, r } => { let m = s && sa < 0; rounded(t, r, m, if m { sa.unsigned_abs() } else { a } as u128, 0) }
            Op::Frnd(r) => to(t, Rnd::Near, whole(r, x(a))),
            Op::F2i { s, r } => {
                let v = whole(r, x(a));
                let hi = 2f64.powi(t.bits() as i32 - s as i32);
                assert!(v < hi && v >= if s { -hi } else { 0.0 }, "a float outside the integers");
                if s { v as i64 as u64 } else { v as u64 }
            }
            // The card is off by at most one in the last place; here it always is.
            Op::Approx(Fn1::Rcp) => { let v = 1.0 / single(a); (if v.is_finite() && v != 0.0 { v.to_bits() - 1 } else { v.to_bits() }) as u64 }
            Op::Pack => a | b << 32,
            Op::Within(lo, hi) => { assert!(lo <= a && a <= hi, "a fact that does not hold"); a }
            Op::Sreg(s) => (match s {
                Sr::Tid(k) => l.id[k as usize], Sr::Ctaid(k) => if k == 0 { self.group } else { 0 }, Sr::Ntid(k) => self.g.group[k as usize], Sr::Nctaid(k) => if k == 0 { self.groups } else { 1 },
                Sr::Lane => l.id[3] % 32, Sr::Warp => l.id[3] / 32, Sr::LtMask => (1 << (l.id[3] % 32)) - 1,
            }) as u64,
            Op::Arg(k) => { let mut v = [0; 8]; let n = t.bytes() as usize; v[..n].copy_from_slice(&self.args[k as usize..][..n]); u64::from_le_bytes(v) }
            Op::Sym(k) => { assert!(k == 0); SHARED }
            Op::Frame(k) => FRAMES + (l.id[3] * self.g.frame + k) as u64,
            o => panic!("no rule for {o:?}"),
        }
    }
}
fn whole(r: Rnd, x: f64) -> f64 { match r { Rnd::Near => x.round_ties_even(), Rnd::Down => x.floor(), Rnd::Up => x.ceil(), Rnd::Zero => x.trunc() } }

#[cfg(test)]
mod test {
    use super::*;
    /// The rounding by hand gives what the processor gives.
    #[test]
    fn rounds_as_the_processor() {
        let mut s = 7u64;
        for _ in 0..200_000 {
            s = s.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(1);
            let x = f64::from_bits(s ^ s >> 29);
            let y = f64::from_bits(0x3690_0000_0000_0000 + (s >> 4) % 0x1200_0000_0000_0000);
            for x in [x, y] { if !x.is_nan() { assert_eq!(to(T::F32, Rnd::Near, x), (x as f32).to_bits() as u64); } }
            let v = s ^ s >> 31;
            assert_eq!(rounded(T::F32, Rnd::Near, false, v as u128, 0), (v as f32).to_bits() as u64);
            assert_eq!(rounded(T::F64, Rnd::Near, false, v as u128, 0), (v as f64).to_bits());
        }
    }
}
