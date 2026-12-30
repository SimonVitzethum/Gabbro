//! Kernels that nobody wrote and that can run: every address lies in its memory, no two lanes race, every loop ends,
//! and every fact that the graph states holds. They start on the card and in `sim`, and both must leave the same bytes.
use crate::gir::*;
use crate::sim::{self, Memory};

pub const GROUPS: u32 = 2;
/// Bytes that belong to one lane in the memory all lanes write, and in that of the group.
const OWN: u64 = 512;
const ROW: u64 = 64;
/// The arguments: what is read, small numbers, what is written, what all lanes add to; then values.
const READ: u32 = 0;
const SMALL: u32 = 8;
const OUT: u32 = 16;
const SUMS: u32 = 24;
/// The regions of the same memories.
const R: [u32; 5] = [0, 1, 2, 3, 4];
/// Seeds from here on also have what a compiler unrolls and hoists: loads behind a test of their bound, many in a row,
/// loops of few passes that keep a total in one place, and an array of the lane.
const MORE: u64 = 1_000_000;
/// Seeds from here on also have arrays of the lane that repeat what is read, and loops that go through them.
const COPIES: u64 = 2_000_000;
/// Seeds from here on also have an array of the lane that is filled and emptied from its end.
const PILES: u64 = 3_000_000;
/// Seeds from here on also have loops whose passes can run side by side.
const ROWS: u64 = 4_000_000;
/// The same kernels without places where lanes meet or tell each other something, so that one lane can run after another.
pub const ALONE: u64 = 10_000_000;
const FRAME: u64 = 128;
/// No small number is greater.
const TOP: u64 = 100;

/// The buffers as they are before the kernel starts, in the order of the arguments, and the values behind them.
pub fn inputs(g: &Gir) -> (Vec<Vec<u8>>, Vec<u8>) {
    let mut d = Dice::new(1);
    let read = (0..512).flat_map(|k| match k % 4 { 0 => d.next() | d.next() << 40, 1 => (d.below(4000) as f64 / 8.0 - 200.0).to_bits(), 2 => ((d.below(4000) as f32 / 8.0 - 200.0).to_bits() as u64) << 32 | (d.below(900) as f32 / 7.0).to_bits() as u64, _ => d.below(1000) as u64 }.to_le_bytes()).collect();
    let small = (0..512).flat_map(|_| (d.next() % (TOP + 1)).to_le_bytes()).collect();
    let lanes = (g.group.iter().product::<u32>() * GROUPS) as usize;
    let values = [0x0123_4567_89ab_cdefu64, 0xffff_ffff_0000_0011, 2.75f64.to_bits(), (1.5f32.to_bits() as u64) << 32 | 7].iter().flat_map(|v| v.to_le_bytes()).collect();
    (vec![read, small, vec![0; lanes * OWN as usize], vec![0; 8 * 16]], values)
}
/// What the kernel leaves in the memory that it writes.
pub fn expected(g: &Gir) -> Vec<Vec<u8>> {
    let one = with_places(g, 1 << 32, 0);
    assert!(one == with_places(g, 5 << 33 | 1 << 20, 1), "an address or the bits of a NaN are among the results");
    one
}
fn with_places(g: &Gir, far: u64, odd: u64) -> Vec<Vec<u8>> {
    let (all, values) = inputs(g);
    let base: Vec<u64> = (1..=all.len() as u64).map(|k| k * far).collect();
    let mut args: Vec<u8> = base.iter().flat_map(|b| b.to_le_bytes()).collect();
    args.extend(values);
    let mut m = Memory { parts: base.into_iter().zip(all).collect() };
    let n = m.parts.len();
    sim::run(g, &args, &mut m, GROUPS, odd);
    m.parts.truncate(n);
    m.parts.into_iter().map(|p| p.1).collect()
}

struct Dice(u64);
impl Dice {
    fn new(seed: u64) -> Dice { Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1) }
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 11 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn one(&mut self, n: usize) -> bool { self.below(n) == 0 }
}
const FLOATS: [T; 3] = [T::F16, T::F32, T::F64];
const ROUND: [Rnd; 7] = [Rnd::Near, Rnd::Near, Rnd::Near, Rnd::Near, Rnd::Down, Rnd::Up, Rnd::Zero];

mod rows;
struct Maker { /** There are loops that can run abreast. */ rows: bool, d: Dice, g: Gir, /** The values that may be used here. */ all: Vec<N>, /** No value of the node is greater. */ hi: Vec<u64>, /** Lanes never meet. */ alone: bool, /** All lanes are here. */ even: bool, loops: usize, lane: N, tid: N, more: bool, copies: bool, piles: bool }
/// A loop of `count` passes that is open.
struct Turn { h: B, out: B, i: N, count: u64, before: bool }
pub fn graph(seed: u64) -> Gir {
    let mut g = Gir::new(&format!("wild{seed}"));
    g.group = [32, 4, 1];
    g.args = 64;
    g.reg = ["read", "small", "out", "sums"].iter().enumerate().map(|(k, n)| Reg { name: n.to_string(), still: k < 2 }).collect();
    g.obj = vec![Obj { name: format!("row{seed}"), sp: Sp::Shared, size: 128 * ROW as u32, align: 8, init: vec![] }];
    let (alone, seed) = (seed >= ALONE, seed % ALONE);
    let mut m = Maker { d: Dice::new(seed), g, all: vec![], hi: vec![], alone, even: !alone, loops: 0, lane: NO, tid: NO, more: seed >= MORE, copies: seed >= COPIES && seed < ROWS, piles: seed >= PILES && seed < ROWS, rows: seed >= ROWS };
    if m.more { m.g.frame = FRAME as u32; m.g.reg.push(Reg { name: "row".into(), still: false }); }
    m.whole();
    m.g
}

impl Maker {
    fn most(&mut self, op: Op, ty: T, a: &[N], hi: u64) -> N {
        let mut p = [NO; 3];
        p[..a.len()].copy_from_slice(a);
        let n = self.g.raw(Node { op, ty, a: p });
        self.keep(n, hi)
    }
    fn keep(&mut self, n: N, hi: u64) -> N { self.hi.resize(self.g.n.len(), u64::MAX); self.hi[n as usize] = hi.min(self.g.ty(n).mask()); n }
    fn mk(&mut self, op: Op, ty: T, a: &[N]) -> N { self.most(op, ty, a, u64::MAX) }
    fn k(&mut self, ty: T, v: u64) -> N { self.most(Op::Const(v & ty.mask()), ty, &[], v) }
    fn top(&self, n: N) -> u64 { self.hi[n as usize] }
    fn act(&mut self, b: B, op: Op, ty: T, a: &[N]) -> N { let n = self.g.effect(b, op, ty, a); self.keep(n, u64::MAX) }
    fn add(&mut self, a: N, b: N) -> N {
        let (t, s) = (self.g.ty(a), self.top(a).checked_add(self.top(b)).unwrap_or(u64::MAX));
        self.sum(Op::Add, t, a, b, s)
    }
    fn mul(&mut self, a: N, b: N) -> N {
        let (t, s) = (self.g.ty(a), self.top(a).checked_mul(self.top(b)).unwrap_or(u64::MAX));
        self.sum(Op::Mul, t, a, b, s)
    }
    /// With what is known of the result, where it holds.
    fn sum(&mut self, op: fn(X) -> Op, t: T, a: N, b: N, s: u64) -> N {
        let x = if s <= t.mask() >> 1 { [X::U, X::S, X::U, X::Wraps][self.d.below(4)] } else if s <= t.mask() && s != u64::MAX { X::U } else { X::Wraps };
        self.most(op(x), t, &[a, b], if s <= t.mask() { s } else { u64::MAX })
    }
    fn ty(&mut self) -> T { [T::B, T::I32, T::I32, T::I32, T::I64, T::I64, T::I64, T::I8, T::I16, T::F16, T::F32, T::F32, T::F64][self.d.below(13)] }
    fn int(&mut self) -> T { [T::I8, T::I16, T::I32, T::I32, T::I64][self.d.below(5)] }
    fn number(&mut self, t: T) -> N {
        let d = &mut self.d;
        let v = match t {
            T::F16 => [0, 0x8000, 0x3c00, 0xbc00, 0x3800, 0x7c00, 0x7e00, 1, 0x4248][d.below(9)],
            T::F32 => [0.0f32, -0.0, 1.0, -1.0, 0.5, 4.0, 3.14159, f32::INFINITY, 1e-40, 1e30, 2.5, f32::NAN][d.below(12)].to_bits() as u64,
            T::F64 => [0.0f64, -0.0, 1.0, -1.0, 0.5, 4.0, 3.14159, f64::INFINITY, 1e-310, 1e300, 2.5, 0.1, f64::NAN][d.below(13)].to_bits(),
            _ => { let x = d.next(); [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 16, 31, 32, 63, 255, 256, 1000, u64::MAX, u64::MAX - 1, 1 << 31, u32::MAX as u64, 1 << 63, x, x % 100][d.below(24)] }
        };
        self.k(t, v)
    }
    /// An integer that is at most `m`, a number of ones.
    fn upto(&mut self, t: T, m: u64, deep: usize) -> N {
        let small: Vec<N> = self.all.iter().copied().filter(|n| self.g.ty(*n) == t && self.top(*n) <= m).collect();
        if !small.is_empty() && !self.d.one(3) { return small[self.d.below(small.len())]; }
        if self.d.one(4) { let v = self.d.next() & m; return self.k(t, v); }
        let v = self.value(t, deep);
        let m2 = self.k(t, m);
        let n = self.most(Op::And, t, &[v, m2], m);
        self.all.push(n);
        n
    }
    /// Without a NaN whose bits could be seen.
    fn plain(&mut self, v: N) -> N {
        let t = self.g.ty(v);
        if !t.float() { return v; }
        let same = self.mk(Op::Feq, T::B, &[v, v]);
        let nan = self.k(t, match t { T::F16 => 0x7e00, T::F32 => 0x7fc0_0000, _ => 0x7ff8 << 48 });
        self.mk(Op::Sel, t, &[same, v, nan])
    }
    /// A value of the type: one there is, a number, or a new computation.
    fn value(&mut self, t: T, deep: usize) -> N {
        let have: Vec<N> = self.all.iter().copied().filter(|n| self.g.ty(*n) == t).collect();
        let k = self.d.below(10);
        if k < 4 && !have.is_empty() { let i = self.d.below(have.len()); return have[if self.d.one(2) { i } else { have.len() - 1 - i / 4 }]; }
        if k < 5 || deep == 0 { return if have.is_empty() || self.d.one(3) { self.number(t) } else { have[self.d.below(have.len())] }; }
        let n = self.new(t, deep - 1);
        self.all.push(n);
        n
    }
    fn new(&mut self, t: T, deep: usize) -> N {
        let s = self.d.one(2);
        let mut r = ROUND[self.d.below(7)];
        if t == T::B {
            let u = [self.int(), T::I32][self.d.below(2)];
            let (op, u) = match self.d.below(10) {
                0 | 1 => (Op::Eq, [u, T::B][self.d.below(2)]), 2..=4 => (Op::Lt { s }, u),
                5 => ([Op::Flt, Op::Fle, Op::Feq][self.d.below(3)], FLOATS[self.d.below(3)]),
                6 => { let v = [0; 3].map(|_| self.value(T::B, deep)); return self.mk(Op::Sel, t, &v); }
                k => ([Op::And, Op::Or, Op::Xor][k - 7], T::B),
            };
            let (a, b) = (self.value(u, deep), self.value(u, deep));
            return self.mk(op, t, &[a, b]);
        }
        if t.float() {
            let k = self.d.below(15);
            return match k {
                0..=3 | 12 | 13 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); self.mk([Op::Fadd(r), Op::Fmul(r), Op::Fdiv(if t == T::F64 { Rnd::Near } else { r }), Op::Fmin, Op::Fadd(Rnd::Near), Op::Fmax][k % 10], t, &[a, b]) }
                4 | 5 if t != T::F16 => { let v = [0; 3].map(|_| self.value(t, deep)); self.mk(Op::Fma(r), t, &v) }
                4..=8 => { if k == 7 && t == T::F64 { r = Rnd::Near; } let a = self.value(t, deep); self.mk([Op::Fneg, Op::Fabs, Op::Frnd(r), Op::Fsqrt(r), Op::Fneg][k - 4], t, &[a]) }
                9 => { let o = FLOATS[self.d.below(3)]; if o == t { return self.number(t); } let a = self.value(o, deep); self.mk(Op::Fcvt(r), t, &[a]) }
                10 => { let o = [T::I32, T::I64][self.d.below(2)]; let a = self.value(o, deep); self.mk(Op::I2f { s, r }, t, &[a]) }
                11 => { let a = self.value(T::int_of(t.bits()), deep); let f = self.mk(Op::Bits, t, &[a]); self.plain(f) }
                _ => { let (c, a, b) = (self.value(T::B, deep), self.value(t, deep), self.value(t, deep)); self.mk(Op::Sel, t, &[c, a, b]) }
            };
        }
        match self.d.below(30) {
            0..=4 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); self.add(a, b) }
            5 | 6 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); self.mul(a, b) }
            7 | 8 => { let (a, b) = (self.upto(t, 63, deep), self.upto(t, 63, deep)); let p = self.mul(a, b); let c = self.upto(t, 63, deep); if t.bits() > 8 { self.add(p, c) } else { p } }
            9 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); self.mk(Op::Sub(X::Wraps), t, &[a, b]) }
            10..=12 => {
                let a = self.value(t, deep);
                let b = if self.d.one(2) { let v = [1, 2, 3, 5, 7, 8, 10, 16, 100, 127][self.d.below(10)]; self.k(t, v) } else { let m = if self.d.one(2) { t.mask() >> 1 } else { 15 }; let v = self.upto(t, m, deep); let one = self.k(t, 1); self.most(Op::Or, t, &[v, one], self.top(v) | 1) };
                let hi = if s { u64::MAX } else { self.top(a) };
                if self.d.one(2) { self.most(Op::Div { s }, t, &[a, b], hi) } else { self.most(Op::Rem { s }, t, &[a, b], if s { u64::MAX } else { hi.min(self.top(b) - 1) }) }
            }
            13..=15 => {
                let (a, b) = (self.value(t, deep), self.upto(t, t.bits() as u64 - 1, deep));
                match self.d.below(3) { 0 => self.mk(Op::Shl, t, &[a, b]), k => self.most(Op::Shr { s: k == 1 }, t, &[a, b], if k == 1 { u64::MAX } else { self.top(a) }) }
            }
            16..=18 => { let k = self.d.below(3); let (a, b) = (self.value(t, deep), self.value(t, deep)); self.mk([Op::And, Op::Or, Op::Xor][k], t, &[a, b]) }
            19 | 20 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); let op = if self.d.one(2) { Op::Min { s } } else { Op::Max { s } }; self.mk(op, t, &[a, b]) }
            21 => { let (c, a, b) = (self.value(T::B, deep), self.value(t, deep), self.value(t, deep)); self.most(Op::Sel, t, &[c, a, b], self.top(a).max(self.top(b))) }
            22 | 23 if t.bits() > 8 => {
                let from: Vec<T> = [T::B, T::I8, T::I16, T::I32].into_iter().filter(|f| f.bits() < t.bits()).collect();
                let f = from[self.d.below(from.len())];
                let a = self.value(f, deep);
                if s { self.mk(Op::Sext, t, &[a]) } else { self.most(Op::Zext, t, &[a], self.top(a)) }
            }
            22..=24 if t != T::I64 => { let a = self.value(T::I64, deep); self.mk(Op::Trunc, t, &[a]) }
            22..=24 => { let (a, b) = (self.value(T::I32, deep), self.value(T::I32, deep)); self.mk(Op::Pack, t, &[a, b]) }
            25 => { let op = [Op::Popc, Op::Clz, Op::Brev][self.d.below(3)]; let a = self.value(t, deep); self.mk(op, t, &[a]) }
            26 => { let (a, b) = (self.value(t, deep), self.value(t, deep)); self.mk(Op::MulHi { s }, t, &[a, b]) }
            27 if matches!(t, T::I32 | T::I64) => {
                let f = FLOATS[self.d.below(3)];
                let a = self.value(f, deep);
                let (lo, hi) = if f == T::F16 { (if s { 0xd640 } else { 0 }, 0x5640) } else if f == T::F32 { (if s { -1000f32 } else { 0.0 }.to_bits() as u64, 1000f32.to_bits() as u64) } else { (if s { -1000f64 } else { 0.0 }.to_bits(), 1000f64.to_bits()) };
                let (lo, hi) = (self.k(f, lo), self.k(f, hi));
                let a = self.mk(Op::Fmax, f, &[a, lo]);
                let a = self.mk(Op::Fmin, f, &[a, hi]);
                self.most(Op::F2i { s, r }, t, &[a], if s { u64::MAX } else { 1000 })
            }
            27 | 28 if !matches!(t, T::I8) => { let f = match t { T::I16 => T::F16, T::I32 => T::F32, _ => T::F64 }; let a = self.value(f, deep); let a = self.plain(a); self.mk(Op::Bits, t, &[a]) }
            _ => if t == T::I32 { let r = [Sr::Tid(0), Sr::Ctaid(0), Sr::Ntid(1), Sr::Nctaid(0), Sr::Lane, Sr::Warp, Sr::LtMask][self.d.below(7)]; self.mk(Op::Sreg(r), t, &[]) } else { self.number(t) },
        }
    }
    /// The place of element `0 ..= m` of eight bytes behind `base`, written in one of the usual ways.
    fn place(&mut self, base: N, m: u64) -> N {
        // Half of the elements are reached through a distance that is a number.
        let (m, far) = if m > 7 && self.d.one(2) { (m / 2, (m + 1) / 2 - self.d.next() % 4) } else { (m, 0) };
        let eight = |s: &mut Maker, i: N| { let t = s.g.ty(i); if s.d.one(2) { let k = s.k(t, 3); let hi = s.top(i) << 3; s.most(Op::Shl, t, &[i, k], hi) } else { let k = s.k(t, 8); s.mul(i, k) } };
        let i = if self.d.one(2) { let i = self.upto(T::I64, m, 2); eight(self, i) } else {
            let i = self.upto(T::I32, m, 2);
            if self.d.one(2) { let z = self.most(Op::Zext, T::I64, &[i], self.top(i)); eight(self, z) } else { let p = eight(self, i); self.most(Op::Zext, T::I64, &[p], self.top(p)) }
        };
        let far = self.k(T::I64, far * 8);
        if self.d.one(2) { let a = self.add(base, i); self.add(a, far) } else { let i = self.add(i, far); self.add(base, i) }
    }
    fn base(&mut self, k: u32) -> N { self.most(Op::Arg(k), T::I64, &[], 1 << 48) }
    /// Where the bytes of this lane begin, in the memory of all or in that of the group.
    fn own(&mut self, sp: Sp) -> N {
        let (base, row, n) = if sp == Sp::Global { (self.base(OUT), OWN, self.lane) } else { (self.most(Op::Sym(0), T::I64, &[], 1 << 20), ROW, self.tid) };
        let row = self.k(T::I64, row);
        let x = self.mul(n, row);
        self.add(base, x)
    }
    fn effects(&mut self, b: B, n: usize) {
        for _ in 0..self.d.below(n + 1) {
            let t = self.ty();
            let t = if t == T::B { T::I8 } else { t };
            if self.more && self.d.one(4) { self.in_frame(b, t); continue; }
            let k = self.d.below(if self.even { 14 } else { 11 });
            let n = match k {
                0..=2 => { let x = self.base(READ); let a = self.place(x, 511); let v = self.act(b, Op::Load { sp: Sp::Global, r: R[0] }, t, &[a]); self.plain(v) }
                3 | 4 => {
                    let (x, t) = (self.base(SMALL), self.int());
                    let a = self.place(x, 511);
                    let v = self.act(b, Op::Load { sp: Sp::Global, r: R[1] }, t, &[a]);
                    if self.d.one(2) { self.g.rng[v as usize].1 = TOP; }
                    self.keep(v, TOP)
                }
                5..=9 => {
                    let sp = if k < 8 { Sp::Global } else { Sp::Shared };
                    let (o, r) = (self.own(sp), R[2]);
                    let a = self.place(o, if sp == Sp::Global { 31 } else { 7 });
                    if self.d.one(2) { let v = self.act(b, Op::Load { sp, r }, t, &[a]); self.plain(v) } else { let v = self.value(t, 3); let v = self.plain(v); self.act(b, Op::Store { sp, r }, T::None, &[a, v]); continue; }
                }
                10 => {
                    let k = self.d.below(16);
                    let (x, far) = (self.base(SUMS), self.k(T::I64, 8 * k as u64));
                    let a = self.add(x, far);
                    let t = if k < 8 { T::I32 } else { T::I64 };
                    let v = self.value(t, 2);
                    self.act(b, Op::Atom { sp: Sp::Global, op: [At::Add, At::Min, At::Max, At::SMin, At::SMax, At::And, At::Or, At::Xor][k % 8] }, T::None, &[a, v]);
                    continue;
                }
                11 => {
                    // All write their own; then each reads what another one wrote, and nobody writes until all have.
                    self.act(b, Op::Meet { warp: false }, T::None, &[]);
                    let (t7, k) = (self.k(T::I32, 127), self.d.below(128) as u64);
                    let k = self.k(T::I32, k);
                    let s = self.most(Op::Sreg(Sr::Tid(0)), T::I32, &[], 31);
                    let s = self.mk(Op::Xor, T::I32, &[s, k]);
                    let s = self.most(Op::And, T::I32, &[s, t7], 127);
                    let z = self.most(Op::Zext, T::I64, &[s], 127);
                    let (row, x) = (self.k(T::I64, ROW), self.most(Op::Sym(0), T::I64, &[], 1 << 20));
                    let y = self.mul(z, row);
                    let y = self.add(x, y);
                    let a = self.place(y, 7);
                    let v = self.act(b, Op::Load { sp: Sp::Shared, r: R[2] }, t, &[a]);
                    self.act(b, Op::Meet { warp: false }, T::None, &[]);
                    self.plain(v)
                }
                12 => { let c = self.value(T::B, 3); self.act(b, Op::Ballot, T::I32, &[c]) }
                _ => { let v = self.value(T::I32, 3); let l = self.upto(T::I32, 31, 2); self.act(b, Op::Shuffle, T::I32, &[v, l]) }
            };
            self.all.push(n);
        }
    }
    fn params(&mut self, b: B, n: usize) { for _ in 0..self.d.below(n + 1) { let t = self.ty(); let p = self.g.param(b, t); let p = self.keep(p, u64::MAX); self.all.push(p); } }
    fn edge(&mut self, to: B, first: &[N]) -> Edge {
        let ts: Vec<T> = self.g.b[to].p.iter().skip(first.len()).map(|p| self.g.ty(*p)).collect();
        let mut a = first.to_vec();
        for t in ts { let v = self.value(t, 2); a.push(v); }
        Edge { to, a }
    }
    fn small(&mut self, m: u64) -> N { let t = if self.d.one(2) { T::I32 } else { T::I64 }; let v = self.upto(t, m, 2); let one = self.k(t, 1); self.add(v, one) }
    /// Reads or writes the array of the lane.
    fn in_frame(&mut self, b: B, t: T) {
        let o = self.most(Op::Frame(0), T::I64, &[], 1 << 22);
        let a = self.place(o, FRAME / 8 - 1);
        if self.d.one(2) { let v = self.act(b, Op::Load { sp: Sp::Private, r: R[4] }, t, &[a]); let v = self.plain(v); self.all.push(v); } else { let v = self.value(t, 3); let v = self.plain(v); self.act(b, Op::Store { sp: Sp::Private, r: R[4] }, T::None, &[a, v]); }
    }
    /// Element `i` of what is only read, or `other` if there is none with that number; and the block behind.
    fn tested(&mut self, b: B, t: T, i: N, other: N) -> (B, N) {
        let (ti, most) = (self.g.ty(i), [7, 100, 255, 512][self.d.below(4)]);
        let end = self.k(ti, most);
        let c = self.mk(Op::Lt { s: false }, T::B, &[i, end]);
        let (x, j) = (self.g.block(), self.g.block());
        // Mostly the other way has a block of its own.
        let left = Edge { to: j, a: vec![other] };
        let left = if self.d.one(4) { left } else { let y = self.g.block(); self.g.b[y].t = Term::Jump(left); Edge { to: y, a: vec![] } };
        self.g.b[b].t = Term::Br(c, Edge { to: x, a: vec![] }, left);
        let i = self.most(Op::Within(0, most - 1), ti, &[i], most - 1);
        let i = if ti == T::I64 { i } else { self.most(Op::Zext, T::I64, &[i], most - 1) };
        let (eight, base) = (self.k(T::I64, 8), self.base(READ));
        let i = self.mul(i, eight);
        let a = self.add(base, i);
        let v = self.act(x, Op::Load { sp: Sp::Global, r: R[0] }, t, &[a]);
        let p = self.g.param(j, t);
        self.keep(p, u64::MAX);
        self.g.b[x].t = Term::Jump(Edge { to: j, a: vec![v] });
        (j, self.plain(p))
    }
    /// Many tested loads in a row, whose values go into a few totals.
    fn row(&mut self, mut b: B) -> B {
        let (t, ti) = ([T::F32, T::I32, T::F64][self.d.below(3)], [T::I32, T::I64][self.d.below(2)]);
        let mut sums: Vec<N> = (0..1 + self.d.below(4)).map(|_| self.value(t, 2)).collect();
        let (from, step) = (self.value(ti, 2), [1, 3, 64][self.d.below(3)]);
        let from = if self.d.one(4) { from } else { let m = self.k(ti, 255); self.most(Op::And, ti, &[from, m], 255) };
        for k in 0..1 + self.d.below(24) as u64 {
            let far = self.k(ti, k * step);
            let i = self.mk(Op::Add(X::Wraps), ti, &[from, far]);
            let other = if self.d.one(5) { self.value(t, 1) } else { self.k(t, 0) };
            let (j, v) = self.tested(b, t, i, other);
            b = j;
            let n = k as usize % sums.len();
            sums[n] = if t == T::F32 && self.d.one(2) { let w = self.value(t, 1); self.mk(Op::Fma(Rnd::Near), t, &[v, w, sums[n]]) } else if t.float() { self.mk(Op::Fadd(Rnd::Near), t, &[sums[n], v]) } else { self.mk(Op::Add(X::Wraps), t, &[sums[n], v]) };
        }
        self.all.extend(sums);
        b
    }
    /// A loop of a few passes, known in number, each of which adds to the same places.
    fn few(&mut self, b: B) -> B {
        let (was, even) = (self.all.len(), self.even);
        self.even = false;
        let (t, count) = ([T::I32, T::I64][self.d.below(2)], [2, 3, 4, 8, 16][self.d.below(5)]);
        let kinds: Vec<(Sp, u32, N, T)> = (0..1 + self.d.below(3)).map(|_| {
            let sp = [Sp::Global, Sp::Private, Sp::Shared][self.d.below(3)];
            let o = if sp == Sp::Private { self.most(Op::Frame(0), T::I64, &[], 1 << 22) } else { self.own(sp) };
            let a = self.place(o, if sp == Sp::Global { 31 } else { 7 });
            (sp, if sp == Sp::Private { R[4] } else { R[2] }, a, [T::I32, T::F32, T::I64][self.d.below(3)])
        }).collect();
        let h = self.g.block();
        let i = self.g.param(h, t);
        self.keep(i, count - 1);
        if self.d.one(2) { self.g.rng[i as usize].1 = count - 1; }
        self.all.push(i);
        let zero = self.k(t, 0);
        self.g.b[b].t = Term::Jump(Edge { to: h, a: vec![zero] });
        let mut b = h;
        for _ in 0..1 + self.d.below(3) {
            let (sp, r, a, u) = kinds[self.d.below(kinds.len())];
            let old = self.act(b, Op::Load { sp, r }, u, &[a]);
            let old = self.plain(old);
            let v = if self.d.one(2) { let i = self.upto(T::I32, 1023, 2); let z = self.k(u, 0); let (j, v) = self.tested(b, u, i, z); b = j; v } else { self.value(u, 2) };
            let v = if u.float() { self.mk(Op::Fadd(Rnd::Near), u, &[old, v]) } else { self.mk(Op::Add(X::Wraps), u, &[old, v]) };
            let v = self.plain(v);
            self.act(b, Op::Store { sp, r }, T::None, &[a, v]);
            self.all.push(v);
            if self.d.one(3) { self.effects(b, 2); }
        }
        if self.d.one(4) { b = self.row(b); }
        let (one, end) = (self.k(t, 1), self.k(t, count));
        let next = self.most(Op::Add(X::U), t, &[i, one], count);
        let c = self.mk(Op::Lt { s: false }, T::B, &[next, end]);
        let out = self.g.block();
        self.g.b[b].t = Term::Br(c, Edge { to: h, a: vec![next] }, Edge { to: out, a: vec![] });
        // Half of what a pass computed is asked for behind the loop: the last pass leads there.
        if self.d.one(2) { self.all.truncate(was); } else { self.all.retain(|n| *n != i); }
        self.even = even;
        out
    }
    /// Begins a loop of `count` passes behind `b`; and the block of its text.
    fn turn(&mut self, b: B, count: u64) -> (Turn, B) {
        let t = [T::I32, T::I64][self.d.below(2)];
        let (h, zero, before) = (self.g.block(), self.k(t, 0), self.d.one(2));
        let i = self.g.param(h, t);
        let most = if before { count } else { count - 1 };
        self.keep(i, most);
        if self.d.one(2) { self.g.rng[i as usize].1 = most; }
        self.g.b[b].t = Term::Jump(Edge { to: h, a: vec![zero] });
        let out = self.g.block();
        let mut from = h;
        if before {
            let end = self.k(t, count);
            let c = self.mk(Op::Lt { s: false }, T::B, &[i, end]);
            from = self.g.block();
            self.g.b[h].t = Term::Br(c, Edge { to: from, a: vec![] }, Edge { to: out, a: vec![] });
        }
        (Turn { h, out, i, count, before }, from)
    }
    /// Ends it behind `b`.
    fn turned(&mut self, l: Turn, b: B) -> B {
        let t = self.g.ty(l.i);
        let (one, end) = (self.k(t, 1), self.k(t, l.count));
        let next = self.most(Op::Add(X::U), t, &[l.i, one], l.count);
        let back = Edge { to: l.h, a: vec![next] };
        self.g.b[b].t = if l.before { Term::Jump(back) } else { let c = self.mk(Op::Lt { s: false }, T::B, &[next, end]); Term::Br(c, back, Edge { to: l.out, a: vec![] }) };
        l.out
    }
    fn long(&mut self, i: N) -> N { if self.g.ty(i) == T::I64 { i } else { self.most(Op::Zext, T::I64, &[i], self.top(i)) } }
    /// `x * by.0 + y * by.1 + far` in 64 bits.
    fn spot(&mut self, x: N, y: N, by: (u64, u64), far: N) -> N {
        let (x, y) = (self.long(x), self.long(y));
        let (p, q) = (self.k(T::I64, by.0), self.k(T::I64, by.1));
        let (x, y) = (self.mul(x, p), self.mul(y, q));
        let s = if self.d.one(2) { self.add(x, y) } else { self.add(y, x) };
        self.add(s, far)
    }
    /// An array of the lane that holds something before a loop, which then puts numbers at its end and takes them from
    /// there. In some of them the loop reads what stood there before.
    fn piled(&mut self, b: B) -> B {
        let (was, even) = (self.all.len(), self.even);
        self.even = false;
        let t = [T::I32, T::I64, T::I16][self.d.below(3)];
        let w = t.bits() as u64 / 8;
        let around = if self.d.one(2) { Some(1 + self.d.next() % 3) } else { None };
        let (mut b, turn) = match around { Some(n) => { let (l, x) = self.turn(b, n); (x, Some(l)) } None => (b, None) };
        let r = self.g.reg.len() as u32;
        self.g.reg.push(Reg { name: format!("pile{r}"), still: false });
        let o = self.most(Op::Frame(self.g.frame), T::I64, &[], 1 << 22);
        self.g.frame += 256;
        for k in 0..17 { let d = self.k(T::I64, w * k); let a = self.add(o, d); let v = self.value(t, 1); let v = self.plain(v); self.act(b, Op::Store { sp: Sp::Private, r }, T::None, &[a, v]); }
        let fault = self.d.below(8);
        let tp = [T::I32, T::I64][self.d.below(2)];
        let (h, out, count) = (self.g.block(), self.g.block(), if self.d.one(3) { 8 + self.d.next() % 24 } else { 100 + self.d.next() % 300 });
        let (i, p, total) = (self.g.param(h, T::I32), self.g.param(h, tp), self.g.param(h, t));
        self.keep(i, count - 1); self.keep(p, 16); self.keep(total, u64::MAX);
        let (zero, first, begun) = (self.k(T::I32, 0), self.k(tp, (fault == 0) as u64), self.k(t, 0));
        self.g.b[b].t = Term::Jump(Edge { to: h, a: vec![zero, first, begun] });
        let j = self.g.block();
        let (q, sum) = (self.g.param(j, tp), self.g.param(j, t));
        self.keep(q, 16); self.keep(sum, u64::MAX);
        let (one, size) = (self.k(tp, 1), self.k(T::I64, w));
        // Whether this pass puts one there: by bits of a number that nobody knows.
        let bits = self.value(T::I32, 2); let bits = self.plain(bits);
        let most = self.k(T::I32, 31); let by = self.mk(Op::And, T::I32, &[i, most]);
        let bits = self.mk(Op::Shr { s: false }, T::I32, &[bits, by]);
        let bit = self.k(T::I32, 1); let bits = self.mk(Op::And, T::I32, &[bits, bit]);
        let puts = self.mk(Op::Eq, T::B, &[bits, bit]);
        let (put, take, does_put, does_take) = (self.g.block(), self.g.block(), self.g.block(), self.g.block());
        self.g.b[h].t = Term::Br(puts, Edge { to: put, a: vec![] }, Edge { to: take, a: vec![] });
        let most = self.k(tp, 15);
        let room = self.mk(Op::Lt { s: false }, T::B, &[p, most]);
        let same = |to: B| Edge { to, a: vec![p, total] };
        self.g.b[put].t = Term::Br(room, Edge { to: does_put, a: vec![] }, same(j));
        let at = |m: &mut Maker, x: N| { let x = m.long(x); let x = m.mul(x, size); m.add(o, x) };
        let up = self.most(Op::Add(X::U), tp, &[p, one], 16);
        if fault != 1 { let a = at(self, if fault == 2 { up } else { p }); let v = self.value(t, 1); let v = self.plain(v); self.act(does_put, Op::Store { sp: Sp::Private, r }, T::None, &[a, v]); }
        let two = self.most(Op::Add(X::U), tp, &[up, one], 16);
        self.g.b[does_put].t = Term::Jump(Edge { to: j, a: vec![if fault == 3 { two } else { up }, total] });
        let none = self.k(tp, 0);
        let empty = self.mk(Op::Eq, T::B, &[p, none]);
        // Where nothing is left, the loop mostly ends.
        let last = self.g.block();
        let result = self.g.param(last, t);
        self.keep(result, u64::MAX);
        let done = if self.d.one(3) { same(j) } else { Edge { to: last, a: vec![total] } };
        self.g.b[take].t = Term::Br(empty, done, Edge { to: does_take, a: vec![] });
        let down = self.most(Op::Sub(X::U), tp, &[p, one], 15);
        let a = at(self, if fault == 4 { p } else { down });
        let v = self.act(does_take, Op::Load { sp: Sp::Private, r }, t, &[a]);
        let more = self.mk(Op::Add(X::Wraps), t, &[total, v]);
        self.g.b[does_take].t = Term::Jump(Edge { to: j, a: vec![if fault == 5 { p } else { down }, more] });
        let (unit, end) = (self.k(T::I32, 1), self.k(T::I32, count));
        // Mostly nobody knows how often the loop runs: its counter grows by one or by two.
        let two = self.k(T::I32, 2);
        let by = if self.d.one(4) { unit } else { self.most(Op::Sel, T::I32, &[puts, two, unit], 2) };
        let next = self.most(Op::Add(X::U), T::I32, &[i, by], count + 1);
        let again = self.mk(Op::Lt { s: false }, T::B, &[next, end]);
        // Mostly the loop also ends by what it finds, so that nobody knows how often it runs.
        let early = !self.d.one(4);
        let mut end_of = j;
        if early {
            let v = self.value(t, 1); let v = self.plain(v);
            let stops = self.mk(Op::Eq, T::B, &[sum, v]);
            end_of = self.g.block();
            self.g.b[j].t = Term::Br(stops, Edge { to: last, a: vec![sum] }, Edge { to: end_of, a: vec![] });
        }
        self.g.b[end_of].t = Term::Br(again, Edge { to: h, a: vec![next, q, sum] }, Edge { to: last, a: vec![sum] });
        self.g.b[last].t = Term::Jump(Edge { to: out, a: vec![] });
        b = out;
        // What the loop found goes where everybody sees it.
        let place = self.own(Sp::Global);
        self.act(b, Op::Store { sp: Sp::Global, r: R[2] }, T::None, &[place, result]);
        if let Some(l) = turn { b = self.turned(l, b); }
        self.all.truncate(was);
        self.even = even;
        b
    }
    /// An array of the lane that gets its elements from what is read, and loops that read them. Some of them are no
    /// true copies: two passes write one element, another store follows, or the source does not stand still.
    fn copied(&mut self, b: B) -> B {
        let (was, even) = (self.all.len(), self.even);
        self.even = false;
        let around = if self.d.one(2) { Some(1 + self.d.next() % 3) } else { None };
        let (mut b, turn) = match around { Some(n) => { let (l, x) = self.turn(b, n); (x, Some(l)) } None => (b, None) };
        let t = [T::F16, T::F32, T::I32, T::I64, T::I8][self.d.below(5)];
        let w = t.mask().count_ones() as u64 / 8;
        let (m, n) = [(4, 8), (8, 8), (3, 5), (1, 16), (16, 16), (2, 3)][self.d.below(6)];
        let by = (if self.d.one(7) { (n - 1) * w } else { n * w }, w);
        let r = self.g.reg.len() as u32;
        self.g.reg.push(Reg { name: format!("copy{r}"), still: false });
        let o = self.most(Op::Frame(self.g.frame), T::I64, &[], 1 << 22);
        self.g.frame += 2048;
        // The filling, the loop over the greater steps outside or inside.
        let turned = self.d.one(3);
        let (l1, x) = self.turn(b, if turned { n } else { m });
        let (l2, mut x) = self.turn(x, if turned { m } else { n });
        let (i, j) = if turned { (l2.i, l1.i) } else { (l1.i, l2.i) };
        let far = match &turn { Some(l) if self.d.one(2) => { let y = self.long(l.i); let k = self.k(T::I64, 40); self.mul(y, k) } _ => { let v = self.value(T::I32, 2); let v = self.upto_of(v, 63); self.long(v) } };
        let s = [(1, 16), (16, 1), (8, 2), (1, 1)][self.d.below(4)];
        let e = self.spot(i, j, s, far);
        let v = if self.d.one(8) {
            let o = self.own(Sp::Global);
            let (k, m) = (self.k(T::I64, 8), self.k(T::I64, 31));
            let e = self.most(Op::And, T::I64, &[e, m], 31);
            let e = self.mul(e, k);
            let a = self.add(o, e);
            self.act(x, Op::Load { sp: Sp::Global, r: R[2] }, t, &[a])
        } else if self.d.one(2) { let z = if self.d.one(4) { self.value(t, 1) } else { self.k(t, 0) }; let (y, v) = self.tested(x, t, e, z); x = y; v } else {
            let (o, k, m) = (self.base(READ), self.k(T::I64, 8), self.k(T::I64, 511));
            let e = self.most(Op::And, T::I64, &[e, m], 511);
            let e = self.mul(e, k);
            let a = self.add(o, e);
            self.act(x, Op::Load { sp: Sp::Global, r: R[0] }, t, &[a])
        };
        let a = self.spot(i, j, by, o);
        self.act(x, Op::Store { sp: Sp::Private, r }, T::None, &[a, v]);
        let x = self.turned(l2, x);
        b = self.turned(l1, x);
        if self.d.one(8) { let v = self.value(t, 1); let v = self.plain(v); let k = self.k(T::I64, w * (self.d.0 % (m * n))); let a = self.add(o, k); self.act(b, Op::Store { sp: Sp::Private, r }, T::None, &[a, v]); }
        if self.d.one(3) { self.effects(b, 2); }
        for _ in 0..1 + self.d.below(2) {
            let mut order = vec![m, n];
            if self.d.one(2) { order.insert(self.d.below(3), 2 + self.d.next() % 3); } else { order.push(1); }
            // Which of the loops is which index: one of the first two that has as many passes, or a value.
            let mut open = vec![];
            for k in &order { let (l, x) = self.turn(b, *k); b = x; open.push(l); }
            let mut index = |s: &mut Maker, most: u64| match open.iter().find(|l| l.count == most) { Some(l) if !s.d.one(4) => l.i, _ => { let v = s.upto(T::I32, most - 1, 2); if s.d.one(2) { s.g.rng[v as usize].1 = s.g.rng[v as usize].1.min(most - 1); } v } };
            let (i, j) = (index(self, m), index(self, n));
            let a = self.spot(i, j, by, o);
            let v = self.act(b, Op::Load { sp: Sp::Private, r }, t, &[a]);
            let v = self.plain(v);
            let (own, k) = (self.own(Sp::Global), self.k(T::I64, 8 * (self.d.0 % 32)));
            let to = self.add(own, k);
            let old = self.act(b, Op::Load { sp: Sp::Global, r: R[2] }, t, &[to]);
            let old = self.plain(old);
            let v = if t.float() { self.mk(Op::Fadd(Rnd::Near), t, &[old, v]) } else { let k = self.k(t, 3); let old = self.mk(Op::Mul(X::Wraps), t, &[old, k]); self.mk(Op::Add(X::Wraps), t, &[old, v]) };
            let v = self.plain(v);
            self.act(b, Op::Store { sp: Sp::Global, r: R[2] }, T::None, &[to, v]);
            for l in open.into_iter().rev() { b = self.turned(l, b); }
        }
        if let Some(l) = turn { b = self.turned(l, b); }
        self.all.truncate(was);
        self.even = even;
        b
    }
    fn upto_of(&mut self, v: N, most: u64) -> N { let t = self.g.ty(v); let m = self.k(t, most); self.most(Op::And, t, &[v, m], most) }
    /// Text from block `b` on; the block where it ends.
    fn part(&mut self, mut b: B, deep: usize) -> B {
        for _ in 0..1 + self.d.below(3) {
            self.effects(b, 4);
            if self.more && self.d.one(2) { b = if self.d.one(2) { self.row(b) } else { self.few(b) }; }
            let (was, even) = (self.all.len(), self.even);
            match self.d.below(if deep == 0 { 1 } else { 6 }) {
                0 => {}
                1 | 2 => {
                    self.even = false;
                    // Some of the ways know something of a number.
                    let known = if self.d.one(2) { let t = [T::I32, T::I64][self.d.below(2)]; let v = self.value(t, 2); let m = 1 + self.d.next() % 1000; let k = self.k(t, m); Some((v, m, self.mk(Op::Lt { s: false }, T::B, &[v, k]))) } else { None };
                    let c = match known { Some(k) => k.2, None => self.value(T::B, 3) };
                    let was = self.all.len();
                    let (x, y) = (self.g.block(), self.g.block());
                    self.g.b[b].t = Term::Br(c, Edge { to: x, a: vec![] }, Edge { to: y, a: vec![] });
                    if let Some((v, m, _)) = known { let t = self.g.ty(v); let n = self.most(Op::Within(0, m - 1), t, &[v], m - 1); self.all.push(n); }
                    let x2 = if self.d.one(2) { x } else { self.part(x, deep - 1) };
                    let kept = self.all.split_off(was);
                    let y2 = if self.d.one(2) { y } else { self.part(y, deep - 1) };
                    let other = self.all.split_off(was);
                    self.all.extend(&kept);
                    let j = self.g.block();
                    self.params(j, 3);
                    let p = self.all.split_off(was + kept.len());
                    let t = self.edge(j, &[]);
                    self.g.b[x2].t = Term::Jump(t);
                    self.all.truncate(was);
                    self.all.extend(&other);
                    let t = self.edge(j, &[]);
                    self.g.b[y2].t = Term::Jump(t);
                    self.all.truncate(was);
                    self.all.extend(p);
                    b = j;
                }
                k => {
                    // A loop: its count, tested before each pass or behind it, and sometimes another way out.
                    self.even = false;
                    self.loops += 1;
                    let most = if self.loops == 1 && deep == 3 { [3, 15, 31][self.d.below(3)] } else { 3 };
                    let end = if self.d.one(2) { let v = 1 + self.d.next() % (most + 8 * (most > 3) as u64); let t = [T::I32, T::I64][self.d.below(2)]; self.k(t, v) } else { self.small(most) };
                    let (t, hi) = (self.g.ty(end), self.top(end));
                    let was = self.all.len();
                    let h = self.g.block();
                    let i = self.g.param(h, t);
                    self.keep(i, hi);
                    if self.d.one(2) { self.g.rng[i as usize].1 = hi; }
                    self.all.push(i);
                    self.params(h, 3);
                    let p = self.all.split_off(was);
                    let zero = self.k(t, 0);
                    let e = self.edge(h, &[zero]);
                    self.g.b[b].t = Term::Jump(e);
                    self.all.truncate(was);
                    self.all.extend(&p);
                    let before = k < 5;
                    let out = self.g.block();
                    let from = if before {
                        let c = self.mk(Op::Lt { s: false }, T::B, &[i, end]);
                        let x = self.g.block();
                        self.g.b[h].t = Term::Br(c, Edge { to: x, a: vec![] }, Edge { to: out, a: vec![] });
                        x
                    } else { h };
                    let mut e = self.part(from, deep - 1);
                    let one = self.k(t, 1);
                    // Some lanes leave in the middle of a pass or go on with the next one.
                    for _ in 0..self.d.below(3) {
                        let (c, y) = (self.value(T::B, 2), self.g.block());
                        let turn = if before && self.d.one(2) {
                            let next = self.most(Op::Add(X::U), t, &[i, one], hi + 1);
                            let next = self.most(Op::Min { s: false }, t, &[next, end], hi);
                            self.edge(h, &[next])
                        } else { Edge { to: out, a: vec![] } };
                        self.g.b[e].t = Term::Br(c, turn, Edge { to: y, a: vec![] });
                        e = if self.d.one(2) { y } else { self.part(y, deep - 1) };
                    }
                    // The body runs only below the end, or once more where the test stands behind it.
                    let next = self.most(Op::Add(X::U), t, &[i, one], hi + 1);
                    let next = if before { self.most(Op::Min { s: false }, t, &[next, end], hi) } else { next };
                    let mut back = self.edge(h, &[next]);
                    for k in 1..back.a.len() { if self.d.one(3) { back.a[k] = self.g.b[h].p[k]; } }
                    if before && self.d.one(2) { self.g.b[e].t = Term::Jump(back); } else {
                        let mut c = if before { self.value(T::B, 3) } else { self.mk(Op::Lt { s: false }, T::B, &[next, end]) };
                        if !before && self.d.one(2) { let d = self.value(T::B, 2); c = self.mk(Op::And, T::B, &[c, d]); }
                        self.g.b[e].t = Term::Br(c, back, Edge { to: out, a: vec![] });
                    }
                    // What a pass computed is known behind a loop only where no way leads around it.
                    self.all.truncate(was);
                    self.all.extend(p);
                    b = out;
                }
            }
            self.even = even;
            let _ = was;
        }
        b
    }
    fn whole(&mut self) {
        let b = self.g.block();
        let mut id = vec![];
        for (r, m, by) in [(Sr::Tid(0), 31, 1), (Sr::Tid(1), 3, 32), (Sr::Ctaid(0), GROUPS as u64 - 1, 128)] {
            let n = self.most(Op::Sreg(r), T::I32, &[], m);
            self.all.push(n);
            let z = self.most(Op::Zext, T::I64, &[n], m);
            let k = self.k(T::I64, by);
            id.push(self.mul(z, k));
        }
        // Every argument has a node, so that the image knows of each.
        for k in [READ, SMALL, OUT, SUMS] { self.base(k); }
        self.tid = self.add(id[0], id[1]);
        self.lane = self.add(self.tid, id[2]);
        self.all.extend([self.tid, self.lane]);
        for (k, t) in [(32, T::I64), (40, T::I32), (44, T::I32), (48, T::F64), (56, T::I32), (60, T::F32)] { let n = self.mk(Op::Arg(k), t, &[]); self.all.push(n); }
        let (own, zero) = (self.own(Sp::Shared), self.k(T::I64, 0));
        for k in 0..ROW / 8 { let d = self.k(T::I64, 8 * k); let a = self.add(own, d); self.act(b, Op::Store { sp: Sp::Shared, r: R[2] }, T::None, &[a, zero]); }
        if self.more { let o = self.most(Op::Frame(0), T::I64, &[], 1 << 22); for k in 0..FRAME / 8 { let d = self.k(T::I64, 8 * k); let a = self.add(o, d); let v = self.value(T::I64, 1); self.act(b, Op::Store { sp: Sp::Private, r: R[4] }, T::None, &[a, v]); } }
        self.effects(b, 4);
        let b = if self.copies { self.copied(b) } else { b };
        let b = if self.piles { self.piled(b) } else { b };
        let b = if self.rows { (0..2).fold(b, |b, _| self.abreast(b)) } else { b };
        let e = self.part(b, if self.rows { 1 } else { 3 });
        self.effects(e, 4);
        // What is still known stays, so that little of what was computed is without use.
        let own = self.own(Sp::Global);
        for k in 0..32 {
            let v = if k < 24 { let i = self.all.len() - 1 - (k as usize) % self.all.len(); self.all[i] } else { let t = self.ty(); self.value(t, 3) };
            let mut v = self.plain(v);
            if self.g.ty(v) == T::B { v = self.mk(Op::Zext, T::I32, &[v]); }
            let d = self.k(T::I64, 256 + 8 * k);
            let a = self.add(own, d);
            self.act(e, Op::Store { sp: Sp::Global, r: R[2] }, T::None, &[a, v]);
        }
        let from = self.own(Sp::Shared);
        if !self.alone { self.act(e, Op::Meet { warp: false }, T::None, &[]); }
        for k in 0..ROW / 8 {
            let d = self.k(T::I64, 8 * k);
            let a = self.add(from, d);
            let v = self.act(e, Op::Load { sp: Sp::Shared, r: R[2] }, T::I64, &[a]);
            let d = self.k(T::I64, 8 * k);
            let a = self.add(own, d);
            let old = self.act(e, Op::Load { sp: Sp::Global, r: R[2] }, T::I64, &[a]);
            let v = self.mk(Op::Xor, T::I64, &[v, old]);
            self.act(e, Op::Store { sp: Sp::Global, r: R[2] }, T::None, &[a, v]);
        }
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::{text, tidy};
    /// Whatever the graph, it can run, and it does the same when it is tidied.
    #[test]
    fn tidied_graphs_do_the_same() {
        for seed in 0..400 {
            let g = graph(seed);
            let want = expected(&g);
            assert_eq!(text::write(&text::read(&text::write(&g)).expect("a graph")), text::write(&g));
            assert!(expected(&tidy::tidy_all(g)) == want, "seed {seed}");
        }
        for seed in (MORE..MORE + 60).chain(COPIES..COPIES + 60).chain(PILES..PILES + 60) { let g = graph(seed); let want = expected(&g); assert!(expected(&tidy::tidy_all(g)) == want, "seed {seed}"); }
    }
}
