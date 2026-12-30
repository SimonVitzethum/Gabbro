//! GIR: one graph for every machine. A function is a skeleton of blocks that holds only what has an effect;
//! everything that merely computes is a node without a place, shared by all that ask for the same value. A node is
//! simplified when it is made, so no pass has to tidy up after another one: whoever changes something rebuilds the
//! graph through `mk`, and what became constant, equal or unused is gone.
use std::collections::HashMap;

pub type N = u32;
pub type B = usize;
pub const NO: N = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum T { B, I8, I16, I32, I64, F16, F32, F64, /** The result of an effect without one. */ None }
impl T {
    pub fn bits(self) -> u32 { match self { T::B => 1, T::I8 => 8, T::I16 | T::F16 => 16, T::I32 | T::F32 => 32, T::I64 | T::F64 => 64, T::None => 0 } }
    pub fn bytes(self) -> u32 { self.bits().div_ceil(8) }
    pub fn float(self) -> bool { matches!(self, T::F16 | T::F32 | T::F64) }
    pub fn int_of(bits: u32) -> T { match bits { 1 => T::B, 8 => T::I8, 16 => T::I16, 32 => T::I32, _ => T::I64 } }
    pub fn mask(self) -> u64 { if self.bits() == 64 { u64::MAX } else { (1 << self.bits()) - 1 } }
}

/// What the checker showed of an operation: it never leaves its type, read with or without a sign.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum X { Wraps, U, S }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Rnd { Near, Down, Up, Zero }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sp { Global, Shared, Private }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Fn1 { Rcp, Rsq, Sin, Cos, Exp2, Log2 }

/// Numbers of the lane that the machine knows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sr { Tid(u8), Ctaid(u8), Ntid(u8), Nctaid(u8), Lane, Warp, LtMask }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum At { Add, Min, Max, SMin, SMax, And, Or, Xor, Xchg }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Const(u64), Param(u32),
    Add(X), Sub(X), Mul(X), MulHi { s: bool }, Div { s: bool }, Rem { s: bool },
    And, Or, Xor, Shl, Shr { s: bool }, Min { s: bool }, Max { s: bool },
    Eq, Lt { s: bool }, Sel, Zext, Sext, Trunc, Popc, Clz, Brev,
    Fadd(Rnd), Fmul(Rnd), Fdiv(Rnd), Fma(Rnd), Fsqrt(Rnd), Fneg, Fabs, Fmin, Fmax, Feq, Flt, Fle,
    Fcvt(Rnd), F2i { s: bool, r: Rnd }, I2f { s: bool, r: Rnd }, Frnd(Rnd), Bits, Approx(Fn1),
    Sreg(Sr), /** Bytes of the arguments of the kernel from here on. */ Arg(u32), /** The place of a static object. */ Sym(u32), /** A byte of the frame of the lane. */ Frame(u32),
    /** The low and the high word become 64 bits. */ Pack,
    /** The operand where it lies between the two numbers, and nothing otherwise: a fact that holds on a way. */ Within(u64, u64),
    // From here on an effect, which has its place in a block.
    Load { sp: Sp, r: u32 }, Store { sp: Sp, r: u32 }, ALoad { sp: Sp }, AStore { sp: Sp }, Atom { sp: Sp, op: At }, Cas { sp: Sp },
    /** All lanes of a group meet; `warp`: of a subgroup. */ Meet { warp: bool }, Fence { sys: bool },
    /** The lanes of the subgroup for which the operand holds, as bits. */ Ballot,
    /** What another lane of the subgroup holds. */ Shuffle, /** The lanes with the same value. */ Same, Trap,
}
impl Op {
    pub fn effect(&self) -> bool {
        matches!(self, Op::Load { .. } | Op::Store { .. } | Op::ALoad { .. } | Op::AStore { .. } | Op::Atom { .. } | Op::Cas { .. } | Op::Meet { .. } | Op::Fence { .. } | Op::Ballot | Op::Shuffle | Op::Same | Op::Trap)
    }
    /// An effect that is only there for its result.
    pub fn idle(&self) -> bool { matches!(self, Op::Load { .. }) }
    fn commutes(&self) -> bool {
        matches!(self, Op::Add(_) | Op::Mul(_) | Op::MulHi { .. } | Op::And | Op::Or | Op::Xor | Op::Min { .. } | Op::Max { .. } | Op::Eq | Op::Fadd(_) | Op::Fmul(_) | Op::Fma(_) | Op::Feq)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Node { pub op: Op, pub ty: T, pub a: [N; 3] }

#[derive(Clone, Debug, Default)]
pub struct Edge { pub to: B, pub a: Vec<N> }
#[derive(Clone, Debug)]
pub enum Term { Jump(Edge), Br(N, Edge, Edge), Ret }
impl Term {
    pub fn edges(&self) -> Vec<&Edge> { match self { Term::Jump(e) => vec![e], Term::Br(_, a, b) => vec![a, b], Term::Ret => vec![] } }
    pub fn edges_mut(&mut self) -> Vec<&mut Edge> { match self { Term::Jump(e) => vec![e], Term::Br(_, a, b) => vec![a, b], Term::Ret => vec![] } }
}
#[derive(Clone, Debug)]
pub struct Blk { pub p: Vec<N>, pub i: Vec<N>, pub t: Term }

/// A static object: its space, its size, its first bytes.
#[derive(Clone, Debug)]
pub struct Obj { pub name: String, pub sp: Sp, pub size: u32, pub align: u32, pub init: Vec<u8> }

/// What is known of an object that is reached through a pointer.
#[derive(Clone, Debug)]
pub struct Reg { pub name: String, /** Nobody writes it while the kernel runs. */ pub still: bool }

pub struct Gir {
    pub name: String,
    pub n: Vec<Node>,
    pub b: Vec<Blk>,
    /// The least and the greatest value of an integer, read without a sign.
    pub rng: Vec<(u64, u64)>,
    /// Whether a node has a value whatever its operands are; how many of its low bits are surely zero.
    pub total: Vec<bool>, low: Vec<u8>,
    memo: HashMap<Node, N>,
    pub obj: Vec<Obj>,
    pub reg: Vec<Reg>,
    /** A region, the place of the argument that points at its beginning, and how many bytes it has at most. */
    pub extents: Vec<(u32, u32, u64)>,
    pub frame: u32,
    /// Bytes of all arguments.
    pub args: u32,
    pub group: [u32; 3],
}

fn log2(x: u64) -> Option<u32> { x.is_power_of_two().then(|| x.trailing_zeros()) }
fn sx(v: u64, t: T) -> i64 { let k = 64 - t.bits(); ((v << k) as i64) >> k }

impl Gir {
    pub fn new(name: &str) -> Gir {
        Gir { name: name.into(), n: vec![], b: vec![], rng: vec![], total: vec![], low: vec![], memo: HashMap::new(), obj: vec![], reg: vec![], extents: vec![], frame: 0, args: 0, group: [1; 3] }
    }
    pub fn block(&mut self) -> B { self.b.push(Blk { p: vec![], i: vec![], t: Term::Ret }); self.b.len() - 1 }
    pub fn raw(&mut self, nd: Node) -> N { self.n.push(nd); self.rng.push((0, nd.ty.mask())); self.total.push(true); self.low.push(0); self.n.len() as N - 1 }
    pub fn param(&mut self, b: B, ty: T) -> N {
        let k = self.b[b].p.len() as u32;
        let n = self.raw(Node { op: Op::Param(k), ty, a: [b as N, NO, NO] });
        self.b[b].p.push(n);
        n
    }
    pub fn effect(&mut self, b: B, op: Op, ty: T, a: &[N]) -> N {
        let n = self.raw(Node { op, ty, a: pad(a) });
        self.b[b].i.push(n);
        n
    }
    pub fn ty(&self, n: N) -> T { self.n[n as usize].ty }
    pub fn op(&self, n: N) -> Op { self.n[n as usize].op }
    pub fn a(&self, n: N, k: usize) -> N { self.n[n as usize].a[k] }
    pub fn args_of(&self, n: N) -> impl Iterator<Item = N> { let nd = self.n[n as usize]; let p = matches!(nd.op, Op::Param(_)); nd.a.into_iter().filter(move |x| *x != NO && !p) }
    pub fn c(&self, n: N) -> Option<u64> { if let Op::Const(v) = self.op(n) { Some(v) } else { None } }
    pub fn k(&mut self, ty: T, v: u64) -> N { self.put(Node { op: Op::Const(v & ty.mask()), ty, a: [NO; 3] }) }
    pub fn i32(&mut self, v: u32) -> N { self.k(T::I32, v as u64) }
    pub fn i64(&mut self, v: u64) -> N { self.k(T::I64, v) }
    pub fn f(&mut self, ty: T, v: f64) -> N { let b = match ty { T::F64 => v.to_bits(), T::F32 => (v as f32).to_bits() as u64, _ => half_of(v) as u64 }; self.k(ty, b) }
    pub fn fval(&self, n: N) -> Option<f64> { let v = self.c(n)?; Some(match self.ty(n) { T::F64 => f64::from_bits(v), T::F32 => f32::from_bits(v as u32) as f64, _ => unhalf(v as u16) as f64 }) }

    fn put(&mut self, nd: Node) -> N {
        if let Some(&n) = self.memo.get(&nd) { return n; }
        let (r, t, l) = (self.range_of(&nd), self.total_of(&nd), self.low_of(&nd));
        let n = self.raw(nd);
        self.rng[n as usize] = r;
        self.total[n as usize] = t;
        self.low[n as usize] = l;
        self.memo.insert(nd, n);
        n
    }

    /// `none` is the meaning of an operation whose promise is broken, of a division by zero and of a shift past the width.
    fn total_of(&self, nd: &Node) -> bool {
        if matches!(nd.op, Op::Param(_)) { return true; }
        let r = |k: usize| self.rng[nd.a[k] as usize];
        let m = nd.ty.mask() as u128;
        nd.a.iter().all(|a| *a == NO || self.total[*a as usize]) && match nd.op {
            Op::Add(X::U) => r(0).1 as u128 + r(1).1 as u128 <= m,
            Op::Mul(X::U) => r(0).1 as u128 * r(1).1 as u128 <= m,
            Op::Sub(X::U) => r(0).0 >= r(1).1,
            Op::Add(X::S) => r(0).1 as u128 + r(1).1 as u128 <= m >> 1,
            Op::Mul(X::S) => r(0).1 as u128 * r(1).1 as u128 <= m >> 1,
            Op::Sub(X::S) => r(0).1.max(r(1).1) as u128 <= m >> 1,
            Op::Div { .. } | Op::Rem { .. } => r(1).0 > 0,
            Op::Shl | Op::Shr { .. } => r(1).1 < nd.ty.bits() as u64,
            Op::Within(lo, hi) => r(0).0 >= lo && r(0).1 <= hi,
            _ => true,
        }
    }
    fn low_of(&self, nd: &Node) -> u8 {
        let l = |k: usize| self.low[nd.a[k] as usize] as u32;
        let v = match nd.op {
            Op::Const(0) => 64,
            Op::Const(v) => v.trailing_zeros(),
            Op::Shl => self.c(nd.a[1]).map_or(l(0), |k| k.min(64) as u32 + l(0)),
            Op::Shr { .. } => self.c(nd.a[1]).map_or(0, |k| l(0).saturating_sub(k.min(64) as u32)),
            Op::Mul(_) => l(0) + l(1),
            Op::Add(_) | Op::Sub(_) | Op::Or | Op::Xor => l(0).min(l(1)),
            Op::And => l(0).max(l(1)),
            Op::Sel => l(1).min(l(2)),
            Op::Zext | Op::Sext | Op::Trunc | Op::Within(..) => l(0),
            _ => 0,
        };
        v.min(64) as u8
    }

    fn range_of(&self, nd: &Node) -> (u64, u64) {
        let full = (0, nd.ty.mask());
        if nd.ty.float() || nd.ty == T::None { return full; }
        let r = |k: usize| self.rng[nd.a[k] as usize];
        let fit = |lo: u128, hi: u128| if hi <= full.1 as u128 { (lo as u64, hi as u64) } else { full };
        // An operation that stays inside its type has the part of the range that does.
        let cut = |x: X, lo: u128, hi: u128| if x == X::U { (lo.min(full.1 as u128) as u64, hi.min(full.1 as u128) as u64) } else { fit(lo, hi) };
        match nd.op {
            Op::Const(v) => (v, v),
            Op::Add(x) => cut(x, r(0).0 as u128 + r(1).0 as u128, r(0).1 as u128 + r(1).1 as u128),
            Op::Mul(x) => cut(x, r(0).0 as u128 * r(1).0 as u128, r(0).1 as u128 * r(1).1 as u128),
            Op::Sub(x) => if x == X::U || r(0).0 >= r(1).1 { (r(0).0.saturating_sub(r(1).1), r(0).1.saturating_sub(r(1).0)) } else { full },
            Op::Div { s: false } => (r(0).0 / r(1).1.max(1), r(0).1 / r(1).0.max(1)),
            Op::Rem { s: false } => (0, r(0).1.min(r(1).1.saturating_sub(1))),
            Op::And => (0, r(0).1.min(r(1).1)),
            Op::Or | Op::Xor => { let m = r(0).1 | r(1).1; (0, if m == 0 { 0 } else { u64::MAX >> m.leading_zeros() }) }
            // A count past the width has no value.
            Op::Shl => { let k = r(1).1.min(nd.ty.bits() as u64 - 1); if r(1).0 <= k { fit((r(0).0 as u128) << r(1).0, (r(0).1 as u128) << k) } else { full } }
            Op::Shr { s } => { let k = r(1).1.min(nd.ty.bits() as u64 - 1); if (!s || r(0).1 <= full.1 >> 1) && r(1).0 <= k { (r(0).0 >> k, r(0).1 >> r(1).0) } else { full } }
            Op::Within(lo, hi) => (r(0).0.max(lo), r(0).1.min(hi)),
            Op::Min { s } => if !s || r(0).1.max(r(1).1) <= full.1 >> 1 { (r(0).0.min(r(1).0), r(0).1.min(r(1).1)) } else { full },
            Op::Max { s } => if !s || r(0).1.max(r(1).1) <= full.1 >> 1 { (r(0).0.max(r(1).0), r(0).1.max(r(1).1)) } else { full },
            Op::Sel => (r(1).0.min(r(2).0), r(1).1.max(r(2).1)),
            Op::Zext => r(0),
            Op::Sext => if r(0).1 <= self.ty(nd.a[0]).mask() >> 1 { r(0) } else { full },
            Op::Trunc => if r(0).1 <= full.1 { r(0) } else { full },
            Op::Popc | Op::Clz => (0, 64),
            Op::Pack => if r(1).1 == 0 { r(0) } else { full },
            Op::Sreg(Sr::Tid(k)) => (0, self.group[k as usize] as u64 - 1),
            Op::Sreg(Sr::Ntid(_)) => (1, 1024),
            Op::Sreg(Sr::Ctaid(_)) => (0, (1 << 31) - 2),
            Op::Sreg(Sr::Nctaid(_)) => (1, (1 << 31) - 1),
            Op::Sreg(Sr::Lane) => (0, 31),
            Op::Sreg(Sr::Warp) => (0, 31),
            _ => full,
        }
    }

    pub fn add(&mut self, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Add(X::Wraps), t, &[a, b]) }
    pub fn addx(&mut self, x: X, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Add(x), t, &[a, b]) }
    pub fn sub(&mut self, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Sub(X::Wraps), t, &[a, b]) }
    pub fn mul(&mut self, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Mul(X::Wraps), t, &[a, b]) }
    pub fn mulx(&mut self, x: X, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Mul(x), t, &[a, b]) }
    pub fn not(&mut self, a: N) -> N { let t = self.ty(a); let m = self.k(t, u64::MAX); self.mk(Op::Xor, t, &[a, m]) }
    pub fn lt(&mut self, s: bool, a: N, b: N) -> N { self.mk(Op::Lt { s }, T::B, &[a, b]) }
    pub fn eq(&mut self, a: N, b: N) -> N { self.mk(Op::Eq, T::B, &[a, b]) }
    pub fn sel(&mut self, c: N, a: N, b: N) -> N { let t = self.ty(a); self.mk(Op::Sel, t, &[c, a, b]) }
    pub fn shl(&mut self, a: N, k: u32) -> N { let t = self.ty(a); let k = self.i32(k); self.mk(Op::Shl, t, &[a, k]) }
    pub fn shr(&mut self, a: N, k: u32) -> N { let t = self.ty(a); let k = self.i32(k); self.mk(Op::Shr { s: false }, t, &[a, k]) }
    pub fn zext(&mut self, a: N, t: T) -> N { if self.ty(a) == t { a } else { self.mk(Op::Zext, t, &[a]) } }
    pub fn sext(&mut self, a: N, t: T) -> N { if self.ty(a) == t { a } else { self.mk(Op::Sext, t, &[a]) } }
    pub fn trunc(&mut self, a: N, t: T) -> N { if self.ty(a) == t { a } else { self.mk(Op::Trunc, t, &[a]) } }
    pub fn bits(&mut self, a: N, t: T) -> N { if self.ty(a) == t { a } else { self.mk(Op::Bits, t, &[a]) } }

    /// The node of a computation, after everything that is simpler.
    pub fn mk(&mut self, op: Op, ty: T, a: &[N]) -> N {
        debug_assert!(!op.effect(), "{op:?}");
        let mut a = pad(a);
        if op.commutes() && (self.c(a[0]).is_some() && self.c(a[1]).is_none() || self.c(a[0]).is_some() == self.c(a[1]).is_some() && a[0] > a[1]) { a.swap(0, 1); }
        if let Some(r) = self.simplify(op, ty, a) { return r; }
        let n = self.put(Node { op, ty, a });
        // One value is a number like any other.
        let (lo, hi) = self.rng[n as usize];
        if lo == hi && !ty.float() && ty != T::None && !matches!(op, Op::Const(_)) { return self.k(ty, lo); }
        n
    }

    fn narrow(&mut self, n: N) -> Option<N> {
        // The same value in 32 bits, where that costs nothing.
        if self.ty(n) != T::I64 || self.rng[n as usize].1 > u32::MAX as u64 { return None; }
        match self.op(n) {
            Op::Zext => { let a = self.a(n, 0); Some(self.zext(a, T::I32)) }
            Op::Const(v) => Some(self.i32(v as u32)),
            _ => Some(self.mk(Op::Trunc, T::I32, &[n])),
        }
    }

    fn simplify(&mut self, op: Op, ty: T, a: [N; 3]) -> Option<N> {
        let ca = if a[0] != NO { self.c(a[0]) } else { None };
        let cb = if a[1] != NO { self.c(a[1]) } else { None };
        let m = ty.mask();
        let at = if a[0] != NO { self.ty(a[0]) } else { ty };
        if at.float() || ty.float() { return self.simplify_float(op, ty, a); }
        let (ra, rb) = (if a[0] != NO { self.rng[a[0] as usize] } else { (0, 0) }, if a[1] != NO { self.rng[a[1] as usize] } else { (0, 0) });
        // Numbers.
        if let (Some(x), Some(y)) = (ca, cb) {
            let v = match op {
                Op::Add(_) => Some(x.wrapping_add(y)), Op::Sub(_) => Some(x.wrapping_sub(y)), Op::Mul(_) => Some(x.wrapping_mul(y)),
                Op::MulHi { s: false } => Some(((x as u128 * y as u128) >> ty.bits()) as u64),
                Op::MulHi { s: true } => Some(((sx(x, ty) as i128 * sx(y, ty) as i128) >> ty.bits()) as u64),
                Op::Div { s: false } if y != 0 => Some(x / y), Op::Rem { s: false } if y != 0 => Some(x % y),
                Op::Div { s: true } if y != 0 => Some(sx(x, ty).wrapping_div(sx(y, ty)) as u64), Op::Rem { s: true } if y != 0 => Some(sx(x, ty).wrapping_rem(sx(y, ty)) as u64),
                Op::And => Some(x & y), Op::Or => Some(x | y), Op::Xor => Some(x ^ y),
                Op::Shl if y < ty.bits() as u64 => Some(x << y), Op::Shr { s: false } if y < ty.bits() as u64 => Some(x >> y),
                Op::Shr { s: true } if y < ty.bits() as u64 => Some((sx(x, ty) >> y) as u64),
                Op::Eq => Some((x == y) as u64), Op::Lt { s: false } => Some((x < y) as u64), Op::Lt { s: true } => Some((sx(x, at) < sx(y, at)) as u64),
                Op::Min { s } => Some(if if s { sx(x, ty) < sx(y, ty) } else { x < y } { x } else { y }), Op::Max { s } => Some(if if s { sx(x, ty) > sx(y, ty) } else { x > y } { x } else { y }),
                Op::Pack => Some(x | y << 32),
                _ => None,
            };
            if let Some(v) = v { return Some(self.k(ty, v)); }
        }
        if let (Some(x), true) = (ca, a[1] == NO) {
            let v = match op {
                Op::Zext | Op::Trunc | Op::Bits => Some(x), Op::Sext => Some(sx(x, at) as u64), Op::Popc => Some(x.count_ones() as u64),
                Op::Clz => Some(x.leading_zeros() as u64 - (64 - at.bits() as u64)), Op::Brev => Some(x.reverse_bits() >> (64 - at.bits())),
                _ => None,
            };
            if let Some(v) = v { return Some(self.k(ty, v)); }
        }
        // Whatever fits is computed in 32 bits.
        if ty == T::I64 && matches!(op, Op::Add(_) | Op::Mul(_) | Op::Sub(_) | Op::Div { .. } | Op::Rem { .. } | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Shr { .. } | Op::Min { .. } | Op::Max { .. }) {
            let r = self.range_of(&Node { op, ty, a });
            let small = u32::MAX as u64;
            if ra.1 <= small && rb.1 <= small && r.1 <= small && !matches!(op, Op::Sub(X::Wraps | X::S) if ra.0 < rb.1) && !matches!(op, Op::Shl | Op::Shr { .. } if rb.1 > 31) {
                let (x, y) = (self.narrow(a[0]).unwrap(), if self.ty(a[1]) == T::I32 { a[1] } else { self.narrow(a[1]).unwrap() });
                let op = match op {
                    Op::Div { .. } => Op::Div { s: false }, Op::Rem { .. } => Op::Rem { s: false }, Op::Shr { .. } => Op::Shr { s: false }, Op::Min { .. } => Op::Min { s: false }, Op::Max { .. } => Op::Max { s: false },
                    Op::Add(_) => Op::Add(X::U), Op::Mul(_) => Op::Mul(X::U), Op::Sub(_) => Op::Sub(X::U), o => o,
                };
                let v = self.mk(op, T::I32, &[x, y]);
                self.tighten(v, r);
                return Some(self.zext(v, T::I64));
            }
        }
        if at == T::I64 && matches!(op, Op::Eq | Op::Lt { .. }) && ra.1 <= u32::MAX as u64 && rb.1 <= u32::MAX as u64 {
            let (x, y) = (self.narrow(a[0]).unwrap(), self.narrow(a[1]).unwrap());
            return Some(self.mk(if op == Op::Eq { op } else { Op::Lt { s: false } }, T::B, &[x, y]));
        }
        match op {
            Op::Add(x) => {
                if cb == Some(0) { return Some(a[0]); }
                if let Some(k) = cb {
                    // Numbers go outwards: `(p + 4) + 8`.
                    if let (Op::Add(x2), Some(k2)) = (self.op(a[0]), self.c_of(a[0], 1)) {
                        let (p, s) = (self.a(a[0], 0), self.k(ty, k.wrapping_add(k2)));
                        let e = if x == x2 && (x != X::S || sx(k, ty) >= 0 && sx(k2, ty) >= 0 && sx(k.wrapping_add(k2), ty) >= 0) && (x != X::U || k.checked_add(k2).is_some_and(|v| v <= m)) { x } else { X::Wraps };
                        return Some(self.mk(Op::Add(e), ty, &[p, s]));
                    }
                    if let (Op::Sub(_), Some(k2)) = (self.op(a[0]), self.c_of(a[0], 1)) {
                        let p = self.a(a[0], 0);
                        let s = self.k(ty, k.wrapping_sub(k2));
                        return Some(self.mk(Op::Add(X::Wraps), ty, &[p, s]));
                    }
                } else {
                    for (p, q) in [(a[0], a[1]), (a[1], a[0])] {
                        if let (Op::Add(x2), Some(_)) = (self.op(p), self.c_of(p, 1)) {
                            let (v, k) = (self.a(p, 0), self.a(p, 1));
                            let e = if x == x2 && x == X::U { X::U } else { X::Wraps };
                            let s = self.mk(Op::Add(e), ty, &[v, q]);
                            return Some(self.mk(Op::Add(e), ty, &[s, k]));
                        }
                        // `(a - b) + b`
                        if matches!(self.op(p), Op::Sub(_)) && self.a(p, 1) == q { return Some(self.a(p, 0)); }
                    }
                }
            }
            Op::Sub(x) => {
                if cb == Some(0) { return Some(a[0]); }
                if a[0] == a[1] { return Some(self.k(ty, 0)); }
                if let (Some(k), true) = (cb, x != X::U) { let k = self.k(ty, k.wrapping_neg()); return Some(self.mk(Op::Add(X::Wraps), ty, &[a[0], k])); }
                if let (Some(k), Op::Add(_), Some(k2)) = (cb, self.op(a[0]), self.c_of(a[0], 1)) {
                    let p = self.a(a[0], 0);
                    let o = match self.op(a[0]) { Op::Add(X::S) if sx(k, ty) < 0 || sx(k2, ty) < 0 => Op::Add(X::Wraps), o => o };
                    if k2 >= k { let s = self.k(ty, k2 - k); return Some(self.mk(o, ty, &[p, s])); }
                }
                if matches!(self.op(a[0]), Op::Add(_)) {
                    if self.a(a[0], 0) == a[1] { return Some(self.a(a[0], 1)); }
                    if self.a(a[0], 1) == a[1] { return Some(self.a(a[0], 0)); }
                }
            }
            Op::Mul(x) => {
                if cb == Some(0) { return Some(a[1]); }
                if cb == Some(1) { return Some(a[0]); }
                // What stays inside its type keeps saying so.
                if let (Some(k), true) = (cb.and_then(log2), x != X::U) { return Some(self.shl(a[0], k)); }
                if let (Some(k), Some(k2)) = (cb, self.c_of(a[0], 1)) {
                    let p = self.a(a[0], 0);
                    match self.op(a[0]) {
                        Op::Mul(x2) => { let s = self.k(ty, k.wrapping_mul(k2)); return Some(self.mk(Op::Mul(if x == x2 && x == X::U { x } else { X::Wraps }), ty, &[p, s])); }
                        Op::Add(x2) => { let e = if x == x2 && x == X::U { x } else { X::Wraps }; let s = self.k(ty, k.wrapping_mul(k2)); let q = self.mk(Op::Mul(e), ty, &[p, a[1]]); return Some(self.mk(Op::Add(e), ty, &[q, s])); }
                        _ => {}
                    }
                }
            }
            Op::MulHi { .. } if cb == Some(0) => return Some(a[1]),
            Op::Div { s } | Op::Rem { s } => {
                let rem = matches!(op, Op::Rem { .. });
                if s && ra.1 <= m >> 1 && rb.1 <= m >> 1 { return Some(self.mk(if rem { Op::Rem { s: false } } else { Op::Div { s: false } }, ty, &a[..2])); }
                if !s && ra.1 < rb.0 { return Some(if rem { a[0] } else { self.k(ty, 0) }); }
                if let Some(d) = cb.filter(|d| *d != 0) {
                    if s { return Some(self.sdiv_const(ty, a[0], sx(d, ty), rem)); }
                    if d == 1 { return Some(if rem { self.k(ty, 0) } else { a[0] }); }
                    if let Some(k) = log2(d) { return Some(if rem { let k = self.k(ty, d - 1); self.mk(Op::And, ty, &[a[0], k]) } else { self.shr(a[0], k) }); }
                    // `(x * 6 + 4) % 6` and `(x * 6 + 4) / 6`
                    if let Some((q, r)) = self.split(a[0], d) { return Some(if rem { r } else { q }); }
                    let q = self.udiv_const(ty, a[0], d);
                    return Some(if rem { let k = self.k(ty, d); let p = self.mulx(X::U, q, k); self.mk(Op::Sub(X::U), ty, &[a[0], p]) } else { q });
                }
                if rem { let q = self.mk(Op::Div { s }, ty, &a[..2]); let p = self.mul(q, a[1]); let r = self.range_of(&Node { op, ty, a }); let v = self.mk(Op::Sub(if s { X::Wraps } else { X::U }), ty, &[a[0], p]); self.tighten(v, r); return Some(v); }
            }
            Op::And => {
                if a[0] == a[1] { return Some(a[0]); }
                if let Some(k) = cb {
                    if k == 0 { return Some(a[1]); }
                    // All bits that can be set stay.
                    let can = if ra.1 == 0 { 0 } else { u64::MAX >> ra.1.leading_zeros() };
                    if can & !k == 0 { return Some(a[0]); }
                    if let (Op::And, Some(k2)) = (self.op(a[0]), self.c_of(a[0], 1)) { let p = self.a(a[0], 0); let s = self.k(ty, k & k2); return Some(self.mk(Op::And, ty, &[p, s])); }
                    if let Some(j) = log2(k.wrapping_add(1)) {
                        // The low bits of a sum are those of its parts.
                        if let (Op::Add(_), true) = (self.op(a[0]), true) {
                            let (p, q) = (self.a(a[0], 0), self.a(a[0], 1));
                            for (p, q) in [(p, q), (q, p)] { if self.low_zero(q) >= j { return Some(self.mk(Op::And, ty, &[p, a[1]])); } }
                        }
                        if self.low_zero(a[0]) >= j { return Some(self.k(ty, 0)); }
                    }
                }
            }
            Op::Or | Op::Xor => {
                if cb == Some(0) { return Some(a[0]); }
                if a[0] == a[1] { return Some(if op == Op::Or { a[0] } else { self.k(ty, 0) }); }
                if op == Op::Or && cb == Some(m) { return Some(a[1]); }
                if let (Op::Xor, Op::Xor, Some(k), Some(k2)) = (op, self.op(a[0]), cb, self.c_of(a[0], 1)) { let p = self.a(a[0], 0); let s = self.k(ty, k ^ k2); return Some(self.mk(Op::Xor, ty, &[p, s])); }
                if let (Op::Xor, T::B, Some(1)) = (op, ty, cb) {
                    // `!(a < b)` is `b <= a`, and `b < a + 1` where the sum exists.
                    if let Op::Lt { s } = self.op(a[0]) {
                        let (x, y) = (self.a(a[0], 0), self.a(a[0], 1));
                        let t = self.ty(x);
                        if let Some(k) = self.c(y) { if !s && k > 0 { let k = self.k(t, k - 1); return Some(self.mk(Op::Lt { s }, T::B, &[k, x])); } }
                        if let Some(k) = self.c(x) { if !s && k < t.mask() { let k = self.k(t, k + 1); return Some(self.mk(Op::Lt { s }, T::B, &[y, k])); } }
                    }
                }
            }
            Op::Shl | Op::Shr { .. } => {
                if cb == Some(0) { return Some(a[0]); }
                if ca == Some(0) { return Some(a[0]); }
                // A count past the width has no value, and no rule below is asked about it.
                if let Some(k) = cb.filter(|k| *k < ty.bits() as u64) {
                    if let (Op::Shl, Op::Shl, Some(k2)) = (op, self.op(a[0]), self.c_of(a[0], 1)) { let p = self.a(a[0], 0); if k + k2 < ty.bits() as u64 { return Some(self.shl(p, (k + k2) as u32)); } }
                    if let (Op::Shr { s: false }, Op::Shr { s: false }, Some(k2)) = (op, self.op(a[0]), self.c_of(a[0], 1)) { let p = self.a(a[0], 0); if k + k2 < ty.bits() as u64 { return Some(self.shr(p, (k + k2) as u32)); } }
                    if let (Op::Shr { s: false }, Some(d)) = (op, (k < 63).then(|| 1u64 << k)) { if let Some((q, _)) = self.split(a[0], d) { return Some(q); } }
                    if let (Op::Shr { s: false }, Op::Shl, Some(k2)) = (op, self.op(a[0]), self.c_of(a[0], 1)) {
                        let p = self.a(a[0], 0);
                        if k2 == k { let mk = self.k(ty, m >> k); return Some(self.mk(Op::And, ty, &[p, mk])); }
                    }
                    if let (Op::Shr { s: true }, true) = (op, ra.1 <= m >> 1) { return Some(self.shr(a[0], k as u32)); }
                    if let (Op::Shl, Op::Add(x), Some(k2)) = (op, self.op(a[0]), self.c_of(a[0], 1)) {
                        // The number leaves the shift, so that an address keeps it.
                        let p = self.a(a[0], 0);
                        let e = if x == X::U && (self.rng[a[0] as usize].1 as u128) << k <= m as u128 { X::U } else { X::Wraps };
                        let q = self.shl(p, k as u32);
                        let c = self.k(ty, k2 << k);
                        return Some(self.mk(Op::Add(e), ty, &[q, c]));
                    }
                }
            }
            Op::Min { s } | Op::Max { s } => {
                if a[0] == a[1] { return Some(a[0]); }
                let small = ra.1 <= m >> 1 && rb.1 <= m >> 1;
                if s && small { return Some(self.mk(if matches!(op, Op::Min { .. }) { Op::Min { s: false } } else { Op::Max { s: false } }, ty, &a[..2])); }
                if !s {
                    let (l, g) = if matches!(op, Op::Min { .. }) { (0, 1) } else { (1, 0) };
                    if ra.1 <= rb.0 { return Some(a[l]); }
                    if rb.1 <= ra.0 { return Some(a[g]); }
                }
            }
            Op::Eq => {
                if a[0] == a[1] { return Some(self.k(ty, 1)); }
                if ra.1 < rb.0 || rb.1 < ra.0 { return Some(self.k(ty, 0)); }
                if at == T::B { if let Some(k) = cb { return Some(if k == 1 { a[0] } else { self.not(a[0]) }); } }
                if let Some(k) = cb {
                    match (self.op(a[0]), self.c_of(a[0], 1)) {
                        (Op::Zext, _) => { let p = self.a(a[0], 0); let t = self.ty(p); return Some(if k > t.mask() { self.k(ty, 0) } else { let k = self.k(t, k); self.mk(Op::Eq, ty, &[p, k]) }); }
                        (Op::Add(_), Some(k2)) => { let p = self.a(a[0], 0); let k = self.k(at, k.wrapping_sub(k2)); return Some(self.mk(Op::Eq, ty, &[p, k])); }
                        _ => {}
                    }
                }
            }
            Op::Lt { s } => {
                if a[0] == a[1] { return Some(self.k(ty, 0)); }
                if s && ra.1 <= at.mask() >> 1 && rb.1 <= at.mask() >> 1 { return Some(self.mk(Op::Lt { s: false }, ty, &a[..2])); }
                if !s {
                    if ra.1 < rb.0 { return Some(self.k(ty, 1)); }
                    if rb.1 <= ra.0 { return Some(self.k(ty, 0)); }
                    // `i + 3 < n + 3`, and both sides wide.
                    if let (Op::Add(X::U), Op::Add(X::U)) = (self.op(a[0]), self.op(a[1])) { if self.a(a[0], 1) == self.a(a[1], 1) { let (p, q) = (self.a(a[0], 0), self.a(a[1], 0)); return Some(self.mk(op, ty, &[p, q])); } }
                } else if let (Op::Sext, Some(k)) = (self.op(a[0]), cb) {
                    let p = self.a(a[0], 0); let t = self.ty(p); let k = sx(k, at);
                    if k == sx(k as u64, t) { let k = self.k(t, k as u64); return Some(self.mk(op, ty, &[p, k])); }
                }
            }
            Op::Sel => {
                if let Some(c) = ca { return Some(a[if c != 0 { 1 } else { 2 }]); }
                if a[1] == a[2] { return Some(a[1]); }
                if ty == T::B {
                    match (self.c(a[1]), self.c(a[2])) {
                        (Some(1), Some(0)) => return Some(a[0]),
                        (Some(0), Some(1)) => return Some(self.not(a[0])),
                        // Both sides are asked for only where both have a value.
                        (Some(1), _) if self.total[a[2] as usize] => return Some(self.mk(Op::Or, T::B, &[a[0], a[2]])),
                        (_, Some(0)) if self.total[a[1] as usize] => return Some(self.mk(Op::And, T::B, &[a[0], a[1]])),
                        (Some(0), _) if self.total[a[2] as usize] => { let c = self.not(a[0]); return Some(self.mk(Op::And, T::B, &[c, a[2]])); }
                        (_, Some(1)) if self.total[a[1] as usize] => { let c = self.not(a[0]); return Some(self.mk(Op::Or, T::B, &[c, a[1]])); }
                        _ => {}
                    }
                }
                if let (Op::Xor, Some(1)) = (self.op(a[0]), self.c_of(a[0], 1)) { let c = self.a(a[0], 0); return Some(self.mk(Op::Sel, ty, &[c, a[2], a[1]])); }
                // The smaller and the greater one by their comparison.
                if let Op::Lt { s } = self.op(a[0]) {
                    let (x, y) = (self.a(a[0], 0), self.a(a[0], 1));
                    if ty != T::B && (x, y) == (a[1], a[2]) { return Some(self.mk(Op::Min { s }, ty, &[x, y])); }
                    if ty != T::B && (y, x) == (a[1], a[2]) { return Some(self.mk(Op::Max { s }, ty, &[x, y])); }
                }
                if ty == T::I64 && self.rng[a[1] as usize].1.max(self.rng[a[2] as usize].1) <= u32::MAX as u64 {
                    let (x, y) = (self.narrow(a[1]).unwrap(), self.narrow(a[2]).unwrap());
                    let v = self.mk(Op::Sel, T::I32, &[a[0], x, y]);
                    return Some(self.zext(v, ty));
                }
            }
            Op::Zext | Op::Sext => {
                if at == ty { return Some(a[0]); }
                if self.op(a[0]) == Op::Zext { let p = self.a(a[0], 0); return Some(self.zext(p, ty)); }
                if op == Op::Sext && ra.1 <= at.mask() >> 1 { return Some(self.zext(a[0], ty)); }
                if op == Op::Zext && self.op(a[0]) == Op::Trunc { let p = self.a(a[0], 0); if self.ty(p) == ty && self.rng[p as usize].1 <= at.mask() { return Some(p); } }
            }
            Op::Trunc => {
                if at == ty { return Some(a[0]); }
                match self.op(a[0]) {
                    Op::Zext | Op::Sext => { let o = self.op(a[0]); let p = self.a(a[0], 0); let t = self.ty(p); return Some(if t == ty { p } else if t.bits() > ty.bits() { self.trunc(p, ty) } else { self.mk(o, ty, &[p]) }); }
                    Op::Trunc => { let p = self.a(a[0], 0); return Some(self.trunc(p, ty)); }
                    Op::Pack if ty == T::I32 => return Some(self.a(a[0], 0)),
                    Op::Add(_) | Op::Sub(_) | Op::Mul(_) | Op::And | Op::Or | Op::Xor if ty == T::I32 && at == T::I64 => {
                        let o = match self.op(a[0]) { Op::Add(_) => Op::Add(X::Wraps), Op::Sub(_) => Op::Sub(X::Wraps), Op::Mul(_) => Op::Mul(X::Wraps), o => o };
                        let (p, q) = (self.a(a[0], 0), self.a(a[0], 1));
                        let (p, q) = (self.trunc(p, ty), self.trunc(q, ty));
                        return Some(self.mk(o, ty, &[p, q]));
                    }
                    _ => {}
                }
            }
            Op::Bits if at == ty => return Some(a[0]),
            Op::Bits if self.op(a[0]) == Op::Bits => { let p = self.a(a[0], 0); return Some(self.bits(p, ty)); }
            Op::Within(lo, hi) => {
                if ra.0 >= lo && ra.1 <= hi { return Some(a[0]); }
            }
            Op::Pack => {
                if cb == Some(0) { return Some(self.zext(a[0], ty)); }
            }
            _ => {}
        }
        None
    }

    fn c_of(&self, n: N, k: usize) -> Option<u64> { let a = self.a(n, k); if a == NO || matches!(self.op(n), Op::Param(_)) { None } else { self.c(a) } }

    /// The operand between two numbers. For what holds only where the node is asked for.
    pub fn within(&mut self, n: N, lo: u64, hi: u64) -> N { let t = self.ty(n); self.mk(Op::Within(lo, hi), t, &[n]) }

    /// A node may be known better than its operands say, for every run and at every place.
    pub fn tighten(&mut self, n: N, r: (u64, u64)) {
        let q = &mut self.rng[n as usize];
        *q = (q.0.max(r.0), q.1.min(r.1));
        if q.0 > q.1 { *q = r; }
    }

    /// How many low bits are zero.
    pub fn low_zero(&self, n: N) -> u32 { self.low[n as usize] as u32 }

    pub fn set_low_zero(&mut self, n: N, k: u8) { self.low[n as usize] = k; }

    /// Quotient and rest of a sum whose one part is a multiple of `d` and whose other part is less.
    fn split(&mut self, n: N, d: u64) -> Option<(N, N)> {
        let ty = self.ty(n);
        let part = |g: &mut Gir, x: N| -> Option<N> {
            // `x / d` where `x` is a product with `d`.
            match (g.op(x), g.c_of(x, 1)) {
                (Op::Mul(X::U), Some(k)) if k % d == 0 => { let p = g.a(x, 0); let k = g.k(ty, k / d); Some(g.mulx(X::U, p, k)) }
                (Op::Shl, Some(k)) if k < 63 && (g.rng[g.a(x, 0) as usize].1 as u128) << k <= ty.mask() as u128 && (1u64 << k) % d == 0 => { let p = g.a(x, 0); let k = g.k(ty, (1 << k) / d); Some(g.mulx(X::U, p, k)) }
                (Op::Zext, _) if ty == T::I64 && d <= u32::MAX as u64 && g.ty(g.a(x, 0)) == T::I32 => { let p = g.a(x, 0); let (q, r) = g.split(p, d)?; (g.c(r) == Some(0)).then(|| g.zext(q, ty)) }
                _ => None,
            }
        };
        if let Some(q) = part(self, n) { return Some((q, self.k(ty, 0))); }
        if self.op(n) == Op::Add(X::U) || matches!(self.op(n), Op::Add(_)) && self.rng[self.a(n, 0) as usize].1.checked_add(self.rng[self.a(n, 1) as usize].1).is_some_and(|v| v <= ty.mask()) {
            let (x, y) = (self.a(n, 0), self.a(n, 1));
            for (x, y) in [(x, y), (y, x)] { if self.rng[y as usize].1 < d { if let Some(q) = part(self, x) { return Some((q, y)); } } }
        }
        None
    }

    fn udiv_const(&mut self, ty: T, a: N, d: u64) -> N {
        let w = ty.bits();
        if w < 32 { let x = self.zext(a, T::I32); let k = self.i32(d as u32); let q = self.mk(Op::Div { s: false }, T::I32, &[x, k]); return self.trunc(q, ty); }
        let top = self.rng[a as usize].1 as u128;
        for s in 0..=w {
            // `m = ceil(2^(w+s) / d)`: its error times the greatest value stays below one step.
            let p = if w + s < 128 { 1u128 << (w + s) } else { break };
            let m = p.div_ceil(d as u128);
            if m > ty.mask() as u128 { break; }
            if (m * d as u128 - p).checked_mul(top).is_some_and(|e| e < p) {
                let k = self.k(ty, m as u64);
                let h = self.mk(Op::MulHi { s: false }, ty, &[a, k]);
                let q = self.shr(h, s);
                self.tighten(q, (0, (top / d as u128) as u64));
                return q;
            }
        }
        // One bit more than the word: `((a - h) / 2 + h) >> (l - 1)`.
        let l = 64 - (d - 1).leading_zeros();
        let m = if w + l >= 128 { (u128::MAX / d as u128) + 1 } else { (1u128 << (w + l)).div_ceil(d as u128) } - (1u128 << w);
        let k = self.k(ty, m as u64);
        let h = self.mk(Op::MulHi { s: false }, ty, &[a, k]);
        let x = self.sub(a, h);
        let x = self.shr(x, 1);
        let x = self.add(x, h);
        let q = self.shr(x, l - 1);
        self.tighten(q, (0, (top / d as u128) as u64));
        q
    }

    fn sdiv_const(&mut self, ty: T, a: N, d: i64, rem: bool) -> N {
        let z = self.k(ty, 0);
        let neg = self.lt(true, a, z);
        let na = self.sub(z, a);
        let abs = self.sel(neg, na, a);
        let ad = self.k(ty, d.unsigned_abs());
        let q = self.mk(if rem { Op::Rem { s: false } } else { Op::Div { s: false } }, ty, &[abs, ad]);
        let nq = self.sub(z, q);
        if rem || d > 0 { self.sel(neg, nq, q) } else { self.sel(neg, q, nq) }
    }

    fn simplify_float(&mut self, op: Op, ty: T, a: [N; 3]) -> Option<N> {
        // Half precision is computed in single precision and rounded once more, which gives the same.
        if ty == T::F16 && matches!(op, Op::Fadd(Rnd::Near) | Op::Fmul(Rnd::Near) | Op::Fdiv(Rnd::Near) | Op::Fsqrt(Rnd::Near) | Op::Fmin | Op::Fmax | Op::Frnd(_)) {
            let x: Vec<N> = a.iter().filter(|x| **x != NO).map(|x| self.mk(Op::Fcvt(Rnd::Near), T::F32, &[*x])).collect();
            let r = self.mk(op, T::F32, &x);
            return Some(self.mk(Op::Fcvt(Rnd::Near), T::F16, &[r]));
        }
        if a[0] != NO && self.ty(a[0]) == T::F16 && matches!(op, Op::Feq | Op::Flt | Op::Fle | Op::F2i { .. }) {
            let x: Vec<N> = a.iter().filter(|x| **x != NO).map(|x| self.mk(Op::Fcvt(Rnd::Near), T::F32, &[*x])).collect();
            return Some(self.mk(op, ty, &x));
        }
        let at = if a[0] != NO { self.ty(a[0]) } else { ty };
        let v = |g: &Gir, k: usize| if a[k] == NO { None } else { g.fval(a[k]) };
        let r = |g: &mut Gir, x: f64| if x.is_nan() { None } else { Some(g.f(ty, x)) };
        match op {
            Op::Sel => {
                if let Some(c) = self.c(a[0]) { return Some(a[if c != 0 { 1 } else { 2 }]); }
                if a[1] == a[2] { return Some(a[1]); }
                if let (Op::Xor, Some(1)) = (self.op(a[0]), self.c_of(a[0], 1)) { let c = self.a(a[0], 0); return Some(self.mk(Op::Sel, ty, &[c, a[2], a[1]])); }
            }
            Op::Bits => {
                if at == ty { return Some(a[0]); }
                if let Some(c) = self.c(a[0]) { return Some(self.k(ty, c)); }
                if self.op(a[0]) == Op::Bits { let p = self.a(a[0], 0); return Some(self.bits(p, ty)); }
            }
            Op::Fadd(Rnd::Near) => {
                if let (Some(x), Some(y)) = (v(self, 0), v(self, 1)) { return if ty == T::F32 { r(self, (x as f32 + y as f32) as f64) } else { r(self, x + y) }; }
                // Only the negative zero changes nothing.
                if v(self, 1).is_some_and(|y| y == 0.0 && y.is_sign_negative()) { return Some(a[0]); }
            }
            Op::Fmul(Rnd::Near) => {
                if let (Some(x), Some(y)) = (v(self, 0), v(self, 1)) { return if ty == T::F32 { r(self, (x as f32 * y as f32) as f64) } else { r(self, x * y) }; }
                if v(self, 1) == Some(1.0) { return Some(a[0]); }
                if v(self, 1) == Some(-1.0) { return Some(self.mk(Op::Fneg, ty, &[a[0]])); }
            }
            Op::Fdiv(m) => {
                if let (Some(x), Some(y), Rnd::Near) = (v(self, 0), v(self, 1), m) { return if ty == T::F32 { r(self, (x as f32 / y as f32) as f64) } else { r(self, x / y) }; }
                // The reciprocal of a power of two is exact.
                if let Some(y) = v(self, 1) {
                    let q = 1.0 / y;
                    let (lo, hi) = match ty { T::F16 => (3e-5, 2e4), T::F32 => (1e-37, 1e37), _ => (1e-300, 1e300) };
                    if y.to_bits() << 12 == 0 && y.abs() > lo && y.abs() < hi { let q = self.f(ty, q); return Some(self.mk(Op::Fmul(m), ty, &[a[0], q])); }
                }
            }
            Op::Fsqrt(Rnd::Near) => if let Some(x) = v(self, 0) { return if ty == T::F32 { r(self, (x as f32).sqrt() as f64) } else { r(self, x.sqrt()) }; },
            Op::Fneg => {
                if let Some(x) = v(self, 0) { return r(self, -x); }
                if self.op(a[0]) == Op::Fneg { return Some(self.a(a[0], 0)); }
            }
            Op::Fabs => {
                if let Some(x) = v(self, 0) { return r(self, x.abs()); }
                if self.op(a[0]) == Op::Fabs { return Some(a[0]); }
                if self.op(a[0]) == Op::Fneg { let p = self.a(a[0], 0); return Some(self.mk(op, ty, &[p])); }
            }
            Op::Feq | Op::Flt | Op::Fle => if let (Some(x), Some(y)) = (v(self, 0), v(self, 1)) { return Some(self.k(T::B, match op { Op::Feq => x == y, Op::Flt => x < y, _ => x <= y } as u64)); },
            Op::Fcvt(m) => {
                if at == ty { return Some(a[0]); }
                if let (Some(x), true) = (v(self, 0), m == Rnd::Near || ty.bits() > at.bits()) { return r(self, x); }
            }
            Op::I2f { s, r: m } => {
                if let (Some(c), Rnd::Near) = (self.c(a[0]), m) { let x = if s { sx(c, at) as f32 as f64 } else { c as f32 as f64 }; let y = if s { sx(c, at) as f64 } else { c as f64 }; return Some(self.f(ty, if ty == T::F64 { y } else { x })); }
                // From 64 bits it is slow.
                if at == T::I64 && self.rng[a[0] as usize].1 <= u32::MAX as u64 { let x = self.narrow(a[0]).unwrap(); return Some(self.mk(Op::I2f { s: false, r: m }, ty, &[x])); }
            }
            Op::Frnd(m) => if let Some(x) = v(self, 0) { return r(self, match m { Rnd::Near => x.round_ties_even(), Rnd::Down => x.floor(), Rnd::Up => x.ceil(), Rnd::Zero => x.trunc() }); },
            _ => {}
        }
        None
    }

    /// The text of the graph, for a look at it.
    pub fn show(&self) -> String {
        let mut o = format!("{} args {} frame {} group {:?}\n", self.name, self.args, self.frame, self.group);
        let mut seen = vec![false; self.n.len()];
        fn put(g: &Gir, n: N, seen: &mut Vec<bool>, o: &mut String) {
            if seen[n as usize] || matches!(g.op(n), Op::Param(_) | Op::Const(_)) { return; }
            seen[n as usize] = true;
            for a in g.args_of(n) { put(g, a, seen, o); }
            let r = g.rng[n as usize];
            *o += &format!("    {} {n} = {:?} {}{}\n", if g.op(n).effect() { "!" } else { " " }, g.op(n), g.args_of(n).map(|a| nm(g, a)).collect::<Vec<_>>().join(" "), if r != (0, g.ty(n).mask()) { format!("   [{} .. {}] {:?}", r.0, r.1, g.ty(n)) } else { format!("   {:?}", g.ty(n)) });
        }
        fn nm(g: &Gir, n: N) -> String { match g.op(n) { Op::Const(v) => if g.ty(n).float() { format!("{:?}f", g.fval(n).unwrap()) } else { format!("#{v}") }, Op::Param(_) => format!("p{n}"), _ => format!("{n}") } }
        for (b, x) in self.b.iter().enumerate() {
            o += &format!("  b{b}({}):\n", x.p.iter().map(|p| { let r = self.rng[*p as usize]; format!("p{p}: {:?}{}", self.ty(*p), if r != (0, self.ty(*p).mask()) { format!(" [{}..{}]", r.0, r.1) } else { String::new() }) }).collect::<Vec<_>>().join(", "));
            for i in &x.i { put(self, *i, &mut seen, &mut o); }
            if let Term::Br(c, ..) = &x.t { put(self, *c, &mut seen, &mut o); }
            for e in x.t.edges() { for a in &e.a { put(self, *a, &mut seen, &mut o); } }
            let e = |e: &Edge| format!("b{}({})", e.to, e.a.iter().map(|a| nm(self, *a)).collect::<Vec<_>>().join(", "));
            o += &match &x.t { Term::Jump(x) => format!("    jump {}\n", e(x)), Term::Br(c, x, y) => format!("    if {} {} else {}\n", nm(self, *c), e(x), e(y)), Term::Ret => "    ret\n".into() };
        }
        o
    }
}

pub fn pad(a: &[N]) -> [N; 3] { let mut r = [NO; 3]; r[..a.len()].copy_from_slice(a); r }

/// Rounds once: what a single cannot hold leaves its lowest bit set.
pub fn half_of(v: f64) -> u16 {
    let f = v as f32;
    if f as f64 == v || !f.is_finite() { return half(f); }
    let b = f.to_bits();
    // The neighbour towards zero, with the lowest bit set.
    half(f32::from_bits((if (f as f64).abs() > v.abs() { b - 1 } else { b }) | 1))
}
pub fn half(v: f32) -> u16 {
    let b = v.to_bits();
    let s = (b >> 16 & 0x8000) as u16;
    let a = b & 0x7fff_ffff;
    if a > 0x7f80_0000 { return s | 0x7e00; }
    if a >= 0x477f_f000 { return s | 0x7c00; }
    if a < 0x3300_0001 { return s; }
    let e = (a >> 23) as i32 - 112;
    let (f, k) = if e <= 0 { (a & 0x7f_ffff | 0x80_0000, 14 - e) } else { (a & 0x7f_ffff | (e as u32) << 23, 13) };
    let (q, rest, h) = (f >> k, f & ((1 << k) - 1), 1u32 << (k - 1));
    s | (q + (rest > h || rest == h && q & 1 == 1) as u32) as u16
}
pub fn unhalf(h: u16) -> f32 {
    let (s, e, f) = ((h as u32 & 0x8000) << 16, h as u32 >> 10 & 31, h as u32 & 0x3ff);
    if e == 0 { let v = f as f32 / 16777216.0; return if s != 0 { -v } else { v }; }
    f32::from_bits(s | if e == 31 { 0x7f80_0000 | f << 13 } else { (e + 112) << 23 | f << 13 })
}
