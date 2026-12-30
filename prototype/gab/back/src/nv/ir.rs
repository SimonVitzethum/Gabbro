//! The instructions of the machine over values, before and after the values have registers.

pub type V = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum R {
    /// Zero, or true as a predicate.
    Z,
    /// `n` words of a value from word `w` on.
    G { v: V, w: u8, n: u8 },
    /// A number of 32 bits; wide operations extend its sign.
    I(u32),
    /// A word of constant bank 0.
    C(u16),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct S { pub r: R, pub neg: bool, pub abs: bool }

impl From<R> for S { fn from(r: R) -> S { S { r, neg: false, abs: false } } }
impl S {
    pub const Z: S = S { r: R::Z, neg: false, abs: false };
    pub fn i(x: u32) -> S { R::I(x).into() }
    pub fn f(x: f32) -> S { R::I(x.to_bits()).into() }
    pub fn n(self) -> S { S { neg: !self.neg, ..self } }
    pub fn a(self) -> S { S { abs: true, neg: false, ..self } }
    pub fn is_imm(&self) -> bool { matches!(self.r, R::I(_)) }
    /// Not in a register: a number or a word of the constant bank. An instruction takes one of them.
    pub fn out(&self) -> bool { matches!(self.r, R::I(_) | R::C(_)) }
}

/// A predicate as a source: `None` is true.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct P { pub v: Option<V>, pub not: bool }
impl P {
    pub const T: P = P { v: None, not: false };
    pub const F: P = P { v: None, not: true };
    pub fn v(v: V) -> P { P { v: Some(v), not: false } }
    pub fn n(self) -> P { P { not: !self.not, ..self } }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Sp { Global, Generic, Local, Shared }

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Mo { Weak, Constant, Gpu, Sys }

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Op {
    Mov, Iadd { x64: bool }, Imad, ImadWide { signed: bool }, ImadHi { signed: bool },
    /// `(a << sh) + b`; `hi` with the carry of the low half and `c` the high word of `a`.
    Lea { sh: u8 }, LeaHi { sh: u8 },
    /// `ty`: 0 i64, 1 u64, 2 i32, 3 u32.
    Shf { right: bool, hi: bool, ty: u8, wrap: bool },
    Lop3(u8), Iset { cmp: u8, signed: bool, x64: bool, bop: u8 }, Imnmx { signed: bool, x64: bool },
    Fadd, Fmul, Ffma, Fmnmx, Fset { cmp: u8, bop: u8 }, Dadd, Dmul, Dfma, Dset { cmp: u8, bop: u8 },
    Sel, Plop3(u8), Popc, Flo { sh: bool, signed: bool }, Brev, Mufu(u8), Fchk,
    /// Sizes as powers of two of bytes, rounding 0 near, 1 down, 2 up, 3 to zero.
    F2f { to: u8, from: u8, rnd: u8 }, F2i { to: u8, from: u8, rnd: u8, signed: bool }, I2f { to: u8, from: u8, rnd: u8, signed: bool }, Frnd { size: u8, rnd: u8 },
    HalfToF, FToHalf { rnd: u8 },
    /// Constant bank and offset.
    Ldc { bank: u8, x64: bool }, S2r(u8), Cs2r(u8),
    Ld { sp: Sp, ty: u8, mo: Mo }, St { sp: Sp, ty: u8, mo: Mo },
    Atom { sp: Sp, op: u8, x64: bool, signed: bool, mo: Mo, float: bool }, Cas { sp: Sp, x64: bool, mo: Mo },
    Membar { sc: bool, sys: bool }, Errbar, CgaErrbar, Ivall,
    Bar, WarpSync, Vote { op: u8 }, Match { x64: bool }, Shfl { op: u8 },
    Bra, Bssy, Bsync, Exit, Trap, Nop,
    /// Loads the 64 bit descriptor of global memory into the uniform registers 4 and 5.
    Desc,
}

#[derive(Clone, Debug)]
pub struct I {
    pub op: Op,
    pub g: P,
    /// Value, first word, words; `kill` when nothing of the value lives before.
    pub d: Option<(V, u8, u8)>,
    pub kill: bool,
    pub pd: Option<V>,
    pub s: [S; 3],
    pub ps: [P; 3],
    pub tgt: Option<usize>,
    /// Displacement of a memory access, or the number of a convergence register.
    pub off: i32,
    /// What a memory access touches: a region, and whether nobody writes it.
    pub reg: (u32, bool),
}

impl I {
    pub fn new(op: Op) -> I { I { op, g: P::T, d: None, kill: true, pd: None, s: [S::Z; 3], ps: [P::T; 3], tgt: None, off: 0, reg: (0, false) } }
    pub fn d(mut self, d: (V, u8, u8)) -> I { self.d = Some(d); self }
    pub fn s(mut self, s: &[S]) -> I { self.s[..s.len()].copy_from_slice(s); self }
    pub fn uses(&self) -> impl Iterator<Item = (V, u8, u8)> + '_ { self.s.iter().filter_map(|s| if let R::G { v, w, n } = s.r { Some((v, w, n)) } else { None }) }
    /// The predicates that are read. A form that has none leaves `ps` at true.
    pub fn puses(&self) -> impl Iterator<Item = V> + '_ { self.ps.iter().chain([&self.g]).filter_map(|p| p.v) }
    pub fn is_end(&self) -> bool { matches!(self.op, Op::Bra | Op::Exit | Op::Trap) }
    pub fn pure_(&self) -> bool {
        !matches!(self.op, Op::St { .. } | Op::Atom { .. } | Op::Cas { .. } | Op::Membar { .. } | Op::Errbar | Op::CgaErrbar | Op::Ivall | Op::Bar | Op::WarpSync | Op::Vote { .. }
            | Op::Match { .. } | Op::Shfl { .. } | Op::Bra | Op::Bssy | Op::Bsync | Op::Exit | Op::Trap | Op::Nop | Op::Desc | Op::Cs2r(_)) && !matches!(self.op, Op::Ld { mo: Mo::Gpu | Mo::Sys, .. })
    }
}

#[derive(Default, Clone, Debug)]
pub struct Block { pub i: Vec<I>, pub succ: Vec<usize>, pub pred: Vec<usize>, pub depth: u32 }

#[derive(Default)]
pub struct Fun {
    pub b: Vec<Block>,
    /// Words of each value; 0 is a predicate.
    pub v: Vec<u8>,
    pub frame: u32,
    pub shared: u32,
    pub bars: bool,
}

impl Fun {
    pub fn val(&mut self, words: u8) -> V { self.v.push(words); self.v.len() as V - 1 }
    pub fn edges(&mut self) {
        for b in &mut self.b { b.succ.clear(); b.pred.clear(); }
        for k in 0..self.b.len() {
            let mut s = vec![];
            let mut falls = true;
            for i in &self.b[k].i {
                if i.op == Op::Bra { s.push(i.tgt.unwrap()); }
                if i.is_end() && i.g == P::T { falls = false; }
            }
            if falls && k + 1 < self.b.len() { s.push(k + 1); }
            s.dedup();
            for &t in &s { self.b[t].pred.push(k); }
            self.b[k].succ = s;
        }
    }
}
