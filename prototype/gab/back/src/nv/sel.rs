//! From the placed graph to instructions of the card over values.
use super::ir::*;
use crate::gir::{self, Gir, Rnd, Sr, Term, N, NO, T};
use crate::place::Cfg;
use std::collections::HashMap;

pub enum Copy { /** Value, word, source. */ W(V, u8, S), P(V, P) }

pub struct Sel<'a> {
    pub g: &'a Gir,
    pub f: Fun,
    /// The value of each node.
    v: Vec<V>,
    uses: Vec<u32>,
    pub cur: usize,
    /// Numbers that stand in registers, for this block.
    kept: HashMap<(u64, u8), V>,
    sp: Option<V>,
    pub shared: Vec<u32>, pub places: Vec<u32>,
    pub cold: Vec<usize>,
    pub exits: bool,
}

const NOV: V = V::MAX;
fn words(t: T) -> u8 { match t { T::B => 0, T::I64 | T::F64 => 2, _ => 1 } }
fn rnd(r: Rnd) -> u8 { match r { Rnd::Near => 0, Rnd::Down => 1, Rnd::Up => 2, Rnd::Zero => 3 } }
fn size(t: T) -> u8 { t.bytes().trailing_zeros() as u8 }
fn g(v: V, w: u8, n: u8) -> S { R::G { v, w, n }.into() }

impl<'a> Sel<'a> {
    pub fn new(gr: &'a Gir, c: &Cfg, list: &[Vec<N>]) -> Sel<'a> {
        let mut uses = vec![0; gr.n.len()];
        for &b in &c.rpo {
            for &n in &list[b] { for a in gr.args_of(n) { uses[a as usize] += 1; } }
            if let Term::Br(x, ..) = &gr.b[b].t { uses[*x as usize] += 1; }
            for e in gr.b[b].t.edges() { for &a in &e.a { uses[a as usize] += 1; } }
        }
        let mut at = 0u32;
        let shared = gr.obj.iter().map(|o| if o.sp == gir::Sp::Shared { at = at.next_multiple_of(o.align.max(4)); at += o.size; at - o.size } else { 0 }).collect();
        let mut f = Fun::default();
        f.shared = at;
        f.b = (0..gr.b.len()).map(|_| Block::default()).collect();
        Sel { g: gr, f, v: vec![NOV; gr.n.len()], uses, cur: 0, kept: HashMap::new(), sp: None, shared, places: super::image::places(&gr.obj), cold: vec![], exits: false }
    }
    pub fn put(&mut self, i: I) { self.f.b[self.cur].i.push(i); }
    fn e(&mut self, op: Op, d: (V, u8, u8), s: &[S]) { self.put(I::new(op).d(d).s(s)); }
    /// A new value of one or two words from one instruction.
    fn n(&mut self, op: Op, w: u8, s: &[S]) -> S { let v = self.f.val(w); self.e(op, (v, 0, w), s); g(v, 0, w) }
    fn np(&mut self, op: Op, s: &[S]) -> P { let v = self.f.val(0); let mut i = I::new(op).s(s); i.pd = Some(v); self.put(i); P::v(v) }

    fn through(&self, mut n: N) -> N { while matches!(self.g.op(n), gir::Op::Trunc | gir::Op::Bits | gir::Op::Within(..)) && self.g.ty(n) != T::B && self.g.ty(self.g.a(n, 0)) != T::B { n = self.g.a(n, 0); } n }
    /// Word `k` of a node.
    fn w(&self, n: N, k: u8) -> S {
        let n = self.through(n);
        match self.g.op(n) {
            gir::Op::Const(c) => S::i((c >> (32 * k)) as u32),
            gir::Op::Arg(o) => R::C((0x380 + o + 4 * k as u32) as u16).into(),
            gir::Op::Sym(o) if self.g.obj[o as usize].sp == gir::Sp::Shared => S::i(if k == 0 { self.shared[o as usize] } else { 0 }),
            gir::Op::Pack => self.w(self.g.a(n, k as usize), 0),
            gir::Op::Zext if self.g.ty(n) == T::I64 && k == 1 => S::Z,
            gir::Op::Zext if self.g.ty(n) == T::I64 && self.g.ty(self.g.a(n, 0)) == T::I32 => self.w(self.g.a(n, 0), 0),
            _ => { let v = self.v[n as usize]; assert!(v != NOV, "{} {n} {:?} has no value yet", self.g.name, self.g.op(n)); g(v, k, 1) }
        }
    }
    fn zero(s: S) -> S { if s.r == R::I(0) { S { r: R::Z, neg: false, abs: false } } else { s } }
    fn reg(&mut self, s: S) -> S {
        let s = Self::zero(s);
        if !s.out() { return s; }
        if let R::I(x) = s.r { if let Some(v) = self.kept.get(&(x as u64, 1)) { return g(*v, 0, 1); } let r = self.n(Op::Mov, 1, &[s]); if let R::G { v, .. } = r.r { self.kept.insert((x as u64, 1), v); } return r; }
        let r = self.n(Op::Mov, 1, &[S { r: s.r, neg: false, abs: false }]);
        S { r: r.r, ..s }
    }
    /// Both words of a node in neighbouring registers.
    fn pair(&mut self, n: N) -> S {
        let n = self.through(n);
        if let gir::Op::Const(c) = self.g.op(n) {
            if c == 0 { return S::Z; }
            if let Some(v) = self.kept.get(&(c, 2)) { return g(*v, 0, 2); }
            let v = self.f.val(2);
            for k in 0..2 { self.e(Op::Mov, (v, k, 1), &[S::i((c >> (32 * k)) as u32)]); }
            self.kept.insert((c, 2), v);
            return g(v, 0, 2);
        }
        if self.v[n as usize] != NOV { return g(self.v[n as usize], 0, 2); }
        let v = self.f.val(2);
        for k in 0..2 { let s = self.w(n, k); self.e(Op::Mov, (v, k, 1), &[s]); }
        g(v, 0, 2)
    }
    /// A float operand with its sign.
    fn fs(&mut self, n: N) -> S {
        let n = self.through(n);
        let s = match self.g.op(n) {
            gir::Op::Fneg => { let s = self.fs(self.g.a(n, 0)); s.n() }
            gir::Op::Fabs => { let s = self.fs(self.g.a(n, 0)); s.a() }
            _ if self.g.ty(n).bits() == 64 => self.pair(n),
            _ => self.w(n, 0),
        };
        match s.r { R::I(x) => { let x = if s.abs { x & 0x7fff_ffff } else { x }; S::i(if s.neg { x ^ 0x8000_0000 } else { x }) } _ => s }
    }
    /// At most one operand outside the registers, and never the first.
    fn legal(&mut self, s: &mut [S]) {
        let mut one = false;
        for k in (0..s.len()).rev() { s[k] = if s[k].r == R::I(0) && !s[k].neg { S::Z } else { s[k] }; }
        for k in 0..s.len() { if s[k].out() { if k == 0 || one { s[k] = self.reg(s[k]); } else { one = true; } } }
    }
    fn op(&mut self, op: Op, d: (V, u8, u8), s: &[S]) { let mut s = s.to_vec(); self.legal(&mut s); self.e(op, d, &s); }

    pub fn pred(&mut self, n: N) -> P {
        match self.g.op(n) {
            gir::Op::Const(c) => if c != 0 { P::T } else { P::F },
            gir::Op::Xor if self.g.c(self.g.a(n, 1)) == Some(1) => self.pred(self.g.a(n, 0)).n(),
            _ => { let v = self.v[n as usize]; assert!(v != NOV, "{} {n} {:?} has no value yet", self.g.name, self.g.op(n)); P::v(v) }
        }
    }
    fn plop(&mut self, l: u8, d: V, p: &[P]) { let mut i = I::new(Op::Plop3(l)); i.ps[..p.len()].copy_from_slice(p); i.pd = Some(d); self.put(i); }
    fn set(&mut self, op: Op, d: V, s: &[S]) { let mut s = s.to_vec(); self.legal(&mut s); let mut i = I::new(op).s(&s); i.pd = Some(d); self.put(i); }

    /// Base and number of an address.
    fn address(&mut self, n: N, sp: gir::Sp) -> (S, i32) {
        let (mut b, mut o) = (self.through(n), 0i64);
        while let gir::Op::Add(_) = self.g.op(b) { let Some(k) = self.g.c(self.g.a(b, 1)) else { break }; let k = if self.g.ty(b) == T::I32 { k as u32 as i32 as i64 } else { k as i64 }; if (o + k).abs() >= 1 << 22 { break; } o += k; b = self.through(self.g.a(b, 0)); }
        match sp {
            gir::Sp::Global => (self.pair(b), o as i32),
            gir::Sp::Shared => match self.w(b, 0) { S { r: R::I(x), .. } if (x as i64 + o) >= 0 && (x as i64 + o) < 1 << 22 => (S::Z, (x as i64 + o) as i32), s => (self.reg(s), o as i32) },
            gir::Sp::Private => { let s = self.w(b, 0); (self.reg(s), o as i32) }
        }
    }

    pub fn params(&mut self, b: usize) { for &p in &self.g.b[b].p { self.v[p as usize] = self.f.val(words(self.g.ty(p))); } }
    pub fn start(&mut self, b: usize) {
        self.cur = b;
        self.kept.clear();
        if b == 0 && self.g.frame > 0 {
            let r = self.n(Op::Mov, 1, &[R::C(0x37c).into()]);
            let r = self.n(Op::Iadd { x64: false }, 1, &[r, S::i((self.g.frame.next_multiple_of(16)).wrapping_neg())]);
            if let R::G { v, .. } = r.r { self.sp = Some(v); }
            self.f.frame = self.g.frame.next_multiple_of(16);
        }
    }
    pub fn copies(&mut self, e: &gir::Edge) -> Vec<Copy> {
        let mut o = vec![];
        for (&p, &a) in self.g.b[e.to].p.iter().zip(&e.a) {
            let d = self.v[p as usize];
            if self.g.ty(p) == T::B { let s = self.pred(a); o.push(Copy::P(d, s)); }
            else { for k in 0..words(self.g.ty(p)) { let s = if self.g.ty(a).float() && self.v[self.through(a) as usize] == NOV && self.g.c(self.through(a)).is_none() { self.val(a); self.w(a, k) } else { self.w(a, k) }; o.push(Copy::W(d, k, Self::zero(s))); } }
        }
        o
    }
    /// A node that is usually folded into its user gets a value of its own.
    fn val(&mut self, n: N) {
        let n = self.through(n);
        if self.v[n as usize] != NOV { return; }
        let t = self.g.ty(n);
        let d = self.f.val(words(t));
        if matches!(self.g.op(n), gir::Op::Fneg | gir::Op::Fabs) {
            let s = self.fs(self.g.a(n, 0));
            let _ = s;
            // Only the sign changes, whatever the bits are.
            let a = self.g.a(n, 0);
            self.val(a);
            let w = words(t);
            for k in 0..w - 1 { let s = self.w(a, k); self.e(Op::Mov, (d, k, 1), &[s]); }
            let s = self.w(a, w - 1);
            let bit = if t == T::F16 { 0x8000 } else { 0x8000_0000u32 };
            let s = self.reg(s);
            if self.g.op(n) == gir::Op::Fneg { self.e(Op::Lop3(0x3c), (d, w - 1, 1), &[s, S::i(bit), S::Z]); } else { self.e(Op::Lop3(0xc0), (d, w - 1, 1), &[s, S::i(!bit), S::Z]); }
        } else if self.g.op(n) == gir::Op::Pack || matches!(self.g.op(n), gir::Op::Zext | gir::Op::Arg(_) | gir::Op::Sym(_)) { return; }
        self.v[n as usize] = d;
    }

    pub fn node(&mut self, n: N) {
        let nd = self.g.n[n as usize];
        let (a, t) = (nd.a, nd.ty);
        let at = if a[0] != NO { self.g.ty(a[0]) } else { t };
        use gir::Op as O;
        // What its users read in another way.
        match nd.op {
            O::Bits | O::Trunc if t != T::B && at != T::B => { let q = self.through(n); if matches!(self.g.op(q), O::Fneg | O::Fabs) && !t.float() { self.val(q); } return; }
            O::Within(..) | O::Const(_) => return,
            O::Fneg | O::Fabs => { if t == T::F16 { self.val(n); } return; }
            O::Pack => return,
            O::Xor if t == T::B && self.g.c(a[1]) == Some(1) => return,
            O::Zext if t == T::I64 && at == T::I32 => { return; }
            O::Zext if t == T::I64 && at != T::B => { let v = self.f.val(2); self.v[n as usize] = v; let s = self.w(a[0], 0); let s = self.reg(s); self.e(Op::Lop3(0xc0), (v, 0, 1), &[s, S::i(at.mask() as u32), S::Z]); self.e(Op::Mov, (v, 1, 1), &[S::Z]); return; }
            O::Arg(o) if words(t) == 2 => { let v = self.f.val(2); let mut i = I::new(Op::Ldc { bank: 0, x64: true }).d((v, 0, 2)); i.off = 0x380 + o as i32; self.put(i); self.v[n as usize] = v; return; }
            O::Arg(_) if t != T::B => return,
            O::Sym(k) => { if self.g.obj[k as usize].sp == gir::Sp::Global { let v = self.f.val(2); let mut i = I::new(Op::Ldc { bank: 4, x64: true }).d((v, 0, 2)); i.off = self.places[k as usize] as i32; self.put(i); self.v[n as usize] = v; } return; }
            _ => {}
        }
        // A product that only a sum needs is made by the sum.
        if matches!(nd.op, O::Mul(_) | O::Shl) && self.uses[n as usize] == 1 && self.wide(n).is_some() && self.only_sum(n) { return; }
        if nd.op == O::Fma(Rnd::Near) || !nd.op.effect() || t != T::None { self.v[n as usize] = self.f.val(words(t)); }
        let d = self.v[n as usize];
        let one = (d, 0, 1);
        match nd.op {
            O::Param(_) => unreachable!(),
            O::Arg(o) => { let s: S = R::C((0x380 + o) as u16).into(); let r = self.n(Op::Mov, 1, &[s]); let m = self.n(Op::Lop3(0xc0), 1, &[r, S::i(0xff), S::Z]); self.set(Op::Iset { cmp: 5, signed: false, x64: false, bop: 0 }, d, &[m, S::Z]); }
            O::Frame(o) => { let sp = self.sp.expect("a frame"); self.e(Op::Iadd { x64: false }, one, &[g(sp, 0, 1), S::i(o)]); if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); } }
            O::Add(_) if words(t) == 2 => {
                for (p, q) in [(a[1], a[0]), (a[0], a[1])] { if let Some((x, k, s)) = self.wide(p) { if self.uses[p as usize] == 1 || self.g.op(p) == O::Zext { let c = self.pair(q); self.op3(Op::ImadWide { signed: s }, (d, 0, 2), x, k, c); return; } } }
                let x = self.pair(a[0]);
                match self.g.c(a[1]) { Some(c) if c as i64 == c as i32 as i64 => self.e(Op::Iadd { x64: true }, (d, 0, 2), &[x, S::i(c as u32)]), _ => { let y = self.pair(a[1]); self.e(Op::Iadd { x64: true }, (d, 0, 2), &[x, y]); } }
            }
            O::Sub(_) if words(t) == 2 => { let (x, y) = (self.pair(a[0]), self.pair(a[1])); self.e(Op::Iadd { x64: true }, (d, 0, 2), &[x, y.n()]); }
            O::Add(_) => {
                for (p, q) in [(a[0], a[1]), (a[1], a[0])] {
                    if self.uses[p as usize] == 1 && matches!(self.g.op(p), O::Mul(_)) && self.v[p as usize] != NOV { continue; }
                    let _ = q;
                }
                let (x, y) = (self.w(a[0], 0), self.w(a[1], 0));
                self.op(Op::Iadd { x64: false }, one, &[x, y]);
            }
            O::Sub(_) => { let (x, y) = (self.w(a[0], 0), self.w(a[1], 0)); let y = match y.r { R::I(v) => S::i(v.wrapping_neg()), _ => self.reg(y).n() }; self.op(Op::Iadd { x64: false }, one, &[x, y]); }
            O::Mul(_) if words(t) == 2 => {
                if let Some((x, k, s)) = self.wide(n) { self.op3(Op::ImadWide { signed: s }, (d, 0, 2), x, k, S::Z); return; }
                let (al, ah, bl, bh) = (self.w(a[0], 0), self.w(a[0], 1), self.w(a[1], 0), self.w(a[1], 1));
                let t0 = self.f.val(2);
                self.op3(Op::ImadWide { signed: false }, (t0, 0, 2), al, bl, S::Z);
                let mut h = g(t0, 1, 1);
                for (x, y) in [(al, bh), (ah, bl)] { if Self::zero(x) == S::Z || Self::zero(y) == S::Z { continue; } let v = self.f.val(1); self.op3(Op::Imad, (v, 0, 1), x, y, h); h = g(v, 0, 1); }
                self.e(Op::Mov, (d, 0, 1), &[g(t0, 0, 1)]);
                self.e(Op::Mov, (d, 1, 1), &[h]);
            }
            O::Mul(_) => { let (x, y) = (self.w(a[0], 0), self.w(a[1], 0)); self.op3(Op::Imad, one, x, y, S::Z); }
            O::MulHi { s } => { let (x, y) = (self.w(a[0], 0), self.w(a[1], 0)); let t0 = self.f.val(2); self.op3(Op::ImadWide { signed: s }, (t0, 0, 2), x, y, S::Z); self.e(Op::Mov, one, &[g(t0, 1, 1)]); }
            O::And | O::Or | O::Xor if t == T::B => { let (x, y) = (self.pred(a[0]), self.pred(a[1])); self.plop(match nd.op { O::And => 0xc0, O::Or => 0xfc, _ => 0x3c }, d, &[x, y]); }
            O::And | O::Or | O::Xor => { let l = match nd.op { O::And => 0xc0, O::Or => 0xfc, _ => 0x3c }; for k in 0..words(t) { let (x, y) = (self.w(a[0], k), self.w(a[1], k)); self.op(Op::Lop3(l), (d, k, 1), &[x, y, S::Z]); } }
            O::Shl | O::Shr { .. } => {
                let k = self.w(a[1], 0);
                let sh = |right, hi, ty| Op::Shf { right, hi, ty, wrap: false };
                let s = matches!(nd.op, O::Shr { s: true });
                match (nd.op == O::Shl, words(t)) {
                    (true, 1) => { let x = self.w(a[0], 0); self.op(sh(false, false, 3), one, &[x, k, S::Z]); }
                    (true, _) => { let (l, h) = (self.w(a[0], 0), self.w(a[0], 1)); let l = self.reg(l); let k = if k.is_imm() { k } else { self.reg(k) }; let h = self.reg(h); self.e(sh(false, true, 1), (d, 1, 1), &[l, k, h]); self.e(sh(false, false, 3), (d, 0, 1), &[l, k, S::Z]); }
                    (false, 1) => { let x = if s { self.sext(a[0]) } else { self.clean(a[0]) }; let x = self.reg(x); let k = if k.is_imm() { k } else { self.reg(k) }; self.e(sh(true, true, if s { 2 } else { 3 }), one, &[S::Z, k, x]); }
                    (false, _) => { let (l, h) = (self.w(a[0], 0), self.w(a[0], 1)); let (l, h) = (self.reg(l), self.reg(h)); let k = if k.is_imm() { k } else { self.reg(k) }; self.e(sh(true, false, if s { 0 } else { 1 }), (d, 0, 1), &[l, k, h]); self.e(sh(true, true, if s { 2 } else { 3 }), (d, 1, 1), &[S::Z, k, h]); }
                }
            }
            O::Min { s } | O::Max { s } => { let x64 = words(t) == 2; let (x, y) = if x64 { (self.pair(a[0]), self.pair(a[1])) } else { (self.w(a[0], 0), self.w(a[1], 0)) }; let mut v = [x, y]; self.legal(&mut v); let mut i = I::new(Op::Imnmx { signed: s, x64 }).d((d, 0, words(t))).s(&v); if matches!(nd.op, O::Max { .. }) { i.ps[0] = P::F; } self.put(i); }
            O::Eq | O::Lt { .. } => {
                let s = matches!(nd.op, O::Lt { s: true });
                let x64 = words(at) == 2;
                let (x, y) = if x64 { (self.pair(a[0]), self.pair(a[1])) } else if s { (self.sext(a[0]), self.sext(a[1])) } else { (self.clean(a[0]), self.clean(a[1])) };
                let (mut x, mut y, mut cmp) = (x, y, if nd.op == O::Eq { 2 } else { 1 });
                if x.out() && !y.out() { std::mem::swap(&mut x, &mut y); if cmp == 1 { cmp = 4; } }
                self.set(Op::Iset { cmp, signed: s, x64, bop: 0 }, d, &[x, y]);
            }
            O::Sel if t == T::B => { let (c, x, y) = (self.pred(a[0]), self.pred(a[1]), self.pred(a[2])); self.plop(0xca, d, &[c, x, y]); }
            O::Sel => { let c = self.pred(a[0]); for x in [a[1], a[2]] { if t.float() { let q = self.through(x); if matches!(self.g.op(q), O::Fneg | O::Fabs) { self.val(q); } } } for k in 0..words(t) { let (x, y) = (Self::zero(self.w(a[1], k)), Self::zero(self.w(a[2], k))); let (x, y, c) = if x.out() && !y.out() { (y, x, c.n()) } else { (self.reg(x), y, c) }; let mut i = I::new(Op::Sel).d((d, k, 1)).s(&[x, y]); i.ps[0] = c; self.put(i); } }
            O::Zext if at == T::B => { let c = self.pred(a[0]); let mut i = I::new(Op::Sel).d(one).s(&[S::Z, S::i(1)]); i.ps[0] = c.n(); self.put(i); if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); } }
            O::Zext => { let s = self.w(a[0], 0); self.op(Op::Lop3(0xc0), one, &[s, S::i(at.mask() as u32), S::Z]); }
            O::Sext => { let s = self.sext(a[0]); let s = self.reg(s); self.e(Op::Mov, one, &[s]); if words(t) == 2 { self.e(Op::Shf { right: true, hi: true, ty: 2, wrap: false }, (d, 1, 1), &[S::Z, S::i(31), s]); } }
            O::Trunc | O::Bits => { let s = self.w(a[0], 0); let s = self.reg(s); let m = self.n(Op::Lop3(0xc0), 1, &[s, S::i(1), S::Z]); self.set(Op::Iset { cmp: 5, signed: false, x64: false, bop: 0 }, d, &[m, S::Z]); }
            O::Popc => { let mut sum = S::Z; for k in 0..words(at) { let s = self.w(a[0], k); let s = self.reg(s); let c = self.n(Op::Popc, 1, &[s]); sum = if k == 0 { c } else { self.n(Op::Iadd { x64: false }, 1, &[sum, c]) }; } self.e(Op::Mov, one, &[sum]); if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); } }
            O::Clz => {
                let lz = |l: &mut Self, s: S| { let s = l.reg(s); let f = l.n(Op::Flo { sh: true, signed: false }, 1, &[s]); l.n(Op::Imnmx { signed: false, x64: false }, 1, &[f, S::i(32)]) };
                let r = if words(at) == 2 { let (l, h) = (self.w(a[0], 0), self.w(a[0], 1)); let (l, hh) = (lz(self, l), lz(self, h)); let l = self.n(Op::Iadd { x64: false }, 1, &[l, S::i(32)]); let h = self.reg(h); let p = self.np(Op::Iset { cmp: 2, signed: false, x64: false, bop: 0 }, &[h, S::Z]); let v = self.f.val(1); let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[l, hh]); i.ps[0] = p; self.put(i); g(v, 0, 1) }
                    else { let s = self.clean(a[0]); let r = lz(self, s); if at.bits() < 32 { self.n(Op::Iadd { x64: false }, 1, &[r, S::i((at.bits() as i32 - 32) as u32)]) } else { r } };
                self.e(Op::Mov, one, &[r]);
                if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); }
            }
            O::Brev => for k in 0..words(t) { let s = self.w(a[0], words(t) - 1 - k); let s = self.reg(s); self.e(Op::Brev, (d, k, 1), &[s]); },
            O::Fadd(r) => { let (x, y) = (self.fs(a[0]), self.fs(a[1])); let (x, y) = if x.out() { (y, x) } else { (x, y) }; let mut v = [x, y]; self.legal(&mut v); let mut i = I::new(if t == T::F64 { Op::Dadd } else { Op::Fadd }).d((d, 0, words(t))).s(&v); i.off = rnd(r) as i32; self.put(i); }
            O::Fmul(r) => { let (x, y) = (self.fs(a[0]), self.fs(a[1])); let (x, y) = if x.out() { (y, x) } else { (x, y) }; let mut v = [x, y]; self.legal(&mut v); let mut i = I::new(if t == T::F64 { Op::Dmul } else { Op::Fmul }).d((d, 0, words(t))).s(&v); i.off = rnd(r) as i32; self.put(i); }
            O::Fma(r) => { let (x, y, z) = (self.fs(a[0]), self.fs(a[1]), self.fs(a[2])); let (x, y) = if x.out() { (y, x) } else { (x, y) }; let mut v = [x, y, z]; self.legal(&mut v); let mut i = I::new(if t == T::F64 { Op::Dfma } else { Op::Ffma }).d((d, 0, words(t))).s(&v); i.off = rnd(r) as i32; self.put(i); }
            O::Fmin | O::Fmax => { let (x, y) = (self.fs(a[0]), self.fs(a[1])); let (x, y) = if x.out() { (y, x) } else { (x, y) }; let less = nd.op == O::Fmin; if t == T::F64 { let (x, y) = (self.reg(x), self.reg(y)); let p = self.np(Op::Dset { cmp: if less { 1 } else { 4 }, bop: 0 }, &[x, y]); for k in 0..2 { let q = |s: S| if let R::G { v, .. } = s.r { g(v, k, 1) } else { S::Z }; let mut i = I::new(Op::Sel).d((d, k, 1)).s(&[q(x), q(y)]); i.ps[0] = p; self.put(i); } } else { let mut v = [x, y]; self.legal(&mut v); let mut i = I::new(Op::Fmnmx).d(one).s(&v); if !less { i.ps[0] = P::F; } self.put(i); } }
            O::Feq | O::Flt | O::Fle => { let (mut x, mut y) = (self.fs(a[0]), self.fs(a[1])); let mut cmp = match nd.op { O::Feq => 2, O::Flt => 1, _ => 3 }; if x.out() && !y.out() { std::mem::swap(&mut x, &mut y); cmp = match cmp { 1 => 4, 3 => 6, c => c }; } self.set(if at == T::F64 { Op::Dset { cmp, bop: 0 } } else { Op::Fset { cmp, bop: 0 } }, d, &[x, y]); }
            O::Fcvt(r) => match (at, t) {
                (T::F16, T::F32) => { self.half(a[0]); let s = self.w(a[0], 0); let s = self.reg(s); self.e(Op::HalfToF, one, &[s]); }
                (T::F32, T::F16) => { let s = self.fs(a[0]); let s = self.reg(s); self.e(Op::FToHalf { rnd: rnd(r) }, one, &[s]); }
                (T::F16, _) => { self.half(a[0]); let s = self.w(a[0], 0); let s = self.reg(s); let m = self.n(Op::HalfToF, 1, &[s]); self.e(Op::F2f { to: size(t), from: 2, rnd: 0 }, (d, 0, words(t)), &[m]); }
                // Once through a single that remembers what it cut.
                (T::F64, T::F16) => { let s = self.fs(a[0]); let x = self.n(Op::F2f { to: 2, from: 3, rnd: 3 }, 1, &[s]); let y = self.n(Op::F2f { to: 3, from: 2, rnd: 0 }, 2, &[x]); let p = self.np(Op::Dset { cmp: 13, bop: 0 }, &[S { neg: s.neg, abs: s.abs, ..s }, y]); let o = self.n(Op::Lop3(0xfc), 1, &[x, S::i(1), S::Z]); let v = self.f.val(1); let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[o, x]); i.ps[0] = p; self.put(i); self.e(Op::FToHalf { rnd: rnd(r) }, one, &[g(v, 0, 1)]); }
                _ => { let s = self.fs(a[0]); let s = self.reg(s); self.e(Op::F2f { to: size(t), from: size(at), rnd: rnd(r) }, (d, 0, words(t)), &[s]); }
            },
            O::F2i { s, r } => { let x = self.fs(a[0]); let x = self.reg(x); self.e(Op::F2i { to: size(t), from: size(at), rnd: rnd(r), signed: s }, (d, 0, words(t)), &[x]); }
            O::I2f { s, r } => { let x = if words(at) == 2 { self.pair(a[0]) } else if s { self.sext(a[0]) } else { self.clean(a[0]) }; let x = self.reg(x); self.e(Op::I2f { to: size(t), from: size(at).max(2), rnd: rnd(r), signed: s }, (d, 0, words(t)), &[x]); }
            O::Frnd(r) => { let x = self.fs(a[0]); let x = self.reg(x); self.e(Op::Frnd { size: size(t), rnd: rnd(r) }, (d, 0, words(t)), &[x]); }
            O::Approx(f) => self.approx(f, d, a[0]),
            O::Fdiv(r) => { assert!(r == Rnd::Near, "a quotient rounded in one direction"); if t == T::F64 { self.ddiv(d, a) } else { self.fdiv(d, a) } }
            O::Fsqrt(r) => { assert!(r == Rnd::Near, "a root rounded in one direction"); if t == T::F64 { self.dsqrt(d, a[0]) } else { self.fsqrt(d, a[0]) } }
            O::Sreg(r) => match r {
                Sr::Ntid(k) => self.e(Op::Mov, one, &[R::C(0x360 + 4 * k as u16).into()]),
                Sr::Nctaid(k) => self.e(Op::Mov, one, &[R::C(0x370 + 4 * k as u16).into()]),
                Sr::Warp => { let s = self.n(Op::S2r(3), 1, &[]); let s = self.n(Op::Shf { right: true, hi: true, ty: 3, wrap: false }, 1, &[S::Z, S::i(8), s]); self.e(Op::Lop3(0xc0), one, &[s, S::i(0x7f), S::Z]); }
                Sr::Tid(k) => self.e(Op::S2r(0x21 + k), one, &[]), Sr::Ctaid(k) => self.e(Op::S2r(0x25 + k), one, &[]),
                Sr::Lane => self.e(Op::S2r(0), one, &[]), Sr::LtMask => self.e(Op::S2r(0x39), one, &[]),
            },
            O::Load { sp, r } => self.load(d, t, a[0], sp, Mo::Weak, (r, self.g.reg[r as usize].still)),
            O::ALoad { sp } => self.load(d, t, a[0], sp, Mo::Gpu, (u32::MAX, false)),
            O::Store { sp, r } => self.store(a, sp, Mo::Weak, (r, false)),
            O::AStore { sp } => self.store(a, sp, Mo::Gpu, (u32::MAX, false)),
            O::Atom { sp, op } => {
                let vt = self.g.ty(a[1]);
                let (b, off) = self.address(a[0], sp);
                let x = if words(vt) == 2 { self.pair(a[1]) } else { let s = self.w(a[1], 0); self.reg(s) };
                let (k, signed) = match op { gir::At::Add => (0, false), gir::At::Min => (1, false), gir::At::Max => (2, false), gir::At::SMin => (1, true), gir::At::SMax => (2, true), gir::At::And => (5, false), gir::At::Or => (6, false), gir::At::Xor => (7, false), gir::At::Xchg => (8, false) };
                let mut i = I::new(Op::Atom { sp: space(sp), op: k, x64: words(vt) == 2, signed, mo: Mo::Gpu, float: false }).s(&[b, x]);
                if t != T::None { i = i.d((d, 0, words(t))); }
                i.off = off; i.reg = (u32::MAX, false);
                self.put(i);
            }
            O::Cas { sp } => { let vt = self.g.ty(a[1]); let (b, off) = self.address(a[0], sp); let q = |l: &mut Self, n: N| if words(vt) == 2 { l.pair(n) } else { let s = l.w(n, 0); l.reg(s) }; let (x, y) = (q(self, a[1]), q(self, a[2])); let mut i = I::new(Op::Cas { sp: space(sp), x64: words(vt) == 2, mo: Mo::Gpu }).d((d, 0, words(t))).s(&[b, x, y]); i.off = off; i.reg = (u32::MAX, false); self.put(i); }
            O::Meet { warp: false } => { self.f.bars = true; self.put(I::new(Op::Bar)); }
            O::Meet { warp: true } => { self.put(I::new(Op::WarpSync).s(&[S::i(!0)])); }
            O::Fence { sys } => { self.put(I::new(Op::Membar { sc: sys, sys })); self.put(I::new(Op::Errbar)); self.put(I::new(Op::Ivall)); }
            O::Ballot => { let p = self.pred(a[0]); let mut i = I::new(Op::Vote { op: 1 }).d(one); i.ps[0] = p; self.put(i); if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); } }
            O::Shuffle => { let l = self.w(a[1], 0); let l = if l.is_imm() { l } else { self.reg(l) }; if t.float() { let q = self.through(a[0]); if matches!(self.g.op(q), O::Fneg | O::Fabs) { self.val(q); } } for k in 0..words(t) { let x = self.w(a[0], k); let x = self.reg(x); self.e(Op::Shfl { op: 0 }, (d, k, 1), &[x, l, S::i(31)]); } }
            O::Same => { let x64 = words(at) == 2; let x = if x64 { self.pair(a[0]) } else { let s = self.w(a[0], 0); self.reg(s) }; self.e(Op::Match { x64 }, one, &[x]); if words(t) == 2 { self.e(Op::Mov, (d, 1, 1), &[S::Z]); } }
            O::Trap => self.put(I::new(Op::Trap)),
            O::Div { .. } | O::Rem { .. } | O::Const(_) | O::Fneg | O::Fabs | O::Within(..) | O::Pack | O::Sym(_) => panic!("{}: {:?} is still here", self.g.name, nd.op),
        }
    }
    fn half(&mut self, n: N) { let q = self.through(n); if matches!(self.g.op(q), gir::Op::Fneg | gir::Op::Fabs) { self.val(q); } }
    fn op3(&mut self, op: Op, d: (V, u8, u8), a: S, b: S, c: S) {
        let (a, b, c) = (Self::zero(a), Self::zero(b), Self::zero(c));
        let (a, b) = if a.out() && !b.out() { (b, a) } else { (a, b) };
        let a = self.reg(a);
        let (b, c) = if b.out() && c.out() { (b, self.reg(c)) } else { (b, c) };
        self.e(op, d, &[a, b, c]);
    }
    /// Two factors of 32 bits of a product of 64, and whether they have a sign.
    fn wide(&self, n: N) -> Option<(S, S, bool)> {
        use gir::Op as O;
        let g = self.g;
        if g.ty(n) != T::I64 { return None; }
        let small = |x: N| match g.op(x) { O::Zext if g.ty(g.a(x, 0)) == T::I32 => Some(self.w32(g.a(x, 0))?), O::Const(c) if c <= u32::MAX as u64 => Some(S::i(c as u32)), _ => None };
        match g.op(n) {
            O::Mul(_) => {
                if let (Some(a), Some(b)) = (small(g.a(n, 0)), small(g.a(n, 1))) { return Some((a, b, false)); }
                let (x, k) = (g.a(n, 0), g.c(g.a(n, 1))?);
                if g.op(x) == O::Sext && g.ty(g.a(x, 0)) == T::I32 && k <= i32::MAX as u64 { return Some((self.w32(g.a(x, 0))?, S::i(k as u32), true)); }
                None
            }
            O::Shl => { let k = g.c(g.a(n, 1))?; let x = g.a(n, 0); if k > 30 { return None; } if g.op(x) == O::Sext && g.ty(g.a(x, 0)) == T::I32 { return Some((self.w32(g.a(x, 0))?, S::i(1 << k), true)); } if g.c(x).is_some() { return None; } small(x).map(|x| (x, S::i(1 << k), false)) }
            O::Zext => small(n).map(|x| (x, S::i(1), false)),
            _ => None,
        }
    }
    fn w32(&self, n: N) -> Option<S> { let q = self.through(n); if self.v[q as usize] == NOV && !matches!(self.g.op(q), gir::Op::Const(_) | gir::Op::Arg(_) | gir::Op::Sym(_)) { return Some(S::Z); } Some(self.w(n, 0)) }
    fn only_sum(&self, n: N) -> bool { self.sums.as_ref().is_some_and(|s| s[n as usize]) }
    /// The value with zeros above its type.
    fn clean(&mut self, n: N) -> S { let t = self.g.ty(n); let s = self.w(n, 0); if t.bits() >= 32 { return s; } if let R::I(x) = s.r { return S::i(x & t.mask() as u32); } let s = self.reg(s); self.n(Op::Lop3(0xc0), 1, &[s, S::i(t.mask() as u32), S::Z]) }
    fn sext(&mut self, n: N) -> S { let t = self.g.ty(n); let s = self.w(n, 0); if t.bits() >= 32 { return s; } let k = 32 - t.bits(); if let R::I(x) = s.r { return S::i(((x << k) as i32 >> k) as u32); } let s = self.reg(s); let u = self.n(Op::Shf { right: false, hi: false, ty: 3, wrap: false }, 1, &[s, S::i(k), S::Z]); self.n(Op::Shf { right: true, hi: true, ty: 2, wrap: false }, 1, &[S::Z, S::i(k), u]) }

    fn load(&mut self, d: V, t: T, a: N, sp: gir::Sp, mo: Mo, reg: (u32, bool)) {
        let (b, off) = self.address(a, sp);
        let ty = match t { T::I8 | T::B => 0, T::I16 | T::F16 => 2, T::I64 | T::F64 => 5, _ => 4 };
        let r = if t == T::B { self.f.val(1) } else { d };
        let mut i = I::new(Op::Ld { sp: space(sp), ty, mo }).d((r, 0, words(t).max(1))).s(&[b]);
        i.off = off; i.reg = reg;
        self.put(i);
        if t == T::B { self.set(Op::Iset { cmp: 5, signed: false, x64: false, bop: 0 }, d, &[g(r, 0, 1), S::Z]); }
    }
    fn store(&mut self, a: [N; 3], sp: gir::Sp, mo: Mo, reg: (u32, bool)) {
        let t = self.g.ty(a[1]);
        let (b, off) = self.address(a[0], sp);
        if t.float() { let q = self.through(a[1]); if matches!(self.g.op(q), gir::Op::Fneg | gir::Op::Fabs) { self.val(q); } }
        let x = if words(t) == 2 { self.pair(a[1]) } else if t == T::B { let p = self.pred(a[1]); let v = self.f.val(1); let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[S::Z, S::i(1)]); i.ps[0] = p.n(); self.put(i); g(v, 0, 1) } else { let s = self.w(a[1], 0); self.reg(s) };
        let mut i = I::new(Op::St { sp: space(sp), ty: match t.bytes() { 1 => 0, 2 => 2, 8 => 5, _ => 4 }, mo }).s(&[b, x]);
        i.off = off; i.reg = reg;
        self.put(i);
    }

    fn approx(&mut self, f: gir::Fn1, d: V, a: N) {
        let x = self.fs(a);
        let x = self.reg(x);
        let k = match f { gir::Fn1::Cos => 0, gir::Fn1::Sin => 1, gir::Fn1::Exp2 => 2, gir::Fn1::Log2 => 3, gir::Fn1::Rcp => 4, gir::Fn1::Rsq => 5 };
        // The circle has the length one.
        let x = if k < 2 { self.n(Op::Fmul, 1, &[x, S::f(std::f32::consts::FRAC_1_PI / 2.0)]) } else { x };
        self.e(Op::Mufu(k), (d, 0, 1), &[x]);
    }

    /// A block that is rarely run: `f` fills it, and where `p` holds for a lane what it returns replaces `d`.
    fn rare(&mut self, p: P, d: V, w: u8, f: impl FnOnce(&mut Self) -> V) {
        let any = self.f.val(0);
        let mut i = I::new(Op::Vote { op: 1 });
        i.ps[0] = p; i.pd = Some(any);
        self.put(i);
        let from = self.cur;
        self.f.b.push(Block::default());
        let cold = self.f.b.len() - 1;
        self.f.b.push(Block::default());
        let on = self.f.b.len() - 1;
        let mut i = I::new(Op::Bra); i.g = P::v(any); i.tgt = Some(cold); self.put(i);
        let mut i = I::new(Op::Bra); i.tgt = Some(on); self.put(i);
        let _ = from;
        let kept = std::mem::take(&mut self.kept);
        self.cur = cold;
        self.cold.push(cold);
        let v = f(self);
        for k in 0..w { let mut i = I::new(Op::Sel).d((d, k, 1)).s(&[g(v, k, 1), g(d, k, 1)]); i.ps[0] = p; self.put(i); }
        let mut i = I::new(Op::Bra); i.tgt = Some(on); self.put(i);
        self.kept = kept;
        self.f.follow.push((from, on));
        self.cur = on;
    }
    fn fdiv(&mut self, d: V, a: [N; 3]) {
        let (x, y) = (self.fs(a[0]), self.fs(a[1]));
        let (x, y) = (self.reg(x), self.reg(y));
        let ma = |l: &mut Self, a: S, b: S, c: S| l.n(Op::Ffma, 1, &[a, b, c]);
        let r = self.n(Op::Mufu(4), 1, &[y]);
        let e = ma(self, y.n(), r, S::f(1.0));
        let r = ma(self, r, e, r);
        let q = self.n(Op::Fmul, 1, &[x, r]);
        let m = ma(self, y.n(), q, x);
        let q = ma(self, r, m, q);
        let m = ma(self, y.n(), q, x);
        self.e(Op::Ffma, (d, 0, 1), &[r, m, q]);
        let p = self.np(Op::Fchk, &[x, y]);
        self.rare(p, d, 1, |l| {
            // Doubles have room for every quotient; what is no number, zero or without end is answered by one product.
            let (a, b) = (l.n(Op::F2f { to: 3, from: 2, rnd: 0 }, 2, &[x]), l.n(Op::F2f { to: 3, from: 2, rnd: 0 }, 2, &[y]));
            let one = l.two(1.0);
            let q = l.dquot(a, b, one);
            let q = l.n(Op::F2f { to: 2, from: 3, rnd: 0 }, 1, &[q]);
            let odd = |l: &mut Self, s: S| { let s = l.n(Op::Fmul, 1, &[S { neg: false, abs: true, ..s }, S::f(1.0)]); let z = l.np(Op::Fset { cmp: 2, bop: 0 }, &[s, S::Z]); let i = l.np(Op::Fset { cmp: 9 + 5, bop: 0 }, &[s, S::i(0x7f80_0000)]); let o = l.f.val(0); l.plop(0xfc, o, &[z, i]); P::v(o) };
            let (oa, ob) = (odd(l, x), odd(l, y));
            let (rb, ab) = (l.n(Op::Mufu(4), 1, &[y]), l.n(Op::Fmul, 1, &[x, y]));
            let arb = l.n(Op::Fmul, 1, &[x, rb]);
            let (v, w) = (l.f.val(1), l.f.val(1));
            let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[ab, q]); i.ps[0] = oa; l.put(i);
            let mut i = I::new(Op::Sel).d((w, 0, 1)).s(&[arb, g(v, 0, 1)]); i.ps[0] = ob; l.put(i);
            w
        });
    }
    fn two(&mut self, x: f64) -> S { let c = x.to_bits(); let v = self.f.val(2); for k in 0..2 { self.e(Op::Mov, (v, k, 1), &[S::i((c >> (32 * k)) as u32)]); } g(v, 0, 2) }
    /// A quotient of doubles whose exponents are far from the ends.
    fn dquot(&mut self, a: S, b: S, one: S) -> S {
        let hi = |s: S| if let R::G { v, .. } = s.r { S { r: R::G { v, w: 1, n: 1 }, ..s } } else { s };
        let y = self.f.val(2);
        self.e(Op::Mov, (y, 0, 1), &[S::i(1)]);
        self.e(Op::Mufu(6), (y, 1, 1), &[hi(b)]);
        let ma = |l: &mut Self, a: S, b: S, c: S| l.n(Op::Dfma, 2, &[a, b, c]);
        let y = g(y, 0, 2);
        let e = ma(self, b.n(), y, one);
        let e = ma(self, e, e, e);
        let y = ma(self, y, e, y);
        let e = ma(self, b.n(), y, one);
        let y = ma(self, y, e, y);
        let q = self.n(Op::Dmul, 2, &[a, y]);
        let r = ma(self, b.n(), q, a);
        ma(self, y, r, q)
    }
    fn ddiv(&mut self, d: V, a: [N; 3]) {
        let (x, y) = (self.fs(a[0]), self.fs(a[1]));
        let one = self.two(1.0);
        let q = self.dquot(x, y, one);
        if let R::G { v, .. } = q.r { for k in 0..2 { self.e(Op::Mov, (d, k, 1), &[g(v, k, 1)]); } }
        // Exponents of both between -500 and 500, or the rare way.
        let far = |l: &mut Self, s: S| { let R::G { v, .. } = s.r else { return P::T }; let e = l.n(Op::Shf { right: true, hi: true, ty: 3, wrap: false }, 1, &[S::Z, S::i(20), g(v, 1, 1)]); let e = l.n(Op::Lop3(0xc0), 1, &[e, S::i(0x7ff), S::Z]); let e = l.n(Op::Iadd { x64: false }, 1, &[e, S::i((-523i32) as u32)]); l.np(Op::Iset { cmp: 4, signed: false, x64: false, bop: 0 }, &[e, S::i(1000)]) };
        let (fa, fb) = (far(self, x), far(self, y));
        let p = self.f.val(0);
        self.plop(0xfc, p, &[fa, fb]);
        self.rare(P::v(p), d, 2, |l| {
            // Each operand is brought to an exponent near zero by exact products; the factor goes onto the quotient in two
            // steps, of which only the last one rounds.
            let near = |l: &mut Self, s: S| -> (S, S) {
                let R::G { v, .. } = s.r else { panic!() };
                let (big, up) = (l.two(2f64.powi(54)), S::i(0x7ff));
                let sc = l.n(Op::Dmul, 2, &[s, big]);
                let R::G { v: sv, .. } = sc.r else { panic!() };
                let ex = |l: &mut Self, v: V| { let e = l.n(Op::Shf { right: true, hi: true, ty: 3, wrap: false }, 1, &[S::Z, S::i(20), g(v, 1, 1)]); l.n(Op::Lop3(0xc0), 1, &[e, up, S::Z]) };
                let (e0, e1) = (ex(l, v), ex(l, sv));
                let small = l.np(Op::Iset { cmp: 2, signed: false, x64: false, bop: 0 }, &[e0, S::Z]);
                let e1 = l.n(Op::Iadd { x64: false }, 1, &[e1, S::i(-54i32 as u32)]);
                let pick = |l: &mut Self, a: S, b: S| { let v = l.f.val(1); let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[a, b]); i.ps[0] = small; l.put(i); g(v, 0, 1) };
                let e = pick(l, e1, e0);
                let (lo, hi) = (pick(l, g(sv, 0, 1), g(v, 0, 1)), pick(l, g(sv, 1, 1), g(v, 1, 1)));
                let m = l.f.val(2);
                l.e(Op::Mov, (m, 0, 1), &[lo]);
                let h = l.n(Op::Lop3(0xc0), 1, &[hi, S::i(0x800f_ffff), S::Z]);
                l.e(Op::Lop3(0xfc), (m, 1, 1), &[h, S::i(0x3ff0_0000), S::Z]);
                (S { neg: s.neg, abs: s.abs, r: R::G { v: m, w: 0, n: 2 } }, e)
            };
            let ((ma, ea), (mb, eb)) = (near(l, x), near(l, y));
            let one = l.two(1.0);
            let q = l.dquot(ma, mb, one);
            let e = l.n(Op::Iadd { x64: false }, 1, &[ea, eb.n()]);
            // The quotient times 2^e in two factors; what falls below the normal numbers is rounded by the last one, whose
            // operand is exact only with the sticky bit of the first.
            let e = l.n(Op::Imnmx { signed: true, x64: false }, 1, &[e, S::i(2100)]);
            let mut i = I::new(Op::Imnmx { signed: true, x64: false }); let v = l.f.val(1); i = i.d((v, 0, 1)).s(&[e, S::i(-2100i32 as u32)]); i.ps[0] = P::F; l.put(i); let e = g(v, 0, 1);
            let h = l.n(Op::Shf { right: true, hi: true, ty: 2, wrap: false }, 1, &[S::Z, S::i(1), e]);
            let k = l.n(Op::Iadd { x64: false }, 1, &[e, h.n()]);
            let pow = |l: &mut Self, e: S| { let v = l.f.val(2); l.e(Op::Mov, (v, 0, 1), &[S::Z]); let e = l.n(Op::Iadd { x64: false }, 1, &[e, S::i(1023)]); let z = l.n(Op::Imnmx { signed: true, x64: false }, 1, &[e, S::i(2046)]); let w = l.f.val(1); let mut i = I::new(Op::Imnmx { signed: true, x64: false }).d((w, 0, 1)).s(&[z, S::i(1)]); i.ps[0] = P::F; l.put(i); l.e(Op::Shf { right: false, hi: false, ty: 3, wrap: false }, (v, 1, 1), &[g(w, 0, 1), S::i(20), S::Z]); g(v, 0, 2) };
            let (p1, p2) = (pow(l, h), pow(l, k));
            let f = l.n(Op::Dmul, 2, &[q, p1]);
            let r = l.n(Op::Dmul, 2, &[f, p2]);
            let odd = |l: &mut Self, s: S| { let s = S { neg: false, abs: true, ..s }; let z = l.np(Op::Dset { cmp: 2, bop: 0 }, &[s, S::Z]); let inf = l.two(f64::INFINITY); let i = l.np(Op::Dset { cmp: 14, bop: 0 }, &[s, inf]); let o = l.f.val(0); l.plop(0xfc, o, &[z, i]); P::v(o) };
            let (oa, ob) = (odd(l, x), odd(l, y));
            let hi = |s: S| if let R::G { v, .. } = s.r { S { r: R::G { v, w: 1, n: 1 }, ..s } } else { s };
            let rb = l.f.val(2);
            l.e(Op::Mov, (rb, 0, 1), &[S::Z]);
            l.e(Op::Mufu(6), (rb, 1, 1), &[hi(y)]);
            let ab = l.n(Op::Dmul, 2, &[x, y]);
            let arb = l.n(Op::Dmul, 2, &[x, g(rb, 0, 2)]);
            let (v, w) = (l.f.val(2), l.f.val(2));
            for k in 0..2 { let q = |s: S| if let R::G { v, .. } = s.r { g(v, k, 1) } else { s }; let mut i = I::new(Op::Sel).d((v, k, 1)).s(&[q(ab), q(r)]); i.ps[0] = oa; l.put(i); let mut i = I::new(Op::Sel).d((w, k, 1)).s(&[q(arb), g(v, k, 1)]); i.ps[0] = ob; l.put(i); }
            w
        });
    }
    fn fsqrt(&mut self, d: V, a: N) {
        let x = self.fs(a);
        let x = self.reg(x);
        let root = |l: &mut Self, x: S, d: V| {
            let y = l.n(Op::Mufu(5), 1, &[x]);
            let s = l.n(Op::Fmul, 1, &[x, y]);
            let h = l.n(Op::Fmul, 1, &[y, S::f(0.5)]);
            let r = l.n(Op::Ffma, 1, &[s.n(), s, x]);
            l.e(Op::Ffma, (d, 0, 1), &[r, h, s]);
        };
        root(self, x, d);
        let b = if x.neg || x.abs { self.n(Op::Fmul, 1, &[x, S::f(1.0)]) } else { x };
        let t = self.n(Op::Iadd { x64: false }, 1, &[b, S::i(0xf300_0000)]);
        let p = self.np(Op::Iset { cmp: 4, signed: false, x64: false, bop: 0 }, &[t, S::i(0x727f_ffff)]);
        self.rare(p, d, 1, |l| {
            let up = l.n(Op::Fmul, 1, &[x, S::f(18446744073709551616.0)]);
            let r = l.f.val(1);
            root(l, up, r);
            let r = l.n(Op::Fmul, 1, &[g(r, 0, 1), S::f(1.0 / 4294967296.0)]);
            // Zero and what has no end are their own roots; numbers below zero have none.
            let z = l.np(Op::Fset { cmp: 2, bop: 0 }, &[x, S::Z]);
            let i = l.np(Op::Fset { cmp: 2, bop: 0 }, &[x, S::i(0x7f80_0000)]);
            let own = l.f.val(0); l.plop(0xfc, own, &[z, i]);
            let bad = l.np(Op::Fset { cmp: 14, bop: 0 }, &[x, S::Z]);
            let bad = bad.n();
            let v0 = l.n(Op::Fmul, 1, &[x, S::f(1.0)]);
            let nan = l.reg(S::i(0x7fc0_0000));
            let (v, w) = (l.f.val(1), l.f.val(1));
            // Large numbers are taken as they are.
            let big = l.np(Op::Fset { cmp: 4, bop: 0 }, &[x, S::f(1.0)]);
            let r1 = l.f.val(1); root(l, x, r1);
            let q = l.f.val(1); let mut i = I::new(Op::Sel).d((q, 0, 1)).s(&[g(r1, 0, 1), r]); i.ps[0] = big; l.put(i);
            let mut i = I::new(Op::Sel).d((v, 0, 1)).s(&[nan, g(q, 0, 1)]); i.ps[0] = bad; l.put(i);
            let mut i = I::new(Op::Sel).d((w, 0, 1)).s(&[v0, g(v, 0, 1)]); i.ps[0] = P::v(own); l.put(i);
            w
        });
    }
    fn dsqrt(&mut self, _: V, _: N) { panic!("{}: the root of a double", self.g.name) }
}
fn space(s: gir::Sp) -> Sp { match s { gir::Sp::Global => Sp::Global, gir::Sp::Shared => Sp::Shared, gir::Sp::Private => Sp::Local } }
