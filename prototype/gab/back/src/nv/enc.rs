//! The 128 bits of each instruction, for SM 12.0. The places of the fields follow the open compiler NAK of Mesa
//! (MIT), checked against `nvdisasm`.
use super::ir::*;

pub struct W(pub u128);
impl W {
    fn f(&mut self, at: u32, n: u32, v: u64) -> &mut W {
        let m = ((1u128 << n) - 1) << at;
        self.0 = self.0 & !m | (v as u128) << at & m;
        self
    }
}

/// What the scheduler decided about one instruction.
#[derive(Clone, Copy, Debug)]
pub struct Ctl { pub delay: u8, pub wr: u8, pub rd: u8, pub wait: u8 }
impl Default for Ctl { fn default() -> Ctl { Ctl { delay: 1, wr: 7, rd: 7, wait: 0 } } }

fn reg(s: S) -> u64 { match s.r { R::Z => 255, R::G { v, w, .. } => v as u64 + w as u64, R::I(_) | R::C(_) => panic!("a number where a register stands") } }

fn alu(w: &mut W, op: u64, i: &I, a: Option<S>, b: Option<S>, c: Option<S>) {
    w.f(16, 8, i.d.map_or(255, |d| d.0 as u64 + d.1 as u64));
    if let Some(a) = a { w.f(24, 8, reg(a)).f(72, 1, a.neg as u64).f(73, 1, a.abs as u64); }
    let low = |w: &mut W, c: S| { w.f(64, 8, reg(c)).f(74, 1, c.abs as u64).f(75, 1, c.neg as u64); };
    let mid = |w: &mut W, b: S| { w.f(32, 8, reg(b)).f(62, 1, b.abs as u64).f(63, 1, b.neg as u64); };
    let bank = |w: &mut W, x: S, o: u16| { w.f(38, 16, o as u64).f(54, 5, 0).f(62, 1, x.abs as u64).f(63, 1, x.neg as u64); };
    let form = match (b, c) {
        (b, Some(x @ S { r: R::C(o), .. })) => { bank(w, x, o); if let Some(b) = b { low(w, b); } 3 }
        (Some(x @ S { r: R::C(o), .. }), c) => { bank(w, x, o); if let Some(c) = c { low(w, c); } 5 }
        (b, Some(S { r: R::I(x), neg, abs })) => { assert!(!neg && !abs); w.f(32, 32, x as u64); if let Some(b) = b { low(w, b); } 2 }
        (Some(S { r: R::I(x), neg, abs }), c) => { assert!(!neg && !abs); w.f(32, 32, x as u64); if let Some(c) = c { low(w, c); } 4 }
        (b, c) => { if let Some(b) = b { mid(w, b); } if let Some(c) = c { low(w, c); } 1 }
    };
    w.f(0, 9, op).f(9, 3, form);
}

fn pr(w: &mut W, at: u32, p: P, not: u32) { w.f(at, 3, p.v.map_or(7, |v| v as u64)).f(not, 1, p.not as u64); }
fn pd(w: &mut W, at: u32, p: Option<V>) { w.f(at, 3, p.map_or(7, |v| v as u64)); }

fn mem(w: &mut W, i: &I, sp: Sp, ty: u8, mo: Mo) {
    w.f(24, 8, reg(i.s[0]));
    w.f(40, 24, i.off as i64 as u64).f(73, 3, ty as u64);
    if matches!(sp, Sp::Global | Sp::Generic) {
        // The address has 64 bits, `desc[UR4]` holds the rest.
        w.f(72, 1, 1).f(90, 2, 3).f(84, 3, 1).f(77, 4, order(mo));
    }
}
fn order(mo: Mo) -> u64 { match mo { Mo::Weak => 0, Mo::Constant => 4, Mo::Gpu => 7, Mo::Sys => 10 } }
fn data(i: &I) -> u64 { i.d.map_or(255, |d| d.0 as u64 + d.1 as u64) }

pub fn encode(i: &I, c: Ctl, at: usize, place: &dyn Fn(usize) -> usize) -> u128 {
    let mut x = W(0);
    let w = &mut x;
    let [a, b, cc] = i.s;
    match i.op {
        Op::Mov => { alu(w, 2, i, None, Some(a), None); w.f(72, 4, 15); }
        Op::Iadd { x64 } => { alu(w, 0x35, i, Some(a), Some(b), None); w.f(64, 32, 0x078e_0000).f(72, 1, a.neg as u64).f(73, 1, x64 as u64); }
        Op::Imad => { alu(w, 0x24, i, Some(a), Some(b), Some(cc)); w.f(73, 1, 1).f(81, 3, 7).f(87, 4, 15); }
        Op::ImadWide { signed } => { alu(w, 0x25, i, Some(a), Some(b), Some(cc)); w.f(73, 1, signed as u64).f(81, 3, 7).f(87, 4, 15); }
        Op::ImadHi { signed } => { alu(w, 0x27, i, Some(a), Some(b), Some(cc)); w.f(73, 1, signed as u64).f(81, 3, 7).f(87, 4, 15); }
        Op::Lea { sh } => { alu(w, 0x11, i, Some(a), Some(b), Some(S::Z)); w.f(75, 5, sh as u64); pd(w, 81, i.pd); w.f(87, 4, 15); }
        Op::LeaHi { sh } => { alu(w, 0x11, i, Some(a), Some(b), Some(cc)); w.f(74, 1, 1).f(75, 5, sh as u64).f(80, 1, 1).f(81, 3, 7); pr(w, 87, i.ps[0], 90); }
        Op::Shf { right, hi, ty, wrap } => { alu(w, 0x19, i, Some(a), Some(b), Some(cc)); w.f(73, 2, ty as u64).f(75, 1, wrap as u64).f(76, 1, right as u64).f(80, 1, hi as u64); }
        Op::Lop3(l) => { alu(w, 0x12, i, Some(a), Some(b), Some(cc)); w.f(72, 8, l as u64).f(80, 1, 0).f(81, 3, 7).f(87, 4, 15); }
        Op::Iset { cmp, signed, x64, bop } => {
            alu(w, 0x0c, i, Some(a), Some(b), None); w.f(16, 8, 255).f(68, 4, 7).f(73, 1, signed as u64).f(74, 2, bop as u64).f(76, 3, cmp as u64).f(80, 1, x64 as u64);
            // The destination of the word is unused; the bits of the second source end at 63.
            w.f(16, 8, 0); pd(w, 81, i.pd); pd(w, 84, None); pr(w, 87, i.ps[0], 90);
        }
        Op::Imnmx { signed, x64 } => { alu(w, 0x17, i, Some(a), Some(b), None); w.f(73, 1, signed as u64).f(74, 1, x64 as u64).f(77, 4, 15).f(81, 6, 63); pr(w, 87, i.ps[0], 90); }
        Op::Fadd => { if b.out() { alu(w, 0x21, i, Some(a), None, Some(b)) } else { alu(w, 0x21, i, Some(a), Some(b), None) } }
        Op::Fmul => { alu(w, 0x20, i, Some(a), Some(b), None); w.f(84, 3, 4); }
        Op::Ffma => alu(w, 0x23, i, Some(a), Some(b), Some(cc)),
        Op::Fmnmx => { alu(w, 0x09, i, Some(a), Some(b), None); pr(w, 87, i.ps[0], 90); }
        Op::Fset { cmp, bop } => { alu(w, 0x0b, i, Some(a), Some(b), None); w.f(16, 8, 0).f(74, 2, bop as u64).f(76, 4, cmp as u64); pd(w, 81, i.pd); pd(w, 84, None); pr(w, 87, i.ps[0], 90); }
        Op::Dset { cmp, bop } => { alu(w, 0x2a, i, Some(a), Some(b), None); w.f(16, 8, 0).f(74, 2, bop as u64).f(76, 4, cmp as u64); pd(w, 81, i.pd); pd(w, 84, None); pr(w, 87, i.ps[0], 90); }
        Op::Dadd => alu(w, 0x29, i, Some(a), None, Some(b)),
        Op::Dmul => alu(w, 0x28, i, Some(a), Some(b), None),
        Op::Dfma => alu(w, 0x2b, i, Some(a), Some(b), Some(cc)),
        Op::Sel => { alu(w, 0x07, i, Some(a), Some(b), None); pr(w, 87, i.ps[0], 90); }
        Op::Plop3(l) => {
            w.f(0, 12, 0x81c).f(64, 3, l as u64 & 7).f(72, 5, l as u64 >> 3);
            pr(w, 87, i.ps[0], 90); pr(w, 77, i.ps[1], 80); pr(w, 68, i.ps[2], 71); pd(w, 81, i.pd); pd(w, 84, None);
        }
        Op::Popc => alu(w, 0x109, i, None, Some(a), None),
        Op::Flo { sh, signed } => { alu(w, 0x100, i, None, Some(a), None); w.f(73, 1, signed as u64).f(74, 1, sh as u64).f(81, 3, 7); }
        Op::Brev => alu(w, 0x101, i, None, Some(a), None),
        Op::Mufu(k) => { alu(w, 0x108, i, None, Some(a), None); w.f(74, 6, k as u64); }
        Op::Fchk => { alu(w, 0x102, i, Some(a), Some(b), None); w.f(16, 8, 0); w.f(0, 12, 0x302); pd(w, 81, i.pd); }
        Op::F2f { to, from, rnd } => { alu(w, if to == 3 || from == 3 { 0x110 } else { 0x104 }, i, None, Some(a), None); w.f(75, 2, to as u64).f(78, 2, rnd as u64).f(84, 2, from as u64); }
        Op::F2i { to, from, rnd, signed } => {
            let wide = to == 3 || from == 3;
            alu(w, if wide { 0x111 } else { 0x105 }, i, None, Some(a), None); w.f(72, 1, signed as u64).f(75, 2, to as u64).f(77, 1, !wide as u64).f(78, 2, rnd as u64).f(84, 2, from as u64);
        }
        Op::I2f { to, from, rnd, signed } => { alu(w, if to == 3 || from == 3 { 0x112 } else { 0x106 }, i, None, Some(a), None); w.f(74, 1, signed as u64).f(75, 2, to as u64).f(78, 2, rnd as u64).f(84, 2, from as u64); }
        Op::Frnd { size, rnd } => { alu(w, if size == 3 { 0x113 } else { 0x107 }, i, None, Some(a), None); w.f(75, 2, size as u64).f(78, 2, rnd as u64).f(84, 2, size as u64); }
        Op::HalfToF => { w.0 = 0x4100_20000000ff000230; w.f(16, 8, data(i)).f(32, 8, reg(a)); }
        Op::FToHalf { rnd } => { alu(w, 0x3e, i, Some(S::Z), Some(a), Some(S::Z)); w.f(79, 2, rnd as u64); }
        Op::Ldc { bank, x64 } => { w.f(0, 12, 0xb82).f(16, 8, data(i)).f(24, 8, reg(a)).f(38, 16, i.off as u64).f(54, 5, bank as u64).f(73, 3, if x64 { 5 } else { 4 }); }
        Op::Desc => { w.0 = 0x0800_0a00_00000000_ff0477ac | (0x358u128 >> 2) << 40; w.0 = 0x0008000a00_u128 << 64 | 0x00006b00ff0477ac; }
        Op::S2r(k) => { w.f(0, 12, 0x919).f(16, 8, data(i)).f(72, 8, k as u64); }
        Op::Cs2r(k) => { w.f(0, 12, 0x805).f(16, 8, data(i)).f(72, 8, k as u64); }
        Op::Ld { sp, ty, mo } => {
            mem(w, i, sp, ty, mo); w.f(16, 8, data(i));
            match sp {
                Sp::Global => { w.f(0, 12, 0x981).f(32, 8, 4).f(81, 3, 7); }
                Sp::Generic => { w.f(0, 12, 0x980).f(32, 8, 4); }
                Sp::Local => { w.f(0, 12, 0x983).f(84, 3, 1); }
                Sp::Shared => { w.f(0, 12, 0x984); }
            }
        }
        Op::St { sp, ty, mo } => {
            mem(w, i, sp, ty, mo); w.f(32, 8, reg(b));
            match sp {
                Sp::Global => { w.f(0, 12, 0x986).f(64, 8, 4); }
                Sp::Generic => { w.f(0, 12, 0x985).f(64, 8, 4); }
                Sp::Local => { w.f(0, 12, 0x387).f(84, 3, 1); }
                Sp::Shared => { w.f(0, 12, 0x388); }
            }
        }
        Op::Atom { sp, op, x64, signed, mo, float } => {
            w.f(16, 8, data(i)).f(24, 8, reg(a)).f(32, 8, reg(b));
            let ty = if float { if x64 { 15 } else { 12 } } else { x64 as u64 * 2 + signed as u64 };
            if sp == Sp::Shared { w.f(0, 12, 0x38c).f(40, 24, i.off as i64 as u64).f(73, 3, ty).f(87, 4, op as u64); }
            else {
                w.f(0, 12, match (sp, float) { (Sp::Global, false) => 0x9a8, (Sp::Global, true) => 0x9a3, (_, false) => 0x98a, (_, true) => panic!("floats behind a generic address") });
                w.f(40, 23, i.off as i64 as u64).f(63, 1, 1).f(64, 8, 4).f(72, 1, 1).f(73, 4, if float { ty } else { ty | 8 }).f(77, 4, order(mo)).f(81, 3, 7).f(84, 3, 1).f(87, 4, op as u64).f(91, 1, 1);
            }
        }
        Op::Cas { sp, x64, mo } => {
            w.f(16, 8, data(i)).f(24, 8, reg(a)).f(32, 8, reg(b)).f(40, 24, i.off as i64 as u64).f(64, 8, reg(cc)).f(73, 3, x64 as u64 * 2);
            if sp == Sp::Shared { w.f(0, 12, 0x38d); }
            else { w.f(0, 12, if sp == Sp::Global { 0x3a9 } else { 0x38b }).f(72, 1, 1).f(77, 4, order(mo)).f(81, 3, 7).f(84, 3, 1); }
        }
        Op::Membar { sc, sys } => { w.f(0, 12, 0x992).f(76, 3, if sys { 3 } else { 2 }).f(79, 1, !sc as u64); }
        Op::Errbar => { w.f(0, 12, 0x9ab); }
        Op::CgaErrbar => { w.f(0, 12, 0x5ab); }
        Op::Ivall => { w.f(0, 12, 0x98f).f(24, 8, 255).f(89, 1, 1); }
        Op::Bar => { w.f(0, 12, 0xb1d).f(80, 1, 1); }
        Op::WarpSync => { alu(w, 0x148, i, None, Some(a), None); w.f(16, 8, 0).f(87, 3, 7); }
        Op::Vote { op } => { w.f(0, 12, 0x806).f(16, 8, data(i)).f(72, 2, op as u64); pd(w, 81, i.pd); pr(w, 87, i.ps[0], 90); }
        Op::Match { x64 } => { w.f(0, 12, 0x3a1).f(16, 8, data(i)).f(24, 8, reg(a)).f(73, 1, x64 as u64).f(79, 1, 1).f(81, 3, 7); }
        Op::Shfl { op } => {
            w.f(16, 8, data(i)).f(24, 8, reg(a)).f(58, 2, op as u64).f(81, 3, 7);
            match (b.r, cc.r) {
                (R::I(l), R::I(c)) => { w.f(0, 12, 0xf89).f(40, 13, c as u64).f(53, 5, l as u64); }
                (_, R::I(c)) => { w.f(0, 12, 0x589).f(32, 8, reg(b)).f(40, 13, c as u64); }
                (R::I(l), _) => { w.f(0, 12, 0x989).f(53, 5, l as u64).f(64, 8, reg(cc)); }
                _ => { w.f(0, 12, 0x389).f(32, 8, reg(b)).f(64, 8, reg(cc)); }
            }
        }
        Op::Bra => {
            w.f(0, 12, 0x947); pr(w, 87, i.ps[0], 90);
            let o = (place(i.tgt.unwrap()) as i64 - at as i64 - 1) * 4;
            w.f(16, 8, o as u64).f(34, 48, (o >> 8) as u64);
        }
        Op::Bssy => { w.f(0, 12, 0x945).f(16, 4, i.off as u64); pr(w, 87, P::T, 90); let o = (place(i.tgt.unwrap()) as i64 - at as i64 - 1) * 4; w.f(34, 30, o as u64); }
        Op::Bsync => { w.f(0, 12, 0x941).f(16, 4, i.off as u64); pr(w, 87, P::T, 90); }
        Op::Exit => { w.f(0, 12, 0x94d); pr(w, 87, P::T, 90); }
        Op::Trap => { w.0 = 0x0030_0000_u128 << 64 | 0x0000_0004_0000_095c; }
        Op::Nop => { w.f(0, 12, 0x918); }
    }
    pr(w, 12, i.g, 15);
    w.f(105, 4, c.delay as u64).f(110, 3, c.wr as u64).f(113, 3, c.rd as u64).f(116, 6, c.wait as u64);
    x.0
}
