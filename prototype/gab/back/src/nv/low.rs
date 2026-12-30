//! What the card has no instruction for, written with those it has. Everything here is a term; what needs a rare way of
//! its own is made by the selection.
use crate::gir::*;

pub fn lower(g: &mut Gir, op: Op, ty: T, a: [N; 3]) -> Option<N> {
    match op {
        // `Within` stays: without it a value on the way where the fact holds would be taken for the same one elsewhere,
        // with what was known of it there.
        // The card divides words.
        Op::Div { s } | Op::Rem { s } if ty.bits() < 32 => { let w = if s { Op::Sext } else { Op::Zext }; let (x, y) = (g.mk(w, T::I32, &[a[0]]), g.mk(w, T::I32, &[a[1]])); let r = lower(g, op, T::I32, [x, y, NO]).expect("a quotient"); Some(g.trunc(r, ty)) }
        Op::Rem { s: false } => { let q = quotient(g, ty, a[0], a[1]); let p = g.mul(q, a[1]); Some(g.sub(a[0], p)) }
        Op::Div { s: false } => Some(quotient(g, ty, a[0], a[1])),
        Op::Div { s: true } | Op::Rem { s: true } => {
            let z = g.k(ty, 0);
            let (na, nb) = (g.lt(true, a[0], z), g.lt(true, a[1], z));
            let (ma, mb) = (g.sub(z, a[0]), g.sub(z, a[1]));
            let (ua, ub) = (g.sel(na, ma, a[0]), g.sel(nb, mb, a[1]));
            let q = quotient(g, ty, ua, ub);
            let (v, neg) = if matches!(op, Op::Div { .. }) { (q, g.mk(Op::Xor, T::B, &[na, nb])) } else { let p = g.mul(q, ub); (g.sub(ua, p), na) };
            let m = g.sub(z, v);
            Some(g.sel(neg, m, v))
        }
        Op::MulHi { s: false } if ty == T::I64 => Some(high(g, a[0], a[1])),
        Op::MulHi { s: true } if ty == T::I64 => {
            // Read without a sign, a negative number is greater by two to the 64.
            let (h, z) = (high(g, a[0], a[1]), g.k(ty, 0));
            let (na, nb) = (g.lt(true, a[0], z), g.lt(true, a[1], z));
            let (x, y) = (g.sel(na, a[1], z), g.sel(nb, a[0], z));
            let h = g.sub(h, x);
            Some(g.sub(h, y))
        }
        Op::MulHi { s } if ty.bits() < 32 => {
            let w = if s { Op::Sext } else { Op::Zext };
            let (x, y) = (g.mk(w, T::I32, &[a[0]]), g.mk(w, T::I32, &[a[1]]));
            let (p, k) = (g.mul(x, y), g.i32(ty.bits()));
            let r = g.mk(Op::Shr { s }, T::I32, &[p, k]);
            Some(g.trunc(r, ty))
        }
        // A quotient or a root that is no number of the narrow type is not so close to one that it could become it in
        // the wide type: rounded to the nearest there, it still lies on the same side.
        Op::Fdiv(r) | Op::Fsqrt(r) if ty == T::F16 || ty == T::F32 && r != Rnd::Near => {
            let w = if ty == T::F16 { T::F32 } else { T::F64 };
            let x = g.mk(Op::Fcvt(Rnd::Near), w, &[a[0]]);
            let v = if a[1] == NO { g.mk(Op::Fsqrt(Rnd::Near), w, &[x]) } else { let y = g.mk(Op::Fcvt(Rnd::Near), w, &[a[1]]); g.mk(Op::Fdiv(Rnd::Near), w, &[x, y]) };
            Some(g.mk(Op::Fcvt(r), ty, &[v]))
        }
        // A half is computed as a single. What is rounded twice to the same side is rounded to that side.
        Op::Fadd(r) | Op::Fmul(r) if ty == T::F16 => {
            let x = g.mk(Op::Fcvt(Rnd::Near), T::F32, &[a[0]]);
            let y = g.mk(Op::Fcvt(Rnd::Near), T::F32, &[a[1]]);
            let v = g.mk(op, T::F32, &[x, y]);
            Some(g.mk(Op::Fcvt(r), T::F16, &[v]))
        }
        // As a double the sum is exact wherever its last bits could decide.
        Op::Fma(r) if ty == T::F16 => {
            let x = a.map(|a| g.mk(Op::Fcvt(Rnd::Near), T::F64, &[a]));
            let v = g.mk(op, T::F64, &x);
            Some(g.mk(Op::Fcvt(r), T::F16, &[v]))
        }
        Op::Fneg | Op::Fabs if ty == T::F16 => {
            let b = g.bits(a[0], T::I16);
            let b = if op == Op::Fneg { let k = g.k(T::I16, 0x8000); g.mk(Op::Xor, T::I16, &[b, k]) } else { let k = g.k(T::I16, 0x7fff); g.mk(Op::And, T::I16, &[b, k]) };
            Some(g.bits(b, T::F16))
        }
        // The product of two numbers with few enough bits is exact, so it is not rounded before the sum.
        Op::Fadd(Rnd::Near) => {
            for (p, q) in [(a[0], a[1]), (a[1], a[0])] {
                let (m, neg) = if g.op(p) == Op::Fneg { (g.a(p, 0), true) } else { (p, false) };
                if g.op(m) != Op::Fmul(Rnd::Near) { continue; }
                let (x, y) = (g.a(m, 0), g.a(m, 1));
                let few = |x: N| matches!(g.op(x), Op::Fcvt(_)) && g.ty(g.a(x, 0)).bits() * 2 <= ty.bits();
                if few(x) && few(y) { let x = if neg { g.mk(Op::Fneg, ty, &[x]) } else { x }; return Some(g.mk(Op::Fma(Rnd::Near), ty, &[x, y, q])); }
            }
            None
        }
        _ => None,
    }
}

fn high(g: &mut Gir, a: N, b: N) -> N {
    let w = |g: &mut Gir, x: N| { let l = g.trunc(x, T::I32); let h = g.shr(x, 32); (g.zext(l, T::I64), h) };
    let ((al, ah), (bl, bh)) = (w(g, a), w(g, b));
    let ll = g.mul(al, bl);
    let (c, m1) = (g.shr(ll, 32), g.mul(ah, bl));
    let m = g.add(m1, c);
    let ml = g.trunc(m, T::I32);
    let (ml, mh) = (g.zext(ml, T::I64), g.shr(m, 32));
    let m2 = g.mul(al, bh);
    let n = g.add(m2, ml);
    let (nh, hh) = (g.shr(n, 32), g.mul(ah, bh));
    let r = g.add(hh, mh);
    g.add(r, nh)
}

fn quotient(g: &mut Gir, ty: T, a: N, b: N) -> N {
    let (ra, rb) = (g.rng[a as usize], g.rng[b as usize]);
    if ty == T::I32 && ra.1 < 1 << 22 && rb.1 < 1 << 22 {
        // Both are exact as singles, and the quotient of two such numbers is off by at most one.
        let (x, y) = (g.mk(Op::I2f { s: false, r: Rnd::Near }, T::F32, &[a]), g.mk(Op::I2f { s: false, r: Rnd::Near }, T::F32, &[b]));
        let r = g.mk(Op::Approx(Fn1::Rcp), T::F32, &[y]);
        let q = g.mk(Op::Fmul(Rnd::Near), T::F32, &[x, r]);
        let q = g.mk(Op::F2i { s: false, r: Rnd::Zero }, T::I32, &[q]);
        return adjust(g, a, b, q, true);
    }
    // The reciprocal from below, made better, then the quotient from below and at most two steps up.
    let f = g.mk(Op::I2f { s: false, r: Rnd::Up }, T::F32, &[b]);
    let r = g.mk(Op::Approx(Fn1::Rcp), T::F32, &[f]);
    let r = g.bits(r, T::I32);
    let k = g.i32(if ty == T::I32 { 0x0fff_fffe } else { 0x1fff_fffe });
    let r = g.add(r, k);
    let r = g.bits(r, T::F32);
    let mut r = g.mk(Op::F2i { s: false, r: Rnd::Zero }, ty, &[r]);
    let z = g.k(ty, 0);
    let nb = g.sub(z, b);
    let hi = |g: &mut Gir, a: N, b: N| if ty == T::I64 { high(g, a, b) } else { g.mk(Op::MulHi { s: false }, ty, &[a, b]) };
    for _ in 0..if ty == T::I32 { 1 } else { 2 } { let e = g.mul(nb, r); let h = hi(g, r, e); r = g.add(r, h); }
    let q = hi(g, r, a);
    let q = adjust(g, a, b, q, false);
    adjust(g, a, b, q, false)
}
/// One step up where the rest is not less than `b`; `down`: also one step down where the quotient was too great.
fn adjust(g: &mut Gir, a: N, b: N, q: N, down: bool) -> N {
    let ty = g.ty(a);
    let p = g.mul(q, b);
    let one = g.k(ty, 1);
    let r = g.sub(a, p);
    if down { let z = g.k(ty, 0); let less = g.lt(true, r, z); let m = g.sub(q, one); let low = g.sel(less, m, q); let up = g.lt(true, r, b); let up = g.not(up); let u = g.add(q, one); return g.sel(up, u, low); }
    let c = g.lt(false, r, b);
    let c = g.not(c);
    let u = g.add(q, one);
    g.sel(c, u, q)
}
