//! Binary operators and conversions.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::expr::*;
use super::types::*;
use super::val::*;
use crate::vc::prog::*;

pub fn sty(f: &FnCtx, t: &Option<Ty>) -> Ty {
    f.subst(&ty_of(t))
}

pub fn int_name(t: &Ty) -> Option<String> {
    int_of(&Some(plain(t))).map(|x| x.to_string())
}

pub(super) fn int_wide_name(t: &Ty) -> Option<String> {
    int_name(t).or_else(|| {
        let t = plain(t);
        if ntype(&t) == "int" || matches!(&*t, Tk::Lit) {
            Some("i64".to_string())
        } else {
            None
        }
    })
}

pub(super) fn wide(f: &mut FnCtx, v: &str, t: &Ty) -> R<String> {
    let n = int_wide_name(t).ok_or_else(|| notr("wide integer", 0))?;
    let w = width(&n) as u64;
    let lt = format!("i{w}");
    if w == 128 {
        return Ok(v.to_string());
    }
    let ext = if n.starts_with('i') || n == "isize" { "sext" } else { "zext" };
    Ok(f.ins(&format!("{ext} {lt} {v} to i128")))
}

fn fits(f: &mut FnCtx, wide_v: &str, t: &Ty) -> R<String> {
    let n = int_wide_name(t).ok_or_else(|| notr("range", 0))?;
    let w = width(&n) as u32;
    let (lo, hi): (i128, i128) = if n.starts_with('i') || n == "isize" {
        (if w >= 128 { i128::MIN } else { -(1i128 << (w - 1)) }, if w >= 128 { i128::MAX } else { (1i128 << (w - 1)) - 1 })
    } else {
        (0, if w >= 127 { i128::MAX } else { (1i128 << w) - 1 })
    };
    let c1 = f.ins(&format!("icmp sge i128 {wide_v}, {lo}"));
    let c2 = f.ins(&format!("icmp sle i128 {wide_v}, {hi}"));
    Ok(f.ins(&format!("and i1 {c1}, {c2}")))
}

fn clamp(f: &mut FnCtx, wide_v: &str, t: &Ty) -> R<String> {
    let n = int_wide_name(t).ok_or_else(|| notr("clamp", 0))?;
    let w = width(&n) as u32;
    let (lo, hi): (i128, i128) = if n.starts_with('i') || n == "isize" {
        (if w >= 128 { i128::MIN } else { -(1i128 << (w - 1)) }, if w >= 128 { i128::MAX } else { (1i128 << (w - 1)) - 1 })
    } else {
        (0, if w >= 127 { i128::MAX } else { (1i128 << w) - 1 })
    };
    let under = f.ins(&format!("icmp slt i128 {wide_v}, {lo}"));
    let over = f.ins(&format!("icmp sgt i128 {wide_v}, {hi}"));
    let lo_v = f.ins(&format!("select i1 {under}, i128 {lo}, i128 {wide_v}"));
    let hi_v = f.ins(&format!("select i1 {over}, i128 {hi}, i128 {lo_v}"));
    let lt = format!("i{w}");
    Ok(f.ins(&format!("trunc i128 {hi_v} to {lt}")))
}

fn overflow_value(f: &mut FnCtx) -> R<(Ty, String)> {
    let di = f.cx.p.core("Overflow").ok_or_else(|| notr("Overflow", 0))?;
    let t = Arc::new(Tk::N("Overflow".into(), vec![], Some(di), None));
    let slot = temp(f, &t)?;
    Ok((t, slot))
}

pub fn checked_fail(f: &mut FnCtx, overflow_cond: &str) -> R<(Ty, String)> {
    let (t, slot) = overflow_value(f)?;
    let _ = overflow_cond;
    Ok((t, slot))
}

/// A scalar binary operation on already-evaluated operands. The result type is the left type
/// (or the expression type for literals).
pub fn scalar_bin(f: &mut FnCtx, e: &Ex, op: &str, x: &str, y: &str, ty: &Ty, xty: &Ty, line: i64) -> R<Val> {
    let t = plain(ty);
    let n = ntype(&t);
    let lt = f.cx.llty(&t)?;
    // Floats first.
    if is_float(&n) {
        let res = match op {
            "+" | "-" | "*" | "/" => {
                let o = match op {
                    "+" => "fadd",
                    "-" => "fsub",
                    "*" => "fmul",
                    _ => "fdiv",
                };
                f.ins(&format!("{o} {lt} {x}, {y}"))
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let p = match op {
                    "==" => "oeq",
                    "!=" => "one",
                    "<" => "olt",
                    "<=" => "ole",
                    ">" => "ogt",
                    _ => "oge",
                };
                f.ins(&format!("fcmp {p} {lt} {x}, {y}"))
            }
            _ => return Err(notr(&format!("float operator {op}"), line)),
        };
        let rt = if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            Arc::new(Tk::N("bool".into(), vec![], None, None))
        } else {
            ty.clone()
        };
        return Ok(Val::new(rt, res));
    }
    // A comparison of integers carries the bool result type; its operands
    // decide, not the result.
    let operand_int = int_name(&plain(xty)).is_some() || matches!(&*plain(xty), Tk::Lit) || ntype(&plain(xty)) == "int";
    if n == "bool" && !(operand_int && matches!(op, "<" | "<=" | ">" | ">=")) {
        let res = match op {
            "&" => f.ins(&format!("and i1 {x}, {y}")),
            "|" => f.ins(&format!("or i1 {x}, {y}")),
            "^" => f.ins(&format!("xor i1 {x}, {y}")),
            "==" => f.ins(&format!("icmp eq i1 {x}, {y}")),
            "!=" => f.ins(&format!("icmp ne i1 {x}, {y}")),
            _ => return Err(notr(&format!("bool operator {op}"), line)),
        };
        return Ok(Val::new(ty.clone(), res));
    }
    let iname = int_name(&t).or_else(|| int_name(xty)).unwrap_or_else(|| "i64".into());
    let signed = iname.starts_with('i') || iname == "isize";
    let w = width(&iname) as u64;
    let (base, suffix) = if op.len() > 1 && matches!(op.as_bytes()[op.len() - 1], b'%' | b'|' | b'?') {
        (&op[..op.len() - 1], &op[op.len() - 1..])
    } else {
        (op, "")
    };
    let ilt = format!("i{w}");
    let cmp = |f: &mut FnCtx, p: &str, a: &str, b: &str| -> String {
        let pred = match (p, signed) {
            ("<", true) => "slt",
            ("<", false) => "ult",
            ("<=", true) => "sle",
            ("<=", false) => "ule",
            (">", true) => "sgt",
            (">", false) => "ugt",
            (">=", true) => "sge",
            (">=", false) => "uge",
            ("==", _) => "eq",
            _ => "ne",
        };
        f.ins(&format!("icmp {pred} {ilt} {a}, {b}"))
    };
    if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
        let r = cmp(f, op, x, y);
        let r = if op == "!=" { f.ins(&format!("xor i1 {r}, true")) } else { r };
        return Ok(Val::new(Arc::new(Tk::N("bool".into(), vec![], None, None)), r));
    }
    match base {
        "+" | "-" | "*" => {
            let wide_r = if (suffix == "|" || suffix == "?") && w < 128 {
                let (wx, wy) = (wide(f, x, &t)?, wide(f, y, &t)?);
                let o = match base {
                    "+" => "add",
                    "-" => "sub",
                    _ => "mul",
                };
                Some(f.ins(&format!("{o} i128 {wx}, {wy}")))
            } else {
                None
            };
            let plain_op = match base {
                "+" => "add",
                "-" => "sub",
                _ => "mul",
            };
            // A plain (non-wrapping) operator in checked mode cannot
            // overflow: the checker decided it before emission, so the
            // no-wrap flag is sound there and nowhere else.
            let flags = if suffix.is_empty() && !f.cx.opts.unchecked {
                if signed { " nsw" } else { " nuw" }
            } else {
                ""
            };
            let plain_r = f.ins(&format!("{plain_op}{flags} {ilt} {x}, {y}"));
            if suffix == "|" {
                if w == 128 {
                    let r = sat128(f, x, y, base, signed, line)?;
                    return Ok(Val::new(ty.clone(), r));
                }
                let Some(wr) = wide_r else { return Err(notr("saturating wide result", line)) };
                let r = clamp(f, &wr, &t)?;
                return Ok(Val::new(ty.clone(), r));
            }
            if suffix == "?" {
                let bad = if let Some(wr) = &wide_r {
                    let ok = fits(f, wr, &t)?;
                    f.ins(&format!("xor i1 {ok}, true"))
                } else {
                    // 128-bit checked: overflow by the LLVM overflow intrinsic.
                    checked128(f, x, y, base, signed, line)?
                };
                let (ft, fe) = overflow_value(f)?;
                return Ok(Val::new(ty.clone(), plain_r).with_fail(ft, fe).with_cond(bad));
            }
            if f.cx.opts.check && suffix.is_empty() {
                if let Some(wr) = &wide_r {
                    let ok = fits(f, wr, &t)?;
                    f.check_trap(&ok, line, "no overflow");
                } else if w < 128 {
                    let wr = {
                        let (wx, wy) = (wide(f, x, &t)?, wide(f, y, &t)?);
                        let o = match base {
                            "+" => "add",
                            "-" => "sub",
                            _ => "mul",
                        };
                        f.ins(&format!("{o} i128 {wx}, {wy}"))
                    };
                    let ok = fits(f, &wr, &t)?;
                    f.check_trap(&ok, line, "no overflow");
                } else {
                    let bad = checked128(f, x, y, base, signed, line)?;
                    let ok = f.ins(&format!("xor i1 {bad}, true"));
                    f.check_trap(&ok, line, "no overflow");
                }
            }
            Ok(Val::new(ty.clone(), plain_r))
        }
        "/" | "%" => {
            let zero = f.ins(&format!("icmp eq {ilt} {y}, 0"));
            if f.cx.opts.check {
                let ok = f.ins(&format!("xor i1 {zero}, true"));
                f.check_trap(&ok, line, "division by zero");
            }
            let _ = suffix;
            let (o1, o2) = if signed { ("sdiv", "srem") } else { ("udiv", "urem") };
            let r = f.ins(&format!("{} {ilt} {x}, {y}", if base == "/" { o1 } else { o2 }));
            Ok(Val::new(ty.clone(), r))
        }
        "<<" | ">>" => {
            let amt = amt64(f, y, &t)?;
            let inb = f.ins(&format!("icmp ult i64 {amt}, {w}"));
            if f.cx.opts.check && suffix != "%" {
                f.check_trap(&inb, line, "shift in range");
            }
            if f.cx.opts.check && suffix == "%" {
                f.check_trap(&inb, line, "shift in range");
            }
            let masked = if suffix == "%" {
                f.ins(&format!("urem i64 {amt}, {w}"))
            } else {
                amt
            };
            let amt_t = if ilt == "i64" {
                masked.clone()
            } else if w > 64 {
                // amt64 narrowed the amount to i64; widen back (the amount is
                // below the width, or already reduced modulo it).
                f.ins(&format!("zext i64 {masked} to {ilt}"))
            } else {
                f.ins(&format!("trunc i64 {masked} to {ilt}"))
            };
            let o = match (base, signed) {
                ("<<", _) => "shl",
                (">>", true) => "ashr",
                _ => "lshr",
            };
            let r = f.ins(&format!("{o} {ilt} {x}, {amt_t}"));
            if base == "<<" && f.cx.opts.check && suffix.is_empty() && w < 128 {
                // The wide result must fit.
                let wx = wide(f, x, &t)?;
                let masked128 = f.ins(&format!("zext i64 {masked} to i128"));
                let wr = f.ins(&format!("shl i128 {wx}, {masked128}"));
                let ok = fits(f, &wr, &t)?;
                f.check_trap(&ok, line, "no overflow");
                let _ = inb;
            }
            Ok(Val::new(ty.clone(), r))
        }
        "&" | "|" | "^" => {
            let o = match base {
                "&" => "and",
                "|" => "or",
                _ => "xor",
            };
            let r = f.ins(&format!("{o} {ilt} {x}, {y}"));
            Ok(Val::new(ty.clone(), r))
        }
        _ => Err(notr(&format!("operator {op}"), line)),
    }
}

fn amt64(f: &mut FnCtx, y: &str, t: &Ty) -> R<String> {
    let n = int_name(t).unwrap_or_else(|| "i64".into());
    let w = width(&n);
    let signed = n.starts_with('i') || n == "isize";
    if w == 64 {
        return Ok(y.to_string());
    }
    if w > 64 {
        // The amount arrives in the operand's own width (a literal converted
        // to u128, say); its low 64 bits decide every use below, which all
        // reduce the amount modulo the width or require it below the width.
        return Ok(f.ins(&format!("trunc i{w} {y} to i64")));
    }
    let ext = if signed { "sext" } else { "zext" };
    Ok(f.ins(&format!("{ext} i{w} {y} to i64")))
}

fn overflow_intrinsic(f: &mut FnCtx, x: &str, y: &str, base: &str, signed: bool, line: i64) -> R<(String, String)> {
    let stem = match (base, signed) {
        ("+", true) => "sadd",
        ("+", false) => "uadd",
        ("-", true) => "ssub",
        ("-", false) => "usub",
        ("*", true) => "smul",
        ("*", false) => "umul",
        _ => return Err(notr(&format!("128-bit operator {base}"), line)),
    };
    let name = format!("llvm.{stem}.with.overflow.i128");
    if f.cx.helper_seen.insert(name.clone()) {
        f.cx.helpers.push(format!("declare {{ i128, i1 }} @{name}(i128, i128)"));
    }
    let r = f.ins(&format!("call {{ i128, i1 }} @{name}(i128 {x}, i128 {y})"));
    let v = f.ins(&format!("extractvalue {{ i128, i1 }} {r}, 0"));
    let bad = f.ins(&format!("extractvalue {{ i128, i1 }} {r}, 1"));
    Ok((v, bad))
}

/// Saturating 128-bit result: the wrapped value, or the end of the range in its direction.
fn sat128(f: &mut FnCtx, x: &str, y: &str, base: &str, signed: bool, line: i64) -> R<String> {
    let (r, bad) = overflow_intrinsic(f, x, y, base, signed, line)?;
    let clamp_val = if signed {
        let neg = if base == "*" {
            let sx = f.ins(&format!("icmp slt i128 {x}, 0"));
            let sy = f.ins(&format!("icmp slt i128 {y}, 0"));
            f.ins(&format!("xor i1 {sx}, {sy}"))
        } else {
            f.ins(&format!("icmp slt i128 {x}, 0"))
        };
        f.ins(&format!("select i1 {neg}, i128 -170141183460469231731687303715884105728, i128 170141183460469231731687303715884105727"))
    } else if base == "-" {
        "0".to_string()
    } else {
        "-1".to_string()
    };
    Ok(f.ins(&format!("select i1 {bad}, i128 {clamp_val}, i128 {r}")))
}

fn checked128(f: &mut FnCtx, x: &str, y: &str, base: &str, signed: bool, line: i64) -> R<String> {
    Ok(overflow_intrinsic(f, x, y, base, signed, line)?.1)
}

impl Val {
    /// Attach the overflow condition that decides a checked operation's failure.
    pub fn with_cond(mut self, cond: String) -> Val {
        self.fail_cond = Some(cond);
        self
    }
}

fn deref_borrowed(f: &mut FnCtx, v: Val) -> R<Val> {
    let mut v = v;
    loop {
        let t = plain(&v.ty);
        let Tk::R(_, x) = &*t else { break };
        let inner = plain(x);
        if matches!(&*inner, Tk::S(_)) {
            break;
        }
        let loaded = load_value(f, &inner, &v.v)?;
        let fail = v.fail.clone();
        v = Val::new(inner, loaded).with_fail_opt(fail);
    }
    Ok(v)
}

pub fn bin_value(f: &mut FnCtx, e: &Ex, op: &str, a: &Ex, b: &Ex, ty: &Ty) -> R<Val> {
    if matches!(op, "&&" | "||" | "==>") {
        let va = value(f, a)?;
        if va.fail.is_some() {
            let (ft, fe) = va.fail.clone().unwrap();
            return Ok(Val::new(ty.clone(), va.v).with_fail(ft, fe));
        }
        let slot = f.alloca(&Arc::new(Tk::N("bool".into(), vec![], None, None)), false)?;
        let eval_b_bb = f.new_bb("loge_b");
        let done_bb = f.new_bb("loge_done");
        let short_bb = f.new_bb("loge_short");
        match op {
            "&&" => {
                f.emit(format!("store i1 false, ptr {slot}"));
                f.cbr(&va.v, &eval_b_bb, &short_bb);
            }
            "||" => {
                f.emit(format!("store i1 true, ptr {slot}"));
                let neg = f.ins(&format!("xor i1 {}, true", va.v));
                f.cbr(&neg, &eval_b_bb, &short_bb);
            }
            _ => {
                // `a ==> b` is `!a || b`: a false short-circuits to true, a true defers to b.
                f.emit(format!("store i1 true, ptr {slot}"));
                f.cbr(&va.v, &eval_b_bb, &short_bb);
            }
        }
        f.start_bb(&short_bb);
        f.br(&done_bb);
        f.start_bb(&eval_b_bb);
        let vb = value(f, b)?;
        if let Some((ft, fe)) = vb.fail.clone() {
            return Ok(Val::new(ty.clone(), vb.v).with_fail(ft, fe));
        }
        f.emit(format!("store i1 {}, ptr {slot}", vb.v));
        f.br(&done_bb);
        f.start_bb(&done_bb);
        let r = f.ins(&format!("load i1, ptr {slot}"));
        return Ok(Val::new(ty.clone(), r));
    }
    // A number on the left of `==` has the type of what stands on the right.
    let number = |x: &Ex| matches!(&x.k, K::Lit(kind, ..) if matches!(&**kind, "INT" | "CHAR"));
    let va = if matches!(op, "==" | "!=") && number(a) && !number(b) && int_of(&Some(plain(&f.subst(&ty_of(&b.ty))))).is_some() {
        super::val::lit_as(f, a, &plain(&f.subst(&ty_of(&b.ty))))?
    } else {
        value(f, a)?
    };
    let vb = value(f, b)?;
    if let Some((ft, fe)) = va.fail.clone() {
        let mut out = Val::new(ty.clone(), va.v).with_fail(ft, fe);
        out.fail_flag = va.fail_flag.clone();
        out.fail_cond = va.fail_cond.clone();
        return Ok(out);
    }
    if let Some((ft, fe)) = vb.fail.clone() {
        let mut out = Val::new(ty.clone(), vb.v).with_fail(ft, fe);
        out.fail_flag = vb.fail_flag.clone();
        out.fail_cond = vb.fail_cond.clone();
        return Ok(out);
    }
    let strip = |t: &Ty| -> Ty {
        let mut t = t.clone();
        loop {
            let p = plain(&t);
            match &*p {
                Tk::R(_, x) => t = f.subst(x),
                _ => return p,
            }
        }
    };
    let at = strip(&sty(f, &a.ty));
    let bt = strip(&sty(f, &b.ty));
    bin_value_ops(f, e, op, va, vb, ty, at, bt)
}

pub fn bin_value_ops(f: &mut FnCtx, e: &Ex, op: &str, va: Val, vb: Val, ty: &Ty, at: Ty, bt: Ty) -> R<Val> {
    // A borrowed scalar operand stands as its value here, not its address:
    // match bindings over a borrowed union hold the field's place. The
    // operand types stay the written ones, stripped of the borrow, so a
    // literal still takes its width and float type from the context.
    let va = deref_borrowed(f, va)?;
    let vb = deref_borrowed(f, vb)?;
    // Elementwise arithmetic on tiles (`even + odd`, SYNTAX 19.5): both
    // operands and the result are tile slots, combined cell by cell.
    if !f.in_clause && matches!(op, "+" | "-" | "*" | "/" | "%") {
        let is_tile = |t: &Ty| matches!(&*plain(&deref_ty_pub(t)), Tk::N(n, ..) if &**n == "tile");
        if is_tile(ty) && is_tile(&va.ty) && is_tile(&vb.ty) {
            return super::ops::tile_binop(f, e, op, &va, &vb, ty);
        }
    }
    // In a clause integers have no width (SYNTAX 7.2): `a + b` cannot overflow
    // and `a >> n` is `a / 2^n` rounded down. Clause arithmetic is mathematical
    // i128 here; a division by 0 and an element beyond the length are unknown
    // to a clause, so they take a harmless value instead of a trap.
    if f.in_clause && int_wide_name(&f.subst(&va.ty)).is_some() && int_wide_name(&f.subst(&vb.ty)).is_some() {
        let i128ty = Arc::new(Tk::N("i128".into(), vec![], None, None));
        let (wx, wy) = (wide(f, &va.v, &f.subst(&va.ty))?, wide(f, &vb.v, &f.subst(&vb.ty))?);
        let cmp = |f: &mut FnCtx, p: &str| -> String {
            let pred = match p { "<" => "slt", "<=" => "sle", ">" => "sgt", ">=" => "sge", "!=" => "ne", _ => "eq" };
            f.ins(&format!("icmp {pred} i128 {wx}, {wy}"))
        };
        let r = match op {
            "+" => f.ins(&format!("add i128 {wx}, {wy}")),
            "-" => f.ins(&format!("sub i128 {wx}, {wy}")),
            "*" => f.ins(&format!("mul i128 {wx}, {wy}")),
            "/" | "%" => {
                let zero = f.ins(&format!("icmp eq i128 {wy}, 0"));
                let q = f.ins(&format!("{} i128 {wx}, {wy}", if op == "/" { "sdiv" } else { "srem" }));
                f.ins(&format!("select i1 {zero}, i128 0, i128 {q}"))
            }
            "<<" | ">>" => {
                let neg = f.ins(&format!("icmp slt i128 {wy}, 0"));
                let big = f.ins(&format!("icmp sgt i128 {wy}, 127"));
                let amt = f.ins(&format!("select i1 {neg}, i128 0, i128 {wy}"));
                let amt = f.ins(&format!("select i1 {big}, i128 127, i128 {amt}"));
                f.ins(&format!("{} i128 {wx}, {amt}", if op == "<<" { "shl" } else { "ashr" }))
            }
            "&" => f.ins(&format!("and i128 {wx}, {wy}")),
            "|" => f.ins(&format!("or i128 {wx}, {wy}")),
            "^" => f.ins(&format!("xor i128 {wx}, {wy}")),
            "==" | "!=" | "<" | "<=" | ">" | ">=" => cmp(f, op),
            _ => return Err(notr(&format!("clause operator {op}"), e.l)),
        };
        let rt = if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            Arc::new(Tk::N("bool".into(), vec![], None, None))
        } else {
            i128ty
        };
        return Ok(Val::new(rt, r));
    }
    // Equality on aggregates, slices and pointers.
    if matches!(op, "==" | "!=") {
        let eq = equal_values(f, &va, &vb, e.l)?;
        let r = if op == "!=" { f.ins(&format!("xor i1 {eq}, true")) } else { eq };
        return Ok(Val::new(ty.clone(), r));
    }
    // Vector or array elementwise arithmetic.
    let resty = plain(ty);
    let elem_of = |t: &Ty| -> Option<(Ty, u64)> {
        let mut t = plain(t);
        for _ in 0..8 {
            let Tk::N(_, a, Some(di), _) = &*t else { break };
            if &*f.cx.p.d(*di).kind != "type" {
                break;
            }
            let aliased = f.cx.p.d(*di).ty.clone();
            let Some(alias) = aliased else { break };
            t = subst_field(&f.cx.p, *di, &alias, a);
        }
        match &*t {
            Tk::A(n, x) => array_len(&f.cx.p, n).map(|l| (x.clone(), l)),
            Tk::N(..) if ntype(&t) == "vec" => {
                let ar = targs(&t);
                const_of(&f.cx.p, &show(&ar[1])).map(|l| (ar[0].clone(), l as u64))
            }
            _ => None,
        }
    };
    let rest_elem = elem_of(&resty);
    let mut a_elem0 = elem_of(&plain(&at));
    let mut b_elem0 = elem_of(&plain(&bt));
    if a_elem0.is_none() {
        a_elem0 = elem_of(&plain(&va.ty));
    }
    if b_elem0.is_none() {
        b_elem0 = elem_of(&plain(&vb.ty));
    }
    let at = if a_elem0.is_some() && elem_of(&plain(&at)).is_none() { va.ty.clone() } else { at };
    let bt = if b_elem0.is_some() && elem_of(&plain(&bt)).is_none() { vb.ty.clone() } else { bt };
    if let Some((et, len)) = rest_elem.clone().filter(|_| a_elem0.is_some() && b_elem0.is_some()) {
        let slot = temp(f, ty)?;
        let lt = f.cx.llty(&resty)?;
        let elt = f.cx.llty(&et)?;
        let lane_of = |f: &mut FnCtx, v: &Val, i: u64| -> R<String> {
            if plain(&v.ty) == et {
                return Ok(v.v.clone());
            }
            let vlt = f.cx.llty(&plain(&v.ty))?;
            let p = f.ins(&format!("getelementptr {vlt}, ptr {}, i64 0, i64 {i}", v.v));
            Ok(f.ins(&format!("load {elt}, ptr {p}")))
        };
        for i in 0..len {
            let pa = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i64 {i}", va.v));
            let pb = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i64 {i}", vb.v));
            let xa = f.ins(&format!("load {elt}, ptr {pa}"));
            let xb = f.ins(&format!("load {elt}, ptr {pb}"));
            let dummy = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: e.l, ty: Some(et.clone()), steps: 0 });
            let r = scalar_bin(f, &dummy, op, &xa, &xb, &et, &at, e.l)?;
            let po = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
            f.emit(format!("store {elt} {}, ptr {po}", r.v));
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    // A scalar beside a vector: the scalar stands in every lane.
    if matches!(op, "+" | "-" | "*" | "/" | "%") {
        if let Some((et, len)) = a_elem0.clone().or_else(|| b_elem0.clone()) {
            let a_vec = a_elem0.is_some();
            let out_ty = if a_vec { at.clone() } else { bt.clone() };
            let slot = temp(f, &out_ty)?;
            let lt = f.cx.llty(&plain(&out_ty))?;
            let elt = f.cx.llty(&et)?;
            let aval = if a_vec { None } else { Some(convert_val(f, va.clone(), &et, e.l)?.v) };
            let bval = if a_vec { Some(convert_val(f, vb.clone(), &et, e.l)?.v) } else { None };
            for i in 0..len {
                let xa = match &aval {
                    Some(s) => s.clone(),
                    None => {
                        let pa = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i64 {i}", va.v));
                        f.ins(&format!("load {elt}, ptr {pa}"))
                    }
                };
                let xb = match &bval {
                    Some(s) => s.clone(),
                    None => {
                        let pb = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i64 {i}", vb.v));
                        f.ins(&format!("load {elt}, ptr {pb}"))
                    }
                };
                let dummy = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: e.l, ty: Some(et.clone()), steps: 0 });
                let r = scalar_bin(f, &dummy, op, &xa, &xb, &et, &at, e.l)?;
                let po = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
                f.emit(format!("store {elt} {}, ptr {po}", r.v));
            }
            return Ok(Val::new(out_ty, slot));
        }
    }
    let rty = if is_float(&ntype(&plain(&at))) {
        at.clone()
    } else if is_float(&ntype(&plain(&bt))) {
        bt.clone()
    } else if int_name(&plain(&at)).is_some() || matches!(&*plain(&at), Tk::Lit) || ntype(&plain(&at)) == "int" {
        at.clone()
    } else if int_name(&plain(&bt)).is_some() || matches!(&*plain(&bt), Tk::Lit) || ntype(&plain(&bt)) == "int" {
        bt.clone()
    } else {
        ty.clone()
    };
    // Operands stand in the operation's type (a float literal may be f64 beside an f32).
    let va = convert_val(f, va, &rty, e.l)?;
    let vb = convert_val(f, vb, &rty, e.l)?;
    let (x, y) = (va.v.clone(), vb.v.clone());
    let mut r = scalar_bin(f, e, op, &x, &y, &rty, &at, e.l)?;
    if rty != *ty && int_name(&plain(ty)).is_some() {
        // A literal's width comes from the context type.
        r = convert_val(f, r, ty, e.l)?;
    }
    Ok(r)
}

pub fn convert(f: &mut FnCtx, e: &Ex, a: &Ex, ty: &Ty) -> R<Val> {
    let va = value(f, a)?;
    convert_val(f, va, ty, e.l)
}

/// How a conversion is owed: `as T` and the implicit ones the checker proved
/// (a `--check` trap), `wrap::[T]` (nothing is owed; it keeps the low bits),
/// `convert::[T]` (tested; out of range takes the else channel, never a trap).
#[derive(Clone, Copy, PartialEq)]
pub enum ConvMode {
    Proven,
    Wrap,
    Tested,
}

pub fn convert_val(f: &mut FnCtx, va: Val, ty: &Ty, line: i64) -> R<Val> {
    convert_val_m(f, va, ty, line, ConvMode::Proven)
}

pub fn convert_val_m(f: &mut FnCtx, va: Val, ty: &Ty, line: i64, mode: ConvMode) -> R<Val> {
    let from = plain(&va.ty);
    let to = plain(ty);
    let fail = va.fail.clone();
    if show(&from) == show(&to) {
        return Ok(Val::new(ty.clone(), va.v).with_fail_opt(fail));
    }
    if tdecl(&from) == tdecl(&to) && tdecl(&from).is_some() && is_agg(&from) {
        return Ok(Val::new(ty.clone(), va.v).with_fail_opt(fail));
    }
    // An unwritten owner lent onward stands as the slice of its capacity:
    // `{ ptr, capacity, written }` becomes `{ ptr, capacity }`.
    {
        let from_held = held(&from);
        let to_held = held(&to);
        let unwritten_slice = from_held.as_ref().map_or(false, |(inner, _)| ntype(&plain(inner)) == "unwritten")
            && to_held.as_ref().map_or(false, |(inner, _)| is_slice_like(&plain(inner)));
        if unwritten_slice {
            let p = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 0", va.v));
            let cap = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 1", va.v));
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {cap}, 1"));
            return Ok(Val::new(ty.clone(), s2).with_fail_opt(fail));
        }
    }
    // Union to its case code as an integer.
    if let Some(n) = int_name(&to) {
        if let Some(di) = tdecl(&from) {
            if &*f.cx.p.d(di).kind == "union" {
                let taglt = "i32";
                // A nullable optional has no tag word: `.none` (index 1)
                // is the null first word, `.some` (index 0) the value.
                let tag = if nullable_optional(&from) {
                    let ptr = f.ins(&format!("load ptr, ptr {}", va.v));
                    let isn = f.ins(&format!("icmp eq ptr {ptr}, null"));
                    f.ins(&format!("select i1 {isn}, i32 1, i32 0"))
                } else {
                    let from_lt2 = f.cx.llty(&from)?;
                    let tagp = f.ins(&format!("getelementptr {from_lt2}, ptr {}, i64 0, i32 0", va.v));
                    f.ins(&format!("load {taglt}, ptr {tagp}"))
                };
                let codes = f.cx.p.d(di).codes.clone();
                let lt = format!("i{}", width(&n));
                let mut cur = codes.last().copied().unwrap_or(0).to_string();
                for (i, c) in codes.iter().enumerate().rev().skip(1) {
                    let cond = f.ins(&format!("icmp eq i32 {tag}, {i}"));
                    cur = f.ins(&format!("select i1 {cond}, {lt} {c}, {lt} {cur}"));
                }
                return Ok(Val::new(ty.clone(), cur).with_fail_opt(fail));
            }
        }
    }
    // A borrow of an array as a borrow of its slice: the array's pointer
    // and its known length.
    if let (Tk::R(_, fa), Tk::R(_, ta)) = (&*from, &*to) {
        if let (Tk::A(n, fe), Tk::S(te)) = (&**fa, &**ta) {
            if show(&plain(fe)) == show(&plain(te)) {
                if let Some(len) = array_len(&f.cx.p, n) {
                    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {}, 0", va.v));
                    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
                    return Ok(Val::new(ty.clone(), s2).with_fail_opt(fail));
                }
            }
        }
    }
    // A storage value standing at its place, borrowed: the place is the borrow.
    if let Tk::R(_, inner) = &*to {
        if plain(&from) == plain(inner) && is_storage(&from) {
            return Ok(Val::new(ty.clone(), va.v).with_fail_opt(fail));
        }
    }
    // Array to array with another element type of the same total size: the same bytes.
    if matches!(&*from, Tk::A(..)) || matches!(&*to, Tk::A(..)) {
        if size_align(&f.cx.p, &from, 0) == size_align(&f.cx.p, &to, 0) || matches!(&*to, Tk::A(..)) {
            let slot = temp(f, ty)?;
            f.copy_mem(&to, &slot, &va.v);
            return Ok(Val::new(ty.clone(), slot).with_fail_opt(fail));
        }
        return Err(notr("array conversion", line));
    }
    if f.cx.llty(&from).ok().as_deref() == f.cx.llty(&to).ok().as_deref()
        && !(is_float(&ntype(&from)) ^ is_float(&ntype(&to)))
    {
        return Ok(Val::new(ty.clone(), va.v).with_fail_opt(fail));
    }
    let fl = is_float(&ntype(&from));
    let tl = is_float(&ntype(&to));
    let from_int = int_name(&from).is_some() || ntype(&from) == "int" || matches!(&*from, Tk::Lit);
    let fb = ntype(&from) == "bool";
    let tb = ntype(&to) == "bool";
    let from_lt = f.cx.llty(&from)?;
    let to_lt = f.cx.llty(&to)?;
    let mut tested_bad: Option<String> = None;
    let r = if fl && tl {
        if from_lt == to_lt {
            va.v.clone()
        } else if matches!(from_lt.as_str(), "float" | "half" | "bfloat") && to_lt == "double" {
            f.ins(&format!("fpext {from_lt} {} to double", va.v))
        } else if from_lt == "double" {
            f.ins(&format!("fptrunc double {} to {to_lt}", va.v))
        } else {
            let mid = f.ins(&format!("fpext {from_lt} {} to double", va.v));
            f.ins(&format!("fptrunc double {mid} to {to_lt}"))
        }
    } else if fl && (int_name(&to).is_some() || ntype(&to) == "int" || matches!(&*to, Tk::Lit)) {
        let signed = ntype(&to).starts_with('i');
        // Half and bfloat widen to float exactly; the conversion then runs
        // in the type the widened value stands in.
        let (src, slt) = if from_lt == "double" {
            (va.v.clone(), "double")
        } else if from_lt == "float" {
            (va.v.clone(), "float")
        } else {
            (f.ins(&format!("fpext {from_lt} {} to float", va.v)), "float")
        };
        let conv = if signed {
            f.ins(&format!("fptosi {slt} {src} to {to_lt}"))
        } else {
            f.ins(&format!("fptoui {slt} {src} to {to_lt}"))
        };
        match mode {
            ConvMode::Tested => {
                // `convert` of a float: a NaN or a value outside the target
                // is the else channel, never a poisoned conversion.
                let iname = int_name(&to).unwrap_or_else(|| "i64".into());
                let wdt = width(&iname) as u32;
                let (lo_f, hi_f): (String, String) = if signed {
                    let lo = format!("{:e}", -2f64.powi(wdt as i32 - 1).min(f64::MAX));
                    let hi = format!("{:e}", 2f64.powi(wdt as i32 - 1));
                    (lo, hi)
                } else {
                    ("0.0".to_string(), format!("{:e}", 2f64.powi(wdt as i32)))
                };
                let notnan = f.ins(&format!("fcmp oeq {slt} {src}, {src}"));
                let ge_lo = f.ins(&format!("fcmp oge {slt} {src}, {lo_f}"));
                let lt_hi = f.ins(&format!("fcmp olt {slt} {src}, {hi_f}"));
                let ok1 = f.ins(&format!("and i1 {notnan}, {ge_lo}"));
                let ok = f.ins(&format!("and i1 {ok1}, {lt_hi}"));
                tested_bad = Some(f.ins(&format!("xor i1 {ok}, true")));
                let zero = format!("0");
                let safe = f.ins(&format!("select i1 {ok}, {to_lt} {conv}, {to_lt} {zero}"));
                safe
            }
            ConvMode::Wrap => {
                // Unreachable in a checked program (the checker refuses
                // `wrap` of a float to an integer); saturate, so no poison.
                let iname = int_name(&to).unwrap_or_else(|| "i64".into());
                let wdt = width(&iname) as u32;
                let (lo_f, hi_f): (String, String) = if signed {
                    (format!("{:e}", -2f64.powi(wdt as i32 - 1)), format!("{:e}", 2f64.powi(wdt as i32 - 1)))
                } else {
                    ("0.0".to_string(), format!("{:e}", 2f64.powi(wdt as i32)))
                };
                let mut r = conv;
                if signed {
                    let hi_c = f.ins(&format!("fcmp oge {slt} {src}, {hi_f}"));
                    let (mx, mn): (String, String) = if wdt >= 127 {
                        ("170141183460469231731687303715884105727".into(), "-170141183460469231731687303715884105728".into())
                    } else if wdt == 64 {
                        ("9223372036854775807".into(), "-9223372036854775808".into())
                    } else {
                        (((1i128 << (wdt as i32 - 1)) - 1).to_string(), (-(1i128 << (wdt as i32 - 1))).to_string())
                    };
                    let mn_c = f.ins(&format!("fcmp olt {slt} {src}, {lo_f}"));
                    r = f.ins(&format!("select i1 {mn_c}, {to_lt} {mn}, {to_lt} {r}"));
                    r = f.ins(&format!("select i1 {hi_c}, {to_lt} {mx}, {to_lt} {r}"));
                } else {
                    let hi_c = f.ins(&format!("fcmp oge {slt} {src}, {hi_f}"));
                    let lo_c = f.ins(&format!("fcmp olt {slt} {src}, {lo_f}"));
                    let mx = if wdt >= 127 { "340282366920938463463374607431768211455".to_string() } else { format!("{}", (1u128 << wdt) - 1) };
                    r = f.ins(&format!("select i1 {lo_c}, {to_lt} 0, {to_lt} {r}"));
                    r = f.ins(&format!("select i1 {hi_c}, {to_lt} {mx}, {to_lt} {r}"));
                }
                let isnan = f.ins(&format!("fcmp uno {slt} {src}, {src}"));
                f.ins(&format!("select i1 {isnan}, {to_lt} 0, {to_lt} {r}"))
            }
            ConvMode::Proven => conv,
        }
    } else if tl && from_int {
        let signed = ntype(&from).starts_with('i');
        let o = if signed { "sitofp" } else { "uitofp" };
        if to_lt == "half" || to_lt == "bfloat" {
            let mid = f.ins(&format!("{o} {from_lt} {} to float", va.v));
            f.ins(&format!("fptrunc float {mid} to {to_lt}"))
        } else {
            f.ins(&format!("{o} {from_lt} {} to {to_lt}", va.v))
        }
    } else if fb && (int_name(&to).is_some() || ntype(&to) == "int" || matches!(&*to, Tk::Lit)) {
        f.ins(&format!("zext i1 {} to {to_lt}", va.v))
    } else if tb && from_int {
        f.ins(&format!("icmp ne {from_lt} {}, 0", va.v))
    } else if from_int && (int_name(&to).is_some() || ntype(&to) == "int" || matches!(&*to, Tk::Lit)) {
        let fw = if ntype(&from).is_empty() { 64 } else { width(&ntype(&from)) as u64 };
        let tw = width(&ntype(&to)) as u64;
        match mode {
            // A value of the unbounded literal type is a compile-time constant:
            // its conversion to a concrete type truncates by the language's
            // literal typing, and the checker has already decided it fits.
            ConvMode::Proven if f.cx.opts.check && !f.in_clause && !matches!(&*from, Tk::Lit) => {
                let wide_v = wide(f, &va.v, &from)?;
                let ok = fits(f, &wide_v, &to)?;
                f.check_trap(&ok, line, "conversion in range");
            }
            ConvMode::Tested => {
                let wide_v = wide(f, &va.v, &from)?;
                let ok = fits(f, &wide_v, &to)?;
                tested_bad = Some(f.ins(&format!("xor i1 {ok}, true")));
            }
            _ => {}
        }
        if fw == tw {
            va.v.clone()
        } else if fw < tw {
            let ext = if ntype(&from).starts_with('i') { "sext" } else { "zext" };
            f.ins(&format!("{ext} {from_lt} {} to {to_lt}", va.v))
        } else {
            f.ins(&format!("trunc {from_lt} {} to {to_lt}", va.v))
        }
    } else if fb && tb {
        va.v.clone()
    } else {
        if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!("convert fail from={} ({:?}) to={} ({:?})", show(&from), f.cx.llty(&from), show(&to), f.cx.llty(&to));
        }
        return Err(notr(&format!("conversion {} to {}", show(&from), show(&to)), line));
    };
    let mut out = Val::new(ty.clone(), r).with_fail_opt(fail);
    if let Some(bad) = tested_bad.filter(|_| out.fail.is_none() && out.fail_cond.is_none()) {
        let (ft, fe) = overflow_value(f)?;
        out = out.with_fail(ft, fe).with_cond(bad);
    }
    Ok(out)
}

impl Val {
    pub fn with_fail_opt(mut self, fail: Option<(Ty, String)>) -> Val {
        if self.fail.is_none() {
            self.fail = fail;
        }
        self
    }
}

pub fn equal_values(f: &mut FnCtx, a: &Val, b: &Val, line: i64) -> R<String> {
    let t = plain(&a.ty);
    if matches!(&*t, Tk::S(_))
        || matches!(&*t, Tk::R(_, x) if matches!(&*plain(x), Tk::S(_)) || ntype(&plain(x)) == "pages")
        || ntype(&t) == "pages"
        || held(&t).map_or(false, |(_, fat)| fat)
    {
        let (ea, pa, na) = slice_of(f, a, line)?;
        let (_, pb, nb) = slice_of(f, b, line)?;
        let same_len = f.ins(&format!("icmp eq i64 {na}, {nb}"));
        // Elementwise through the generated equality helper for the slice itself;
        // the helper for the element type alone would compare no parts and say true.
        let slice_ty = Arc::new(Tk::S(ea.clone()));
        let helper = eq_helper(f, &slice_ty)?;
        let p1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {pa}, 0"));
        let s1 = f.ins(&format!("insertvalue %gab.slice {p1}, i64 {na}, 1"));
        let p2 = f.ins(&format!("insertvalue %gab.slice undef, ptr {pb}, 0"));
        let s2 = f.ins(&format!("insertvalue %gab.slice {p2}, i64 {nb}, 1"));
        let same = f.ins(&format!("call i1 @{helper}(%gab.slice {s1}, %gab.slice {s2})"));
        let r = f.ins(&format!("and i1 {same_len}, {same}"));
        return Ok(r);
    }
    if matches!(&*t, Tk::R(..)) || held(&t).is_some() && !matches!(&*t, Tk::S(_)) {
        if let Tk::R(_, x) = &*t {
            let inner = plain(x);
            let av = load_value(f, &inner, &a.v)?;
            let bv = if matches!(&*plain(&b.ty), Tk::R(..)) {
                load_value(f, &inner, &b.v)?
            } else {
                convert_val(f, b.clone(), &inner, line)?.v
            };
            return equal_values(f, &Val::new(inner.clone(), av), &Val::new(inner, bv), line);
        }
        return Ok(f.ins(&format!("icmp eq ptr {}, {}", a.v, b.v)));
    }
    if is_agg(&t) || lock_kind(&t).is_some() {
        let helper = eq_helper(f, &t)?;
        return Ok(f.ins(&format!("call i1 @{helper}(ptr {}, ptr {})", a.v, b.v)));
    }
    let lt = f.cx.llty(&t)?;
    if is_float(&ntype(&t)) {
        return Ok(f.ins(&format!("fcmp oeq {lt} {}, {}", a.v, b.v)));
    }
    Ok(f.ins(&format!("icmp eq {lt} {}, {}", a.v, b.v)))
}

/// A generated structural equality function for an aggregate (or slice element) type.
pub fn eq_helper(f: &mut FnCtx, t: &Ty) -> R<String> {
    let name = format!("gab_eq_{}", mangle(&show(&plain(t))));
    if f.cx.helper_seen.contains(&name) {
        return Ok(name);
    }
    f.cx.helper_seen.insert(name.clone());
    let body = gen_eq_body(f, t, &name);
    match body {
        Ok(lines) => f.cx.helpers.push(lines.join("\n")),
        Err(e) => return Err(e),
    }
    Ok(name)
}

fn union_eq_body(f: &mut FnCtx, t: &Ty, cases: &[(String, Vec<(String, Ty)>)], mut lines: Vec<String>) -> R<Vec<String>> {
    let lt = f.cx.llty(t)?;
    for x in ["a", "b"] {
        lines.push(format!("  %t{x} = getelementptr {lt}, ptr %{x}, i64 0, i32 0"));
        lines.push(format!("  %v{x} = load i32, ptr %t{x}"));
    }
    lines.push("  %tag = icmp eq i32 %va, %vb".into());
    lines.push("  br i1 %tag, label %same, label %no".into());
    lines.push("same:".into());
    let held: Vec<usize> = (0..cases.len()).filter(|i| !cases[*i].1.is_empty()).collect();
    lines.push(format!("  switch i32 %va, label %yes [ {} ]", held.iter().map(|i| format!("i32 {i}, label %c{i}")).collect::<Vec<_>>().join(" ")));
    for &i in &held {
        lines.push(format!("c{i}:"));
        let tys = cases[i].1.iter().map(|(_, x)| f.cx.llty(x)).collect::<R<Vec<_>>>()?;
        for x in ["a", "b"] { lines.push(format!("  %p{i}{x} = getelementptr {lt}, ptr %{x}, i64 0, i32 1")); }
        for (k, (_, pty)) in cases[i].1.iter().enumerate() {
            let (pty, elt, n) = (plain(pty), &tys[k], format!("{i}_{k}"));
            for x in ["a", "b"] { lines.push(format!("  %f{n}{x} = getelementptr {{ {} }}, ptr %p{i}{x}, i64 0, i32 {k}", tys.join(", "))); }
            let scalar = elt.starts_with('i') || matches!(elt.as_str(), "float" | "double" | "half" | "bfloat" | "ptr");
            if is_agg(&pty) || lock_kind(&pty).is_some() || !scalar {
                let sub = eq_helper(f, &pty)?;
                lines.push(format!("  %e{n} = call i1 @{sub}(ptr %f{n}a, ptr %f{n}b)"));
            } else {
                for x in ["a", "b"] { lines.push(format!("  %w{n}{x} = load {elt}, ptr %f{n}{x}")); }
                lines.push(format!("  %e{n} = {} {elt} %w{n}a, %w{n}b", if is_float(&ntype(&pty)) { "fcmp oeq" } else { "icmp eq" }));
            }
            let next = if k + 1 < tys.len() { format!("n{n}") } else { "yes".into() };
            lines.push(format!("  br i1 %e{n}, label %{next}, label %no"));
            if k + 1 < tys.len() { lines.push(format!("{next}:")); }
        }
    }
    lines.extend(["yes:", "  ret i1 true", "no:", "  ret i1 false", "}"].map(String::from));
    Ok(lines)
}

fn gen_eq_body(f: &mut FnCtx, t: &Ty, name: &str) -> R<Vec<String>> {
    let t = plain(t);
    let mut out: Vec<String> = vec![];
    let mut n = 0usize;
    let mut fresh = |out: &mut Vec<String>| {
        n += 1;
        let r = format!("%e{n}");
        let _ = out;
        r
    };
    let lines = &mut out;
    let _ = &mut fresh;
    let is_slice = matches!(&*t, Tk::S(_));
    let elem_ty = if is_slice {
        match &*t {
            Tk::S(x) => x.clone(),
            _ => unreachable!(),
        }
    } else {
        t.clone()
    };
    if is_slice {
        lines.push(format!("define i1 @{name}(%gab.slice %a, %gab.slice %b) {{"));
        lines.push("entry:".into());
        lines.push("  %pa = extractvalue %gab.slice %a, 0".into());
        lines.push("  %na = extractvalue %gab.slice %a, 1".into());
        lines.push("  %pb = extractvalue %gab.slice %b, 0".into());
        lines.push("  %nb = extractvalue %gab.slice %b, 1".into());
        lines.push("  %same = icmp eq i64 %na, %nb".into());
        lines.push("  br i1 %same, label %loop, label %no".into());
        lines.push("loop:".into());
        lines.push("  %i = phi i64 [ 0, %entry ], [ %inext, %step ]".into());
        lines.push("  %acc = phi i1 [ true, %entry ], [ %next, %step ]".into());
        lines.push("  %cont = icmp ult i64 %i, %na".into());
        lines.push("  br i1 %cont, label %step, label %done".into());
        lines.push("step:".into());
        let elt = f.cx.llty(&elem_ty)?;
        lines.push(format!("  %ea = getelementptr {elt}, ptr %pa, i64 %i"));
        lines.push(format!("  %eb = getelementptr {elt}, ptr %pb, i64 %i"));
        // Opaque one-word types (`{ ptr }`) have no icmp form either.
        let scalar_elt = elt.starts_with('i') || matches!(elt.as_str(), "float" | "double" | "half" | "bfloat" | "ptr");
        if is_agg(&plain(&elem_ty)) || !scalar_elt {
            let sub = eq_helper(f, &elem_ty)?;
            lines.push(format!("  %eq = call i1 @{sub}(ptr %ea, ptr %eb)"));
        } else {
            lines.push(format!("  %va = load {elt}, ptr %ea"));
            lines.push(format!("  %vb = load {elt}, ptr %eb"));
            if is_float(&ntype(&plain(&elem_ty))) {
                lines.push("  %eq = fcmp oeq ".to_string() + &elt + " %va, %vb");
            } else {
                lines.push(format!("  %eq = icmp eq {elt} %va, %vb"));
            }
        }
        lines.push("  %next = and i1 %acc, %eq".into());
        lines.push("  %inext = add i64 %i, 1".into());
        lines.push("  br label %loop".into());
        lines.push("done:".into());
        lines.push("  ret i1 %acc".into());
        lines.push("no:".into());
        lines.push("  ret i1 false".into());
        lines.push("}".into());
        return Ok(out);
    }
    lines.push(format!("define i1 @{name}(ptr %a, ptr %b) {{"));
    lines.push("entry:".into());
    let mut conds: Vec<String> = vec![];
    let mut counter = 0usize;
    // Fields of a record, elements of an array (bounded), tuple parts.
    let parts: Vec<(Ty, Option<usize>)> = match &*t {
        Tk::A(len, x) => {
            let l = array_len(&f.cx.p, len).unwrap_or(0);
            (0..l).map(|i| (x.clone(), Some(i as usize))).collect()
        }
        Tk::Tup(v) => v.iter().map(|x| (x.1.clone(), None)).collect(),
        Tk::N(..) => {
            if let Some(fields) = field_types(&f.cx.p, &t) {
                fields.iter().enumerate().map(|(i, x)| (x.1.clone(), Some(i))).collect()
            } else if let Some(cases) = case_types(&f.cx.p, &t) {
                if nullable_optional(&t) {
                    // No tag word: the whole value is the comparison (null
                    // against a held address decides `.none` against
                    // `.some`); the no-parts fallback below compares bytes.
                    let _ = cases;
                    vec![]
                } else {
                // The same case, and there each part equal by its own type: the bytes behind a short payload and
                // between its parts belong to nothing.
                return union_eq_body(f, &t, &cases, out);
                }
            } else {
                vec![]
            }
        }
        _ => vec![],
    };
    let lt = f.cx.llty(&t)?;
    for (pty, idx) in &parts {
        let pty = plain(pty);
        counter += 1;
        let pelt = f.cx.llty(&pty).unwrap_or_default();
        let scalar_elt = pelt.starts_with('i') || matches!(pelt.as_str(), "float" | "double" | "half" | "bfloat" | "ptr");
        if is_agg(&pty) || lock_kind(&pty).is_some() || !scalar_elt {
            let sub = eq_helper(f, &pty)?;
            let (ga, gb) = (format!("%e{counter}a"), format!("%e{counter}b"));
            if let Tk::A(_, _) = &*pty {
                lines.push(format!("  {ga} = getelementptr {lt}, ptr %a, i64 0, i32 {}", idx.unwrap_or(0)));
                lines.push(format!("  {gb} = getelementptr {lt}, ptr %b, i64 0, i32 {}", idx.unwrap_or(0)));
            } else {
                lines.push(format!("  {ga} = getelementptr {lt}, ptr %a, i64 0, i32 {}", idx.unwrap_or(0)));
                lines.push(format!("  {gb} = getelementptr {lt}, ptr %b, i64 0, i32 {}", idx.unwrap_or(0)));
            }
            lines.push(format!("  %e{counter} = call i1 @{sub}(ptr {ga}, ptr {gb})"));
            conds.push(format!("%e{counter}"));
        } else {
            let elt = f.cx.llty(&pty)?;
            let (ga, gb) = (format!("%e{counter}a"), format!("%e{counter}b"));
            let (va, vb) = (format!("%v{counter}a"), format!("%v{counter}b"));
            lines.push(format!("  {ga} = getelementptr {lt}, ptr %a, i64 0, i32 {}", idx.unwrap_or(0)));
            lines.push(format!("  {gb} = getelementptr {lt}, ptr %b, i64 0, i32 {}", idx.unwrap_or(0)));
            lines.push(format!("  {va} = load {elt}, ptr {ga}"));
            lines.push(format!("  {vb} = load {elt}, ptr {gb}"));
            if is_float(&ntype(&pty)) {
                lines.push(format!("  %e{counter} = fcmp oeq {elt} {va}, {vb}"));
            } else {
                lines.push(format!("  %e{counter} = icmp eq {elt} {va}, {vb}"));
            }
            conds.push(format!("%e{counter}"));
        }
    }
    if conds.is_empty() {
        // No fields or cases to compare (an opaque one-word type): its bits are its value.
        let (sz, _) = size_align(&f.cx.p, &t, 0).unwrap_or((0, 1));
        if sz > 0 {
            lines.push(format!("  %cmp = call i32 @memcmp(ptr %a, ptr %b, i64 {sz})"));
            lines.push("  %eqall = icmp eq i32 %cmp, 0".into());
            lines.push("  ret i1 %eqall".into());
        } else {
            lines.push("  ret i1 true".into());
        }
    } else {
        let mut acc = conds[0].clone();
        for (i, c) in conds.iter().enumerate().skip(1) {
            let r = format!("%all{i}");
            lines.push(format!("  {r} = and i1 {acc}, {c}"));
            acc = r;
        }
        lines.push(format!("  ret i1 {acc}"));
    }
    lines.push("}".into());
    Ok(out)
}
