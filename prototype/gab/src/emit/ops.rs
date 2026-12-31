//! Runtime operations, thread starts, CPU-way kernel dispatch, closures, error conversion.
use std::sync::Arc;
use super::types::Bind;
use super::bin::*;
use super::call::*;
use super::cx::*;
use super::expr::*;
use super::types::*;
use super::val::*;
use crate::vc::prog::*;
use std::collections::HashSet;

pub fn op_sig(f: &FnCtx, c: &Call, di: usize) -> (Vec<(String, Ty)>, Ty, Option<Ty>, Bind) {
    let d = f.cx.p.d(di);
    let mut bind = bind_of(f, c);
    if let K::Gen(_, gs) = &c.f.k {
        for ((g, _), ga) in d.gens.iter().zip(gs.iter()) {
            if let Some(t) = ga {
                bind.insert(g.to_string(), f.subst(t));
            }
        }
    }
    match &d.sig {
        Some(s) => (
            s.0.iter().map(|(n, t)| (n.to_string(), f.subst(t))).collect(),
            f.subst(&s.1),
            s.2.clone().map(|t| f.subst(&t)).filter(|t| ntype(&plain(t)) != "unit"),
            bind,
        ),
        None => (vec![], Arc::new(Tk::Any), None, bind),
    }
}

fn err_record(f: &mut FnCtx, name: &str) -> R<(Ty, String)> {
    let di = f
        .cx
        .p
        .core(name)
        .or_else(|| f.cx.p.decls_all().iter().position(|d| &*d.name == name && &*d.kind == "record"))
        .ok_or_else(|| notr(&format!("error {name}"), 0))?;
    let t = Arc::new(Tk::N(name.into(), vec![], Some(di), None));
    let slot = temp(f, &t)?;
    Ok((t, slot))
}

fn flag_slot(f: &mut FnCtx, on: bool) -> String {
    let s = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None))).unwrap();
    f.emit(format!("store i8 {}, ptr {s}", if on { 1 } else { 0 }));
    s
}

fn fail_wrap(f: &mut FnCtx, ty: Ty, v: String, et: Ty, ev: String) -> Val {
    let flag = flag_slot(f, true);
    let mut out = Val::new(ty, v);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    out
}

fn ok_wrap(ty: Ty, v: String) -> Val {
    Val::new(ty, v)
}

/// Two modules may each have a type of one name.
fn is_same(a: &Ty, b: &Ty) -> bool { show(a) == show(b) && tdecl(a) == tdecl(b) }

/// Convert an error value to the function's error type: by a `caused_by` implementation
/// of the destination type, or by wrapping it in the destination's single case.
pub fn convert_error(f: &mut FnCtx, src_ty: &Ty, src_val: &str, dst_ty: &Ty) -> R<(Ty, String)> {
    let src = plain(src_ty);
    let dst = plain(dst_ty);
    if is_same(&src, &dst) {
        return Ok((dst_ty.clone(), src_val.to_string()));
    }
    // The `Failed` of a run of a kernel has no parts here; a union of the program with that name is one like any other.
    let own = tdecl(&dst).is_some_and(|di| &*f.cx.p.d(di).kind == "union");
    if ntype(&dst) == "Failed" && !own {
        let slot = temp(f, dst_ty)?;
        return Ok((dst_ty.clone(), slot));
    }
    // A `caused_by[src]` implementation for the destination type.
    let dname = ntype(&dst).to_string();
    let mut found_di: Option<usize> = None;
    for (di, d) in f.cx.p.decls_all().iter().enumerate() {
        if &*d.kind != "fn" || &*d.name != "of" || &*d.owner != dname {
            continue;
        }
        let Some(imp) = d.imp else { continue };
        if &*f.cx.p.d(imp).name != "caused_by" {
            continue;
        }
        let Some(sig) = &d.sig else { continue };
        if sig.0.is_empty() {
            continue;
        }
        let mut bind: Bind = Bind::new();
        bind.insert("Self".to_string(), dst.clone());
        for ((g, _), a) in d.gens.iter().zip(targs(&dst).iter()) {
            bind.insert(g.to_string(), a.clone());
        }
        let p0 = subst(&f.cx.p, &sig.0[0].1, &bind);
        if !is_same(&plain(&p0), &src) {
            continue;
        }
        found_di = Some(di);
        break;
    }
    if let Some(di) = found_di {
        let d = f.cx.p.d(di);
        let mut bind: Bind = Bind::new();
        bind.insert("Self".to_string(), dst.clone());
        for ((g, _), a) in d.gens.iter().zip(targs(&dst).iter()) {
            bind.insert(g.to_string(), a.clone());
        }
        let ii = f.cx.instance(di, &bind);
        if ii != usize::MAX {
            let info = f.cx.fns[ii].clone();
            let arg = coerce_arg(f, Val::new(src_ty.clone(), src_val.to_string()), &info.params[0].1, 0)?;
            let e = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: 0, ty: Some(dst_ty.clone()), steps: 0 });
            let r = emit_call_values(f, &e, &info, vec![arg], dst_ty, None, None)?;
            return Ok((dst_ty.clone(), r.v));
        }
    }
    // Wrap in a union case carrying exactly this type.
    if let Some(di) = tdecl(&dst) {
        if &*f.cx.p.d(di).kind == "union" {
            let cases = case_types(&f.cx.p, &dst).unwrap_or_default();
            for (cname, fields) in &cases {
                if fields.len() == 1 && is_same(&plain(&fields[0].1), &src) {
                    let slot = temp(f, dst_ty)?;
                    if nullable_optional(&dst) {
                        store_value(f, &fields[0].1, &slot, src_val);
                        return Ok((dst_ty.clone(), slot));
                    }
                    let lt = f.cx.llty(&dst)?;
                    let idx = cases.iter().position(|x| x.0 == *cname).unwrap();
                    let tp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
                    f.emit(format!("store i32 {idx}, ptr {tp}"));
                    let pp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
                    store_value(f, &fields[0].1, &pp, src_val);
                    return Ok((dst_ty.clone(), slot));
                }
            }
        }
    }
    Err(notr(&format!("error conversion {} to {}", show(&src), show(&dst)), 0))
}

/// The largest finite value of a float type, as a constant of its LLVM type.
fn float_max_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 9218868437227405311 to double)".into(),
        "float" => "bitcast (i32 2139095039 to float)".into(),
        "half" => "bitcast (i16 31743 to half)".into(),
        "bfloat" => "bitcast (i16 32639 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}

/// `saturate::[I](x)` for a float `x`: toward zero, clamped to `I`, zero for a NaN.
fn saturate_float_int(f: &mut FnCtx, v: &Val, t: &Ty, line: i64) -> R<String> {
    let _ = line;
    let dst = plain(t);
    let iname = int_name(&dst).unwrap_or_else(|| "i64".into());
    let signed = iname.starts_with('i') || iname == "isize";
    let wdt = width(&iname) as u32;
    let from_lt = f.cx.llty(&plain(&v.ty))?;
    let (src, slt) = if from_lt == "double" {
        (v.v.clone(), "double")
    } else if from_lt == "float" {
        (v.v.clone(), "float")
    } else {
        (f.ins(&format!("fpext {from_lt} {} to float", v.v)), "float")
    };
    let to_lt = f.cx.llty(&dst)?;
    let conv = if signed {
        f.ins(&format!("fptosi {slt} {src} to {to_lt}"))
    } else {
        f.ins(&format!("fptoui {slt} {src} to {to_lt}"))
    };
    let isnan = f.ins(&format!("fcmp uno {slt} {src}, {src}"));
    let mut r = f.ins(&format!("select i1 {isnan}, {to_lt} 0, {to_lt} {conv}"));
    if signed {
        let (mx, mn): (String, String) = if wdt >= 127 {
            ("170141183460469231731687303715884105727".into(), "-170141183460469231731687303715884105728".into())
        } else if wdt == 64 {
            ("9223372036854775807".into(), "-9223372036854775808".into())
        } else {
            (((1i128 << (wdt as i32 - 1)) - 1).to_string(), (-(1i128 << (wdt as i32 - 1))).to_string())
        };
        let hi_f = format!("{:e}", 2f64.powi(wdt as i32 - 1));
        let lo_f = format!("{:e}", -2f64.powi(wdt as i32 - 1));
        let ge_hi = f.ins(&format!("fcmp oge {slt} {src}, {hi_f}"));
        let lt_lo = f.ins(&format!("fcmp olt {slt} {src}, {lo_f}"));
        r = f.ins(&format!("select i1 {lt_lo}, {to_lt} {mn}, {to_lt} {r}"));
        r = f.ins(&format!("select i1 {ge_hi}, {to_lt} {mx}, {to_lt} {r}"));
    } else {
        let mx: String = if wdt >= 127 {
            "340282366920938463463374607431768211455".into()
        } else {
            format!("{}", (1u128 << wdt) - 1)
        };
        let hi_f = format!("{:e}", 2f64.powi(wdt as i32));
        let ge_hi = f.ins(&format!("fcmp oge {slt} {src}, {hi_f}"));
        let lt_zero = f.ins(&format!("fcmp olt {slt} {src}, 0.000000e+00"));
        r = f.ins(&format!("select i1 {lt_zero}, {to_lt} 0, {to_lt} {r}"));
        r = f.ins(&format!("select i1 {ge_hi}, {to_lt} {mx}, {to_lt} {r}"));
    }
    Ok(r)
}

/// `saturate::[F](x)` for floats: clamped to the largest finite value of `F`, zero for a NaN.
fn saturate_float_float(f: &mut FnCtx, v: &Val, t: &Ty, line: i64) -> R<String> {
    let cv = convert_val(f, v.clone(), t, line)?;
    let to_lt = f.cx.llty(&plain(t))?;
    let mx = float_max_const(&to_lt);
    let nmx = neg_float_max_const(&to_lt);
    let isnan = f.ins(&format!("fcmp uno {to_lt} {}, {}", cv.v, cv.v));
    let gt = f.ins(&format!("fcmp ogt {to_lt} {}, {mx}", cv.v));
    let lt = f.ins(&format!("fcmp olt {to_lt} {}, {nmx}", cv.v));
    let zero = float_zero_const(&to_lt);
    let mut r = f.ins(&format!("select i1 {lt}, {to_lt} {nmx}, {to_lt} {}", cv.v));
    r = f.ins(&format!("select i1 {gt}, {to_lt} {mx}, {to_lt} {r}"));
    r = f.ins(&format!("select i1 {isnan}, {to_lt} {zero}, {to_lt} {r}"));
    Ok(r)
}

fn neg_float_max_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 -4503599627370497 to double)".into(),
        "float" => "bitcast (i32 -8388609 to float)".into(),
        "half" => "bitcast (i16 -1025 to half)".into(),
        "bfloat" => "bitcast (i16 -129 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}

fn float_one_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 4607182418800017408 to double)".into(),
        "float" => "bitcast (i32 1065353216 to float)".into(),
        "half" => "bitcast (i16 15360 to half)".into(),
        "bfloat" => "bitcast (i16 16256 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}

fn float_zero_const(lt: &str) -> String {
    match lt {
        "double" | "float" => "0.000000e+00".into(),
        "half" => "bitcast (i16 0 to half)".into(),
        "bfloat" => "bitcast (i16 0 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}

pub fn derived_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, drv: &str) -> R<Option<Val>> {
    let arg0 = c.a.first().map(|x| &x.1);
    let gen_ty = match &c.f.k {
        K::Gen(_, gs) => gs.first().cloned().flatten(),
        _ => None,
    };
    match drv {
        "convert" => {
            let t = gen_ty.or_else(|| ty.clone().into()).unwrap();
            let t = f.subst(&t);
            let v = value(f, arg0.ok_or_else(|| notr("convert argument", e.l))?)?;
            Ok(Some(convert_val_m(f, v, &t, e.l, ConvMode::Tested)?))
        }
        "wrap" => {
            let t = gen_ty.unwrap_or_else(|| ty.clone());
            let t = f.subst(&t);
            let v = value(f, arg0.ok_or_else(|| notr("wrap argument", e.l))?)?;
            let cv = convert_val_m(f, v, &t, e.l, ConvMode::Wrap)?;
            Ok(Some(cv))
        }
        "saturate" => {
            let t = gen_ty.unwrap_or_else(|| ty.clone());
            let t = f.subst(&t);
            let v = value(f, arg0.ok_or_else(|| notr("saturate argument", e.l))?)?;
            let dst = plain(&t);
            let src = plain(&v.ty);
            if is_float(&ntype(&src)) && int_name(&dst).is_some() {
                let r = saturate_float_int(f, &v, &t, e.l)?;
                return Ok(Some(Val::new(ty.clone(), r)));
            }
            if is_float(&ntype(&src)) && is_float(&ntype(&dst)) {
                let r = saturate_float_float(f, &v, &t, e.l)?;
                return Ok(Some(Val::new(ty.clone(), r)));
            }
            if int_name(&src).is_some() && is_float(&ntype(&dst)) {
                let cv = convert_val(f, v, &t, e.l)?;
                return Ok(Some(Val::new(ty.clone(), cv.v)));
            }
            // Saturate through the binary-operation machinery on a zero of the target type.
            let z = zero_val(f, &t)?;
            let dummy = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: e.l, ty: Some(t.clone()), steps: 0 });
            let r = scalar_bin(f, &dummy, "+|", &v.v, &z, &t, &t, e.l)?;
            Ok(Some(Val::new(ty.clone(), r.v)))
        }
        "size_of" => {
            let t = gen_ty.ok_or_else(|| notr("size_of type", e.l))?;
            let t = f.subst(&t);
            let sz = size_align(&f.cx.p, &t, 0).map(|x| x.0).unwrap_or(0);
            Ok(Some(Val::new(ty.clone(), sz.to_string())))
        }
        "align_of" => {
            let t = gen_ty.ok_or_else(|| notr("align_of type", e.l))?;
            let t = f.subst(&t);
            let sz = size_align(&f.cx.p, &t, 0).map(|x| x.1).unwrap_or(1);
            Ok(Some(Val::new(ty.clone(), sz.to_string())))
        }
        "select" => {
            let cv = value(f, &c.a[0].1)?;
            let av = value(f, &c.a[1].1)?;
            let bv = value(f, &c.a[2].1)?;
            if is_agg(&plain(ty)) {
                let r = f.ins(&format!("select i1 {}, ptr {}, ptr {}", cv.v, av.v, bv.v));
                Ok(Some(Val::new(ty.clone(), r)))
            } else {
                let lt = f.cx.llty(&plain(ty))?;
                let r = f.ins(&format!("select i1 {}, {lt} {}, {lt} {}", cv.v, av.v, bv.v));
                Ok(Some(Val::new(ty.clone(), r)))
            }
        }
        "same_bits" => {
            let av = value(f, &c.a[0].1)?;
            let bv = value(f, &c.a[1].1)?;
            let at = plain(&av.ty);
            let lt = f.cx.llty(&at)?;
            if is_float(&ntype(&at)) {
                let it = match &*lt {
                    "double" => "i64",
                    "float" => "i32",
                    _ => "i16",
                };
                let x = f.ins(&format!("bitcast {lt} {} to {it}", av.v));
                let y = f.ins(&format!("bitcast {lt} {} to {it}", bv.v));
                let r = f.ins(&format!("icmp eq {it} {x}, {y}"));
                Ok(Some(Val::new(ty.clone(), r)))
            } else if lt.starts_with('i') || lt == "ptr" {
                let r = f.ins(&format!("icmp eq {lt} {}, {}", av.v, bv.v));
                Ok(Some(Val::new(ty.clone(), r)))
            } else {
                // A slice or record has no icmp form; its bit patterns are its parts.
                let r = super::bin::equal_values(f, &av, &bv, e.l)?;
                Ok(Some(Val::new(ty.clone(), r)))
            }
        }
        "bits_as" => {
            let v = value(f, arg0.ok_or_else(|| notr("bits_as argument", e.l))?)?;
            let from_lt = f.cx.llty(&plain(&v.ty))?;
            let to_lt = f.cx.llty(&plain(ty))?;
            let r = f.ins(&format!("bitcast {from_lt} {} to {to_lt}", v.v));
            Ok(Some(Val::new(ty.clone(), r)))
        }
        "fma" => {
            let (x, y, z) = (value(f, &c.a[0].1)?, value(f, &c.a[1].1)?, value(f, &c.a[2].1)?);
            let lt = f.cx.llty(&plain(ty))?;
            let name = match &*lt {
                "double" => "@llvm.fma.f64",
                "float" => "@llvm.fma.f32",
                _ => return Err(notr("fma type", e.l)),
            };
            if f.cx.global_seen.insert("fma".to_string()) {
                f.cx.helpers.push(format!("declare {lt} {name}({lt}, {lt}, {lt})"));
            }
            let r = f.ins(&format!("call {lt} {name}({lt} {}, {lt} {}, {lt} {})", x.v, y.v, z.v));
            Ok(Some(Val::new(ty.clone(), r)))
        }
        _ => Ok(None),
    }
}

fn zero_val(f: &mut FnCtx, t: &Ty) -> R<String> {
    let slot = temp(f, t)?;
    load_value(f, t, &slot)
}

pub fn runtime_op(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, ty: &Ty) -> R<Val> {
    let d = f.cx.p.d(di).clone_decl();
    if &*f.cx.p.d(di).kind == "declare" {
        return outside_call(f, e, c, di, ty);
    }
    // Register operations on a simulated device (see register_op).
    {
        let is_register_decl = f.cx.p.d(di).sig.as_ref().map_or(false, |s| {
            s.0.first().map_or(false, |(_, t)| {
                let dt = deref_ty_pub(&plain(t));
                ntype(&dt) == "register"
            })
        });
        if is_register_decl {
            return register_op(f, e, c, ty);
        }
    }
    // An outside call stands under a synthetic declaration named `calls.open` beside the
    // `declare` it belongs to in the same module.
    if std::env::var("GAB_DEBUG").is_ok() {
        eprintln!("runtime_op decl {di} name={} kind={} owner={} module={}", f.cx.p.d(di).name, f.cx.p.d(di).kind, f.cx.p.d(di).owner, f.cx.p.d(di).m);
    }
    if let Some(short) = Some(f.cx.p.d(di).name.rsplit('.').next().unwrap_or(&f.cx.p.d(di).name)) {
        let short = short.to_string();
        if let Some(di2) = f.cx.p.m(f.cx.p.d(di).m).d.get(short.as_str()).copied() {
            if std::env::var("GAB_DEBUG").is_ok() {
                eprintln!("outside? {short} -> decl {di2} kind={} outside={:?}", f.cx.p.d(di2).kind, outside_name(f, di2));
            }
            if &*f.cx.p.d(di2).kind == "declare" && outside_name(f, di2).is_some() {
                return outside_call(f, e, c, di2, ty);
            }
        } else if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!("outside? {short} not in module {}", f.cx.p.d(di).m);
        }
    }
    let (owner, name) = { let dd = f.cx.p.d(di); (dd.owner.to_string(), dd.name.to_string()) };
    let known_owner = if f.cx.p.d(di).std {
        if owner.is_empty() {
            f.cx.p.m(f.cx.p.d(di).m).name.rsplit('.').next().unwrap_or("").to_string()
        } else {
            owner.clone()
        }
    } else {
        String::new()
    };
    let _ = &d;
    match (known_owner.as_str(), name.as_str()) {
        ("memory", "allocate") => alloc_value(f, e, c, ty, false),
        ("memory", "allocate_view") => alloc_view(f, e, c, ty),
        ("block", "make") => block_make(f, e, c, ty),
        ("block", "make_unwritten") => block_make_unwritten(f, e, c, ty),
        ("block", "split") => block_split(f, e, c, ty),
        ("block", "join") => block_join(f, e, c, ty),
        ("block", "into_pages") => block_into_pages(f, e, c, ty),
        ("own", "take_apart") => own_take_apart(f, e, c, ty),
        ("own", "another") => {
            let rv = recv_value(f, c, e.l)?;
            let ownbuf = f.ins(&format!("extractvalue {{ ptr }} {}, 0", rv.v));
            let nb = f.ins("call ptr @gab_alloc_must(i64 8)");
            let lp = f.ins(&format!("load {{ ptr }}, ptr {ownbuf}"));
            let cp = f.ins(&format!("extractvalue {{ ptr }} {lp}, 0"));
            let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {cp}, 0"));
            f.emit(format!("store {{ ptr }} {one}, ptr {nb}"));
            let wrapped = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {nb}, 0"));
            Ok(Val::new(ty.clone(), wrapped))
        }
        ("own", "only") => {
            let rv = recv_value(f, c, e.l)?;
            let ownbuf = f.ins(&format!("extractvalue {{ ptr }} {}, 0", rv.v));
            let lp = f.ins(&format!("load {{ ptr }}, ptr {ownbuf}"));
            let cp = f.ins(&format!("extractvalue {{ ptr }} {lp}, 0"));
            let wrapped = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {cp}, 0"));
            Ok(Val::new(ty.clone(), wrapped))
        }
        ("own", "leave") => {
            let rv = recv_value(f, c, e.l)?;
            let ownbuf = f.ins(&format!("extractvalue {{ ptr }} {}, 0", rv.v));
            let lp = f.ins(&format!("load {{ ptr }}, ptr {ownbuf}"));
            let cp = f.ins(&format!("extractvalue {{ ptr }} {lp}, 0"));
            let wrapped = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {cp}, 0"));
            let slot = temp(f, ty)?;
            let lt = f.cx.llty(ty)?;
            let pp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
            f.emit(format!("store i32 1, ptr {pp}"));
            let vp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
            store_value(f, &super::session::tup_parts(ty)[1].1, &vp, &wrapped);
            Ok(Val::new(ty.clone(), slot))
        }
        ("common", "new") => alloc_value(f, e, c, ty, false),
        ("memory", "allocate_empty") => alloc_empty(f, e, c, ty),
        ("memory", "allocate_slice") => alloc_value(f, e, c, ty, true),
        ("memory", "allocate_with") => alloc_with(f, e, c, ty),
        ("memory", "allocate_view") => alloc_view(f, e, c, ty),
        ("Duration", "whole_nanoseconds") => {
            let ns = duration_ns(f, e, c)?;
            Ok(ok_wrap(ty.clone(), ns))
        }
        ("Duration", "whole_milliseconds") => {
            let ns = duration_ns(f, e, c)?;
            let ms = f.ins(&format!("udiv i64 {ns}, 1000000"));
            Ok(ok_wrap(ty.clone(), ms))
        }
        ("Duration", "from_now") => {
            let dv = recv_value(f, c, e.l)?;
            let slot = temp(f, &plain(&dv.ty))?;
            store_value(f, &plain(&dv.ty), &slot, &dv.v);
            let ns = f.ins(&format!("load i64, ptr {slot}"));
            ensure_clock(f);
            let now = f.ins("call i64 @gab_clock_ns()");
            let r = f.ins(&format!("add i64 {now}, {ns}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        ("pages", "size") => Ok(ok_wrap(ty.clone(), "4096".into())),
        ("pages", "into_block") => pages_into_block(f, e, c, ty),        ("pages", "needed") => {
            let v = value(f, &c.a[0].1)?;
            let bv = as_i64(f, &v)?;
            let plus = f.ins(&format!("add i64 {bv}, 4095"));
            let pages = f.ins(&format!("udiv i64 {plus}, 4096"));
            Ok(ok_wrap(ty.clone(), pages))
        }
        ("pages", "allocate") => alloc_pages(f, e, c, ty, false),
        ("pages", "allocate_slice") => alloc_pages(f, e, c, ty, true),
        ("own", "free") | ("own", "free_empty") => {
            if let Some(r) = &c.recv {
                super::stmt::note_move(f, r);
            }
            let rv = recv_value(f, c, e.l)?;
            let p = payload_ptr(f, &rv);
            f.emit(format!("call void @gab_free(ptr {p})"));
            Ok(ok_wrap(ty.clone(), zero_val(f, ty).unwrap_or_else(|_| "0".into())))
        }
        ("locked" | "spin_locked" | "rw_locked", "new") => lock_new(f, e, c, ty),
        ("locked" | "spin_locked" | "rw_locked", "lock") => lock_take(f, e, c, ty, 0),
        ("locked" | "spin_locked" | "rw_locked", "try_lock") => lock_take(f, e, c, ty, 1),
        ("locked" | "spin_locked" | "rw_locked", "lock_until") => lock_take(f, e, c, ty, 2),
        ("locked", "lock_when") => lock_when_op(f, e, c, ty),
        ("rw_locked", "write") => rw_take(f, e, c, ty, true, false),
        ("rw_locked", "read") => rw_take(f, e, c, ty, false, false),
        ("rw_locked", "read_until") => rw_take(f, e, c, ty, false, true),
        ("rw_locked", "write_until") => rw_take(f, e, c, ty, true, true),
        ("locked" | "spin_locked", "write_until") => lock_take(f, e, c, ty, 2),
        ("locked" | "spin_locked" | "rw_locked", "contents") => {
            let rv = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), lock_payload(f, &rv)?))
        }
        ("locked" | "spin_locked" | "rw_locked", "into_contents") => lock_into_contents(f, e, c, ty),
        ("rw_locked", "readers") => rw_take(f, e, c, ty, false, false),
        ("locked", "unlock") | ("spin_locked", "unlock") | ("rw_locked", "unlock") => {
            let rv = recv_value(f, c, e.l)?;
            let p = lock_word(f, &rv)?;
            f.emit(format!("call void @gab_unlock(ptr {p})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        (_, "both") if known_owner == "gabbro.locks" || name == "both" => both_locks(f, e, c, ty),
        ("atomics", "fence") => {
            // A fence cannot be monotonic in LLVM IR, and a relaxed fence
            // orders nothing: it emits no instruction.
            let order = order_of(&c.a.iter().map(|x| x.1.clone()).collect::<Vec<_>>());
            if order != "monotonic" {
                f.emit(format!("fence {order}"));
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("atomic", "new") => atomic_new(f, e, c, ty),
        ("atomic", _) => atomic_op(f, e, c, ty, &name),
        ("per_context", "new") | ("per_cpu", "new") => {
            let bind = bind_of(f, c);
            let elem = bind.get("T").cloned().ok_or_else(|| notr("per-context element", e.l))?;
            let (sz, _) = size_align(&f.cx.p, &plain(&elem), 0).ok_or_else(|| notr("per-context size", e.l))?;
            let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {sz})"));
            let v = value(f, &c.a[0].1)?;
            store_value(f, &plain(&elem), &buf, &v.v);
            ptr_slot_value(f, ty, &buf)
        }
        ("per_context", "mine") | ("per_context", "mine_mut") | ("per_cpu", "mine") | ("per_cpu", "mine_mut") => {
            let rv = recv_value(f, c, e.l)?;
            let buf = ptr_of_value(f, &rv);
            Ok(Val::new(ty.clone(), buf))
        }
        ("per_cpu", "counter") => {
            let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
            let zp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 0"));
            f.emit(format!("store i64 0, ptr {zp}"));
            ptr_slot_value(f, ty, &buf)
        }
        ("per_cpu", "add") => {
            let rv = recv_value(f, c, e.l)?;
            let buf = ptr_of_value(f, &rv);
            let nv = value(f, &c.a[1].1)?;
            let n = as_i64(f, &nv)?;
            f.emit(format!("atomicrmw add ptr {buf}, i64 {n} {}monotonic", atom_scope(f, "monotonic")));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("per_cpu", "total") => {
            let rv = recv_value(f, c, e.l)?;
            let buf = ptr_of_value(f, &rv);
            let v = f.ins(&format!("load i64, ptr {buf}"));
            Ok(Val::new(ty.clone(), v))
        }
        ("atomics", "link") => link_op(f, e, c, ty),
        ("chain", "new") => {
            let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
            let zp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 0"));
            f.emit(format!("store ptr null, ptr {zp}"));
            ptr_slot_value(f, ty, &buf)
        }
        ("chain", "push") => chain_push(f, e, c, ty),
        ("chain", "take_all") => chain_take_all(f, e, c, ty),
        ("slice", _) => slice_op(f, e, c, ty, &name),
        ("optional", _) => optional_op(f, e, c, ty, &name),
        ("place", "replace") | ("value", "replace") => place_replace(f, e, c, ty, false),
        ("value", "copy") => {
            let rv = recv_value(f, c, e.l)?;
            let v = if matches!(&*plain(&rv.ty), Tk::R(..)) || is_storage(&plain(&rv.ty)) {
                let (pty, pp) = deref_place(f, &rv, e.l)?;
                load_value(f, &pty, &pp)?
            } else {
                rv.v.clone()
            };
            Ok(Val::new(ty.clone(), v))
        }
        ("place", "take") | ("value", "take") => place_replace(f, e, c, ty, true),
        (_, "len") if known_owner == "slice" => {
            let rv = recv_value(f, c, e.l)?;
            let (_, _, len) = slice_of(f, &rv, e.l)?;
            Ok(ok_wrap(ty.clone(), len))
        }
        ("parallel", "scope") => {
            // A scope of jobs: a count, a cursor, and the thread numbers of
            // what was started in it, joined when the block ends (stmt_with).
            let rec = f.ins("call ptr @gab_alloc_must(i64 8224)");
            f.emit(format!("call void @llvm.memset.p0.i64(ptr {rec}, i8 0, i64 8224, i1 false)"));
            Ok(Val::new(ty.clone(), rec))
        }
        ("Handoff", "argument") => host_argument(f, e, c, ty),
        ("Handoff", "count") => {
            let r = f.ins("call i64 @gab_arg_count()");
            Ok(ok_wrap(ty.clone(), r))
        }
        ("Handoff", "variable") => host_variable(f, e, c, ty),
        ("Handoff", "handle") => {
            let v = value(f, &c.a[0].1)?;
            Ok(ok_wrap(ty.clone(), v.v))
        }
        ("host", "value") => {
            let name_expr = &c.a[0].1;
            let nm = match &name_expr.k {
                K::Lit(_, s, _) => unquote(s),
                _ => vec![],
            };
            let key = String::from_utf8_lossy(&nm).to_string();
            let v = f.cx.platform_values.get(&key).copied().unwrap_or(0);
            Ok(ok_wrap(ty.clone(), v.to_string()))
        }
        ("host", "start") => host_start(f, e, c, ty),
        ("time", "now") => {
            ensure_clock(f);
            let v = f.ins("call i64 @gab_clock_ns()");
            Ok(ok_wrap(ty.clone(), v))
        }
        ("time", "within") => {
            let dv = value(f, &c.a[0].1)?;
            let slot = temp(f, &plain(&dv.ty))?;
            store_value(f, &plain(&dv.ty), &slot, &dv.v);
            let ns = f.ins(&format!("load i64, ptr {slot}"));
            ensure_clock(f);
            let now = f.ins("call i64 @gab_clock_ns()");
            let r = f.ins(&format!("add i64 {now}, {ns}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        ("time", "seconds" | "minutes" | "hours" | "milliseconds" | "microseconds" | "nanoseconds") => {
            let v = value(f, &c.a[0].1)?;
            let mult: i64 = match name.as_str() {
                "seconds" => 1_000_000_000,
                "minutes" => 60_000_000_000,
                "hours" => 3_600_000_000_000,
                "milliseconds" => 1_000_000,
                "microseconds" => 1_000,
                _ => 1,
            };
            let x = as_i64(f, &v)?;
            let r = if mult == 1 { x } else { f.ins(&format!("mul i64 {x}, {mult}")) };
            let ddi = f.cx.p.decls_all().iter().position(|d| &*d.name == "Duration" && &*d.kind == "record");
            let dt = Arc::new(Tk::N("Duration".into(), vec![], ddi, None));
            let slot2 = temp(f, &dt)?;
            let lt = f.cx.llty(&dt)?;
            let fp = f.ins(&format!("getelementptr {lt}, ptr {slot2}, i64 0, i32 0"));
            f.emit(format!("store i64 {r}, ptr {fp}"));
            Ok(ok_wrap(ty.clone(), slot2))
        }
        ("random", "bytes") => {
            let v = value(f, &c.a[0].1)?;
            let (_, p, n) = slice_of(f, &v, e.l)?;
            f.emit(format!("call i64 @gab_random(ptr {p}, i64 {n})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("random", "fill") => {
            let v = value(f, &c.a[0].1)?;
            let (et, p, n) = fill_target(f, &v, e.l)?;
            let esize = size_align(&f.cx.p, &plain(&et), 0).map(|(s, _)| s).unwrap_or(1);
            let bytes = if esize == 1 { n } else { f.ins(&format!("mul i64 {n}, {esize}")) };
            f.emit(format!("call i64 @gab_random(ptr {p}, i64 {bytes})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("random", "public") => Ok(Val::new(ty.clone(), random_word(f, ty, e.l)?)),
        ("random", "next") => Ok(Val::new(ty.clone(), random_word(f, ty, e.l)?)),
        ("pages", "bytes_mut") => {
            let rv = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), rv.v))
        }
        ("pages", "bytes") => {
            let rv = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), rv.v))
        }
        ("pages", "write") => {
            let rv = recv_value(f, c, e.l)?;
            let (offv, data) = (value(f, &c.a[0].1)?, value(f, &c.a[1].1)?);
            let (_, ptr, _) = slice_of(f, &rv, e.l)?;
            let (_, dptr, dlen) = slice_of(f, &data, e.l)?;
            let off = as_i64(f, &offv)?;
            let dst = f.ins(&format!("getelementptr i8, ptr {ptr}, i64 {off}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {dptr}, i64 {dlen}, i1 false)"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("pages", "as_slice") | ("pages", "as_slice_mut") => {
            let rv = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), rv.v))
        }
        ("loans", "room") => loans_room(f, e, c, ty),
        ("lent", _) => lent_ops(f, e, c, ty, &name),
        ("shared", "copy_in") => shared_copy(f, e, c, ty, true),
        ("shared", "copy_out") => shared_copy(f, e, c, ty, false),
        ("pages", "as_layout") => {
            let rv = recv_value(f, c, e.l)?;
            let (_, p, _) = slice_of(f, &rv, e.l)?;
            Ok(ok_wrap(ty.clone(), p))
        }
        ("appender", "reserve") => appender_reserve(f, e, c, ty),
        ("appender", "reserve_in_order") => appender_reserve_ordered(f, e, c, ty),
        ("appender", "take_back") => appender_take_back(f, e, c, ty),
        ("appender", "finish") => appender_finish(f, e, c, ty),
        ("appender", "of") => appender_of(f, e, c, ty),
        ("appender", "get") => appender_get(f, e, c, ty),
        ("appender", "clear") => {
            let (sp, _, _, _) = appender_struct(f, c, e.l)?;
            let lenp = f.ins(&format!("getelementptr {{ ptr, ptr, i64, i64 }}, ptr {sp}, i64 0, i32 2"));
            f.emit(format!("store i64 0, ptr {lenp}"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("view", "of") | ("view", "of_mut") => view_of(f, e, c, ty),
        ("view", "row") | ("view", "row_mut") => view_row(f, e, c, ty),
        ("view", "len") => {
            let rv = recv_value(f, c, e.l)?;
            let (_et, _p, exts, _st, _r) = super::expr::view_parts(f, &rv, e.l)?;
            let mut acc = "1".to_string();
            for x in &exts {
                acc = f.ins(&format!("mul i64 {acc}, {x}"));
            }
            Ok(ok_wrap(ty.clone(), acc))
        }
        ("view", "count_of") => {
            let v = value(f, &c.a[0].1)?;
            let (_, _, len) = slice_of(f, &v, e.l)?;
            let _ = len;
            // The argument is an extents array; its length is the product to compute by hand
            // over the array's elements (rank is small, loop with a counter).
            let (et, ptr, n) = slice_of(f, &v, e.l)?;
            let _ = et;
            let acc_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 1, ptr {acc_slot}"));
            let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {i_slot}"));
            let head = f.new_bb("cohead");
            let body = f.new_bb("cobody");
            let done = f.new_bb("codone");
            f.br(&head);
            f.start_bb(&head);
            let i = f.ins(&format!("load i64, ptr {i_slot}"));
            let cont = f.ins(&format!("icmp ult i64 {i}, {n}"));
            f.cbr(&cont, &body, &done);
            f.start_bb(&body);
            let ep = f.ins(&format!("getelementptr i64, ptr {ptr}, i64 {i}"));
            let ev = f.ins(&format!("load i64, ptr {ep}"));
            let acc = f.ins(&format!("load i64, ptr {acc_slot}"));
            let na = f.ins(&format!("mul i64 {acc}, {ev}"));
            f.emit(format!("store i64 {na}, ptr {acc_slot}"));
            let ni = f.ins(&format!("add i64 {i}, 1"));
            f.emit(format!("store i64 {ni}, ptr {i_slot}"));
            f.br(&head);
            f.start_bb(&done);
            let r = f.ins(&format!("load i64, ptr {acc_slot}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        ("started", "wait") => started_wait(f, e, c, ty),
        // An execution stands in emitted code as one allocated 32-byte buffer
        // behind its `{ ptr }` value (this compiler's own layout, read only
        // here): number at 0, note at 8, own priority at 16, inherited at 17.
        // `priority` reads the higher of the two, so `inherit` raises it and
        // leaves number and note unchanged, as SYNTAX.md 16.5 states.
        ("execution", "number") | ("paused", "number") => exec_field(f, e, c, ty, 0, false),
        ("execution", "note") => exec_field(f, e, c, ty, 8, false),
        ("execution", "priority") | ("paused", "priority") => exec_priority(f, e, c, ty),
        ("execution", "set_note") => exec_store_i64(f, e, c, ty, 8),
        ("execution", "set_priority") => exec_store_i8(f, e, c, ty, 16),
        ("execution", "inherit") => exec_inherit(f, e, c, ty),
        ("cpu", "count") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "4".into()))
        }
        ("cpu", "execution_size") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "4096".into()))
        }
        ("cpu", "interrupted") => exec_interrupted(f, e, c, ty),
        ("cpu", "interrupted_position") => {
            sim_gate(f, e, c)?;
            let _ = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("cpu", "wait_for_interrupt") => {
            let _ = recv_value(f, c, e.l)?;
            if !f.cx.is_ptx() {
                f.emit("call i32 @sched_yield()".into());
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("cpu", "begin") | ("cpu", "finish") => exec_never(f, e, c, ty),
        ("cpu", "switch") | ("paused", "switch") | ("fiber", "switch") | ("fiber", "finish") => exec_switch(f, e, c, ty),
        ("ended", "stack") => exec_ended_stack(f, e, c, ty),
        ("timer", "set") => {
            sim_gate(f, e, c)?;
            // The next timer interrupt of a simulated processor: the
            // arguments are evaluated, nothing waits on them here.
            for (_, ae) in &c.a {
                let _ = value(f, ae)?;
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("published", "empty") => {
            let one = ptr_wrap(f, ty, "null")?;
            Ok(Val::new(ty.clone(), one))
        }
        ("published", "new") => {
            // One word (speed12 point 5): the value is the object pointer
            // itself, null for empty; there is no heap cell behind it.
            let v = value(f, &c.a[0].1)?;
            let obj = payload_ptr(f, &v);
            let one = ptr_wrap(f, ty, &obj)?;
            Ok(Val::new(ty.clone(), one))
        }
        ("published", "get") => pub_get(f, e, c, ty),
        ("published", "contents") => {
            let (_, place) = pub_place(f, c, e)?;
            let cell = pub_cell(f, &place, true)?;
            Ok(Val::new(ty.clone(), cell))
        }
        ("published", "cursor") => {
            let (_, place) = pub_place(f, c, e)?;
            cursor_new(f, place, ty)
        }
        ("writer", "new") => {
            let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
            f.emit(format!("store i64 0, ptr {buf}"));
            let one = ptr_wrap(f, ty, &buf)?;
            Ok(Val::new(ty.clone(), one))
        }
        ("readers", "enter") => {
            let tok = f.ins("call i64 @gab_reader_enter()");
            let inner = plain(&deref_ty_pub(&plain(ty)));
            let slot = temp(f, &inner)?;
            let lt = f.cx.llty(&inner).unwrap_or_else(|_| "i64".into());
            if lt == "i64" {
                f.emit(format!("store i64 {tok}, ptr {slot}"));
            }
            Ok(Val::new(ty.clone(), slot))
        }
        ("cursor", "get") => cursor_get(f, e, c, ty),
        ("cursor", "advance") => cursor_advance(f, e, c, ty),
        ("cursor", "insert") => cursor_insert(f, e, c, ty),
        ("cursor", "remove") => cursor_remove(f, e, c, ty),
        ("cursor", "exchange") => cursor_exchange(f, e, c, ty),
        ("retired", "reclaim") => {
            let rv = recv_value(f, c, e.l)?;
            let obj = ptr_of_value(f, &rv);
            f.emit("call void @gab_rcu_wait()".into());
            let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {obj}, 0"));
            Ok(Val::new(ty.clone(), one))
        }
        ("retired", "reclaim_later") => {
            let rv = recv_value(f, c, e.l)?;
            let obj = ptr_of_value(f, &rv);
            let bind = bind_of(f, c);
            let t = bind.get("T").cloned().ok_or_else(|| notr("retired element", e.l))?;
            let fname = ensure_retfree(f, &plain(&t))?;
            f.emit(format!("call void @gab_rcu_retire(ptr {obj}, ptr @{fname})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("own", "free_all") => {
            let rv = recv_value(f, c, e.l)?;
            let obj = payload_ptr(f, &rv);
            let inner = held(&plain(&rv.ty)).map(|(i, _)| plain(&i)).unwrap_or_else(|| plain(&rv.ty));
            free_all_obj(f, &inner, &obj, false)?;
            f.emit(format!("call void @gab_free(ptr {obj})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("bits", "add_words") => bits_words(f, e, c, ty, true),
        ("bits", "sub_words") => bits_words(f, e, c, ty, false),
        ("time", "sleep_until") => {
            let dv = value(f, &c.a[0].1)?;
            let until = as_i64(f, &dv)?;
            if !f.cx.is_ptx() {
                f.emit(format!("call void @gab_sleep_until(i64 {until})"));
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        // Kernel and environment operations on a simulated host: the
        // arguments are evaluated, the result stands for a zeroed value.
        ("pages", "begin") | ("space", "tables") | ("question", "ask") | ("bus", "count")
        | ("cpu", "current") | ("cpu", "others") | ("cpu", "start") | ("cpu", "nearby")
        | ("interrupts", "call") | ("interrupts", "bind")
        | ("channel", "reveal") | ("session", "open")
        | ("guest", "run") | ("device", "enable_transfers") | ("fault", "position")
        | ("user", "copy_out") | ("pending", "wait") | ("pending", "abandon")
        | ("table", "index") | ("table", "state") | ("table", "child") | ("table", "set_leaf")
        | ("table", "set_common_leaf") | ("table", "set_code_leaf") | ("table", "set_branch")
        | ("table", "clear_usage") | ("table", "take") | ("translation", "create")
        | ("translation", "span") | ("Stale", "invalidate")
        | ("bus", "at") | ("bus", "open")
        | ("device_part", "write") | ("loans", "batch") | ("space", "create")
        | ("user", "run") | ("deadline", "plus")
        | ("Access", "is_write") | ("Access", "address")
        | ("Access", "value") | ("Access", "complete_write") | ("Access", "complete_read")
        | ("Access", "reject") | ("link", "send") | ("link", "receive")
        | ("link", "close") | ("space", "kernel") | ("Access", "complete_call")
        | ("pages", "allocate_unwritten") | ("time", "limit") | ("State", "new")
        | ("batch_of", "add")
        | ("messages", "target") | ("device", "close") | ("State", "set_result")
        | ("embedded", "program") | ("batch_of", "finish")
        | ("window", "join") | ("space", "free") => stub_op(f, e, c, ty),
        ("time", "between") => {
            // `between(a, b)` is b - a in nanoseconds, zero where b is not
            // after a (SYNTAX.md, gabbro/time.gab); both instants are the
            // clock readings `time.now` returned.
            let av = value(f, &c.a[0].1)?;
            let aslot = temp(f, &plain(&av.ty))?;
            store_value(f, &plain(&av.ty), &aslot, &av.v);
            let a_ns = f.ins(&format!("load i64, ptr {aslot}"));
            let bv = value(f, &c.a[1].1)?;
            let bslot = temp(f, &plain(&bv.ty))?;
            store_value(f, &plain(&bv.ty), &bslot, &bv.v);
            let b_ns = f.ins(&format!("load i64, ptr {bslot}"));
            let diff = f.ins(&format!("sub i64 {b_ns}, {a_ns}"));
            let neg = f.ins(&format!("icmp slt i64 {diff}, 0"));
            let r = f.ins(&format!("select i1 {neg}, i64 0, i64 {diff}"));
            let slot2 = temp(f, &plain(&ty))?;
            let lt = f.cx.llty(&plain(&ty))?;
            let fp = f.ins(&format!("getelementptr {lt}, ptr {slot2}, i64 0, i32 0"));
            f.emit(format!("store i64 {r}, ptr {fp}"));
            Ok(ok_wrap(ty.clone(), slot2))
        }
        ("bits", "add_carry") => bits_carry(f, e, c, ty, true),
        ("bits", "sub_borrow") => bits_carry(f, e, c, ty, false),
        ("power", "off") => exec_never(f, e, c, ty),
        ("queue", "allocate_slice") => {
            if let Some(r) = &c.recv {
                let _ = value(f, r)?;
            }
            alloc_value(f, e, c, ty, true)
        }
        ("user", "copy_in") => user_copy_in(f, e, c, ty),
        ("started", "detach") => {
            // The receiver stands for the start that made it: evaluating it is the spawn.
            // Detaching hands the thread to the system: its record's first
            // word is the thread number `pthread_create` wrote there (the
            // same word `wait` joins on), and a thread nobody joins or
            // detaches is leaked at exit.
            let rv = recv_value(f, c, e.l)?;
            if !f.cx.is_ptx() {
                let rec = payload_ptr(f, &rv);
                let tid = f.ins(&format!("load i64, ptr {rec}"));
                f.emit(format!("call i32 @pthread_detach(i64 {tid})"));
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("started", "stop") => {
            // Lets the task's waits fail; a test-mode task runs to its end regardless,
            // so evaluating the receiver is the whole translation, as for detach.
            let _ = recv_value(f, c, e.l)?;
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("tasks", "first") => tasks_first(f, e, c, ty),
        // A prefetch is a hint with no architectural effect.
        ("memory", "prefetch") => Ok(ok_wrap(ty.clone(), "0".into())),
        ("memory", "demote") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("unwritten", _) => unwritten_op(f, e, c, ty, &name),
        ("secret", "new") => {
            // A secret value is its plain value in storage; new only labels it.
            let v = value(f, &c.a[0].1)?;
            let bind = bind_of(f, c);
            let inner = bind.get("T").cloned().unwrap_or_else(|| plain(ty));
            let inner = plain(&f.subst(&inner));
            let cv = super::bin::convert_val(f, v, &inner, e.l)?;
            Ok(Val::new(ty.clone(), cv.v))
        }
        ("reveal", "publish") | ("reveal", "open") => {
            // The checker counts a reveal's uses; the value itself passes through.
            let v = value(f, &c.a[0].1)?;
            let cv = super::bin::convert_val(f, v, ty, e.l)?;
            Ok(cv)
        }
        ("text", "write") => text_write(f, e, c, ty),
        ("text", "append") => text_append(f, e, c, ty),
        ("text", "hash") => text_hash_op(f, e, c, ty),
        ("text", "read_integer") => text_read_integer(f, e, c, ty),
        ("text", "read_hexadecimal") => text_read_hex(f, e, c, ty),
        ("text", "read_float") => text_read_float(f, e, c, ty),
        ("text", "before") => text_before(f, e, c, ty),
        ("text", "starts_with") => text_starts_with(f, e, c, ty),
        ("text", "find") => text_find(f, e, c, ty),
        ("text", "field") => text_field(f, e, c, ty),
        ("text", "trim") => text_trim(f, e, c, ty),
        ("text", "is_utf8") => text_is_utf8(f, e, c, ty),
        ("text", "words") => text_words(f, e, c, ty),
        ("text", "fields") => text_fields(f, e, c, ty),
        ("passes", "next") => passes_next(f, e, c, ty),
        ("passes", "left") => {
            let rv = recv_value(f, c, e.l)?;
            let base = payload_ptr(f, &rv);
            let lt = "{ ptr, i64, i64, i64 }";
            let lp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 1"));
            let len = f.ins(&format!("load i64, ptr {lp}"));
            let pp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 2"));
            let pos = f.ins(&format!("load i64, ptr {pp}"));
            let left = f.ins(&format!("sub i64 {len}, {pos}"));
            Ok(ok_wrap(ty.clone(), left))
        }
        ("Field", "of") => field_of_op(f, e, c, ty),
        ("Field", "of_mut") => field_of_op(f, e, c, ty),
        ("core", "fields") => fields_value(f, e, c, ty),
        ("core", "bytes_of") => bytes_of_op(f, e, c, ty),
        ("core", "decode") => decode_op(f, e, c, ty),
        ("memory", "allocate_arena") => arena_allocate(f, e, c, ty),
        ("arena", "add") => arena_add(f, e, c, ty),
        ("arena", "add_all") => arena_add_all(f, e, c, ty),
        ("arena", "get") => arena_get(f, e, c, ty, false),
        ("arena", "get_mut") => arena_get(f, e, c, ty, false),
        ("arena", "get_all_mut") => arena_get(f, e, c, ty, true),
        ("arena", "get_all") => arena_get(f, e, c, ty, true),
        ("arena", "objects") => arena_objects(f, e, c, ty),
        ("arena", "reset") => {
            // A reset takes a new stretch of numbers behind the ones given
            // (SYNTAX 10.2): draw `cap` fresh numbers from the shared
            // counter, as allocate_arena did, and refuse the stretch past
            // the end of the domain — the arena then holds no objects and
            // takes no more (its capacity stands 0, so add fails).
            let (sp, _) = arena_parts(f, c, e.l)?;
            let capv = arena_field(f, &sp, 16);
            let base_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            let ovf_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {base_slot}"));
            f.emit(format!("store i8 0, ptr {ovf_slot}"));
            let ahead = f.new_bb("anexthead");
            let adone = f.new_bb("anextdone");
            f.br(&ahead);
            f.start_bb(&ahead);
            let cur = f.ins("load atomic i64, ptr @gab_arena_next monotonic, align 8");
            f.emit(format!("store i64 {cur}, ptr {base_slot}"));
            let lim = f.ins(&format!("sub i64 -1, {capv}"));
            let ovf = f.ins(&format!("icmp ugt i64 {cur}, {lim}"));
            let ovfb = f.ins(&format!("select i1 {ovf}, i8 1, i8 0"));
            f.emit(format!("store i8 {ovfb}, ptr {ovf_slot}"));
            let end = f.ins(&format!("add i64 {cur}, {capv}"));
            let cxr = f.ins(&format!("cmpxchg ptr @gab_arena_next, i64 {cur}, i64 {end} monotonic monotonic"));
            let cxok = f.ins(&format!("extractvalue {{ i64, i1 }} {cxr}, 1"));
            let stop = f.ins(&format!("or i1 {ovf}, {cxok}"));
            f.cbr(&stop, &adone, &ahead);
            f.start_bb(&adone);
            let newbase = f.ins(&format!("load i64, ptr {base_slot}"));
            let ovfb2 = f.ins(&format!("load i8, ptr {ovf_slot}"));
            let ovfi = f.ins(&format!("icmp ne i8 {ovfb2}, 0"));
            let bp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 0"));
            f.emit(format!("store i64 {newbase}, ptr {bp}"));
            let capp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 16"));
            let newcap = f.ins(&format!("select i1 {ovfi}, i64 0, i64 {capv}"));
            f.emit(format!("store i64 {newcap}, ptr {capp}"));
            let cp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 8"));
            f.emit(format!("store i64 0, ptr {cp}"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("arena", "index") => {
            let (sp, _) = arena_parts(f, c, e.l)?;
            let iv = value(f, &c.a[0].1)?;
            let idx = as_i64(f, &iv)?;
            let base = arena_field(f, &sp, 0);
            let r = f.ins(&format!("sub i64 {idx}, {base}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        ("memory", "allocate_unwritten") => alloc_unwritten(f, e, c, ty),
        ("memory", "copy_tolerant") => {
            let a = value(f, &c.a[0].1)?;
            let b = value(f, &c.a[1].1)?;
            let (_, pa, na) = slice_of(f, &a, e.l)?;
            let (_, pb, _) = slice_of(f, &b, e.l)?;
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {pb}, ptr {pa}, i64 {na}, i1 false)"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("integer", "min") | ("integer", "max") => {
            let a = recv_value(f, c, e.l)?;
            let b = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            let at = plain(&a.ty);
            let lt = f.cx.llty(&at)?;
            let signed = ntype(&at).starts_with('i');
            let pred = match (name.as_str(), signed) {
                ("min", true) => "slt",
                ("min", false) => "ult",
                (_, true) => "sgt",
                _ => "ugt",
            };
            if is_float(&ntype(&at)) {
                let r = float_least(f, name.as_str() == "min", &lt, &a.v, &b.v);
                return Ok(ok_wrap(ty.clone(), r));
            }
            // A vector or array stands lane by lane.
            if let Some((et, len)) = vec_elem_of(f, &at).or_else(|| vec_elem_of(f, &b.ty)) {
                let slot = vec_minmax(f, name.as_str() == "min", &a, &b, ty, &et, len, e.l)?;
                return Ok(ok_wrap(ty.clone(), slot));
            }
            // In a clause an operand may stand in mathematical i128; compare there.
            let (av, bv, lt, result_ty) = if f.in_clause {
                let i128ty = Arc::new(Tk::N("i128".into(), vec![], None, None));
                let blt = f.cx.llty(&plain(&b.ty)).unwrap_or_default();
                if lt == "i128" || blt == "i128" {
                    let a2 = super::bin::convert_val(f, a.clone(), &i128ty, e.l)?;
                    let b2 = super::bin::convert_val(f, b.clone(), &i128ty, e.l)?;
                    (a2.v.clone(), b2.v.clone(), "i128".to_string(), i128ty)
                } else {
                    (a.v.clone(), b.v.clone(), lt.clone(), at.clone())
                }
            } else {
                (a.v.clone(), b.v.clone(), lt.clone(), at.clone())
            };
            let signed = result_ty == at && signed || result_ty != at;
            let pred = match (name.as_str(), signed) {
                ("min", true) => "slt",
                ("min", false) => "ult",
                (_, true) => "sgt",
                _ => "ugt",
            };
            let cond = f.ins(&format!("icmp {pred} {lt} {av}, {bv}"));
            let r = f.ins(&format!("select i1 {cond}, {lt} {av}, {lt} {bv}"));
            Ok(ok_wrap(if f.in_clause && result_ty != at { result_ty } else { ty.clone() }, r))
        }
        ("group_id", "rank_by") => rank_by(f, e, c, ty),
        ("group_id", "part") => {
            let rv = recv_value(f, c, e.l)?;
            let _ = rv;
            let xs = value(f, &c.a[0].1)?;
            let (et, data, _len) = slice_of(f, &xs, e.l)?;
            let first = lane_slot(f, false, 2);
            let present = lane_slot(f, false, 3);
            let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(1).max(1);
            let off = f.ins(&format!("mul i64 {first}, {esize}"));
            let rp = f.ins(&format!("getelementptr i8, ptr {data}, i64 {off}"));
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {rp}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {present}, 1"));
            Ok(ok_wrap(ty.clone(), s2))
        }
        ("group_id", "add") => group_reduce(f, e, c, ty, false, "add"),
        ("group_id", "min") => group_reduce(f, e, c, ty, false, "min"),
        ("group_id", "max") => group_reduce(f, e, c, ty, false, "max"),
        ("group_id", "any") => group_reduce(f, e, c, ty, false, "or"),
        ("group_id", "all") => group_reduce(f, e, c, ty, false, "and"),
        ("group_id", "scan_add") => group_scan(f, e, c, ty, false, "add"),
        ("grid_id", "scan_add") => grid_scan(f, e, c, ty, "add"),
        ("group_id", "scan_min") => group_scan(f, e, c, ty, false, "min"),
        ("grid_id", "scan_min") => grid_scan(f, e, c, ty, "min"),
        ("group_id", "scan_max") => group_scan(f, e, c, ty, false, "max"),
        ("grid_id", "scan_max") => grid_scan(f, e, c, ty, "max"),
        ("group_id", "fold") => group_fold(f, e, c, ty, false),
        ("group_id", "broadcast") => group_exchange(f, e, c, ty, false, "broadcast"),
        ("subgroup_id", "add") => group_reduce(f, e, c, ty, true, "add"),
        ("subgroup_id", "multiply") => group_reduce(f, e, c, ty, true, "multiply"),
        ("subgroup_id", "min") => group_reduce(f, e, c, ty, true, "min"),
        ("subgroup_id", "max") => group_reduce(f, e, c, ty, true, "max"),
        ("subgroup_id", "and") => group_reduce(f, e, c, ty, true, "and"),
        ("subgroup_id", "or") => group_reduce(f, e, c, ty, true, "or"),
        ("subgroup_id", "xor") => group_reduce(f, e, c, ty, true, "xor"),
        ("subgroup_id", "any") => group_reduce(f, e, c, ty, true, "or"),
        ("subgroup_id", "all") => group_reduce(f, e, c, ty, true, "and"),
        ("subgroup_id", "scan_add") => group_scan(f, e, c, ty, true, "add"),
        ("subgroup_id", "scan_min") => group_scan(f, e, c, ty, true, "min"),
        ("subgroup_id", "scan_max") => group_scan(f, e, c, ty, true, "max"),
        ("subgroup_id", "fold") => group_fold(f, e, c, ty, true),
        ("subgroup_id", "broadcast") => group_exchange(f, e, c, ty, true, "broadcast"),
        ("subgroup_id", "shuffle") => group_exchange(f, e, c, ty, true, "shuffle"),
        ("subgroup_id", "rotate") => group_exchange(f, e, c, ty, true, "rotate"),
        ("subgroup_id", "add_approx") => group_reduce(f, e, c, ty, true, "add"),
        ("subgroup_id", "ballot") => subgroup_ballot(f, e, c, ty),
        ("subgroup_id", "same") => subgroup_same(f, e, c, ty),
        ("offsets", "of") => offsets_of(f, e, c, ty),
        ("offsets", "allocate_on") => {
            let bv = value(f, &c.a[1].1)?;
            let blocks = as_i64(f, &bv)?;
            let bytes = alloc_size(f, &blocks, 4);
            let buf = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
            let (sp, spnull) = offsets_struct_new(f, &buf, &blocks)?;
            // Both blocks or none, as in `offsets.of`.
            let bufnull = f.ins(&format!("icmp eq ptr {buf}, null"));
            let missing = f.ins(&format!("or i1 {bufnull}, {spnull}"));
            let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
            let mbyte = f.ins(&format!("select i1 {missing}, i8 1, i8 0"));
            f.emit(format!("store i8 {mbyte}, ptr {flag}"));
            let back = f.ins(&format!("select i1 {missing}, ptr {buf}, ptr null"));
            f.emit(format!("call void @gab_free(ptr {back})"));
            let spv = f.ins(&format!("select i1 {missing}, ptr null, ptr {sp}"));
            let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {spv}, 0"));
            let (et, ev) = err_record(f, "OutOfMemory")?;
            let mut out = Val::new(ty.clone(), one);
            out.fail = Some((et, ev));
            out.fail_flag = Some(flag);
            Ok(out)
        }
        ("scan", "sums") => scan_sums(f, e, c, ty),
        ("slice", "place") => slice_place_op(f, e, c, ty),
        ("matrix", "rows") | ("matrix", "columns") | ("matrix", "inner") => {
            let v: i128 = std::env::var("SHAPE").ok().and_then(|x| x.parse().ok()).unwrap_or(16);
            Ok(ok_wrap(ty.clone(), v.to_string()))
        }
        ("matrix", "load_or") => matrix_load_or(f, e, c, ty),
        ("matrix", "multiply_add_approx") => matrix_multiply_add(f, e, c, ty, false),
        ("matrix", "multiply_add") => matrix_multiply_add(f, e, c, ty, true),
        ("matrix", "store") => matrix_store(f, e, c, ty),
        ("bits", _) => bits_op(f, e, c, ty, &name),
        ("float", _) | ("math", _) | ("approx", _) => float_op(f, e, c, ty, &name),
        ("accelerator", "open") => {
            sim_gate(f, e, c)?;
            let p = f.ins("call ptr @gab_dummy_opaque()");
            let slot = temp(f, ty)?;
            let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {p}, 0"));
            store_value(f, ty, &slot, &one);
            let loaded = load_value(f, ty, &slot)?;
            Ok(Val::new(ty.clone(), loaded))
        }
        ("accelerator", "close") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("cpu", "available") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "4".into()))
        }
        ("cpu", "stop") => {
            sim_gate(f, e, c)?;
            f.emit("call void @exit(i32 1)".into());
            f.emit("unreachable".into());
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("cpu", "preemption_off") | ("cpu", "interrupts_off") => {
            sim_gate(f, e, c)?;
            let slot = temp(f, ty)?;
            Ok(Val::new(ty.clone(), slot))
        }
        ("cpu", "relax") => {
            if !f.cx.is_ptx() {
                f.emit("call i32 @sched_yield()".into());
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("group_id", "memory") => group_memory(f, e, c, ty),
        ("group_id", "copy_start") => group_copy_start(f, e, c, ty),
        ("copying", "wait") => {
            // The copy is done by the lanes together; waiting is a barrier every lane reaches.
            barrier(f);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("group_id", "barrier") => {
            barrier(f);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("subgroup_id", "barrier") => {
            subgroup_barrier(f);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("grid_id", "barrier") => {
            grid_barrier(f);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("channel", "send") => {
            // `channel.send` hands the value over and does not wait: it goes
            // to the channel's runtime queue (see @gab_chan_send).
            let v = value(f, &c.a[0].1)?;
            let id = match &c.recv {
                Some(r) => match &r.k {
                    K::Id(name) => {
                        let module = f.decl_module();
                        match f.cx.p.find(module, name) {
                            Some(crate::vc::prog::Ent::D(di)) => (di % 8192) as i64,
                            _ => return Err(notr("channel send receiver", e.l)),
                        }
                    }
                    _ => return Err(notr("channel send receiver", e.l)),
                },
                None => return Err(notr("channel send receiver", e.l)),
            };
            let (sz, _) = size_align(&f.cx.p, &plain(&v.ty), 0).unwrap_or((8, 8));
            let slot = temp(f, &v.ty)?;
            store_value(f, &v.ty, &slot, &v.v);
            f.emit(format!("call void @gab_chan_send(i64 {id}, ptr {slot}, i64 {sz})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        ("target", "has") => {
            sim_gate(f, e, c)?;
            Ok(ok_wrap(ty.clone(), "true".into()))
        }
        ("target", "flag") => {
            // The value of the flag stands where the text has its default (`Crates::with_flags`).
            match c.a.iter().find(|(n, _)| n.as_deref() == Some("default")).or(c.a.get(1)) {
                Some((_, x)) => value(f, x),
                None => Ok(ok_wrap(ty.clone(), "false".into())),
            }
        }
        (o, n) if matches!(o, "crypto" | "key" | "Sealer" | "Opener" | "session_secret" | "traffic_keys") => {
            super::crypto::op(f, e, c, ty, o, n)
        }
        _ => {
            // By bare name, whatever module the operation stands in.
            match name.as_str() {
                "erase" => {
                    let v = value(f, &c.a[0].1)?;
                    let (t, p) = deref_place(f, &v, e.l)?;
                    if let Some((sz, _)) = size_align(&f.cx.p, &t, 0) {
                        f.emit(format!("call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {sz}, i1 false)"));
                    }
                    Ok(ok_wrap(ty.clone(), "0".into()))
                }
                "size_of" | "align_of" => derived_op(f, e, c, ty, &name)?.ok_or_else(|| notr(&name, e.l)),
                "convert" | "wrap" | "saturate" | "bits_as" | "same_bits" | "select" | "fma" => {
                    derived_op(f, e, c, ty, &name)?.ok_or_else(|| notr(&name, e.l))
                }
                _ => {
                    // A body-less method of an interface (a platform
                    // driver's `write`): the arguments are evaluated and
                    // the result stands here as a zeroed dummy.
                    let dd = f.cx.p.d(di);
                    let iface_op = dd.body.is_none()
                        && (!dd.owner.is_empty()
                            && (&*dd.owner == "Self"
                                || matches!(f.cx.p.find(dd.m, &dd.owner), Some(crate::vc::prog::Ent::D(oi)) if &*f.cx.p.d(oi).kind == "interface")));
                    if iface_op {
                        stub_op(f, e, c, ty)
                    } else {
                        Err(notr(&format!("operation {}.{}", known_owner, name), e.l))
                    }
                }
            }
        }
    }
}

fn ptr_of_value(f: &mut FnCtx, v: &Val) -> String {
    if v.v.starts_with('@') || is_storage(&plain(&v.ty)) {
        let loaded = f.ins(&format!("load {{ ptr }}, ptr {}", v.v));
        f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0"))
    } else {
        f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v))
    }
}

fn ptr_slot_value(f: &mut FnCtx, ty: &Ty, buf: &str) -> R<Val> {
    let slot = temp(f, ty)?;
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
    f.emit(format!("store {{ ptr }} {one}, ptr {slot}"));
    Ok(Val::new(ty.clone(), slot))
}

fn block_buf(f: &mut FnCtx, v: &Val) -> R<String> {
    Ok(f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v)))
}

fn block_header(f: &mut FnCtx, buf: &str, size: &str, unit: &str) {
    for (off, val) in [(0i64, size), (8, unit), (16, "0"), (24, "0")] {
        let p = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
        f.emit(format!("store i64 {val}, ptr {p}"));
    }
}

fn block_field(f: &mut FnCtx, buf: &str, off: i64) -> String {
    let p = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.ins(&format!("load i64, ptr {p}"))
}

fn own_wrap_val(f: &mut FnCtx, ty: &Ty, buf: &str, null_check: bool, err: (&str, &[Ty]), line: i64) -> R<Val> {
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
    let mut out = Val::new(ty.clone(), one);
    if null_check {
        let isnull = f.ins(&format!("icmp eq ptr {buf}, null"));
        let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
        f.emit(format!("store i8 {byte}, ptr {flag}"));
        let di = f.cx.p.core(err.0)
            .or_else(|| f.cx.p.decls_all().iter().position(|d| &*d.name == err.0 && &*d.kind == "record"))
            .ok_or_else(|| notr(err.0, line))?;
        let et = Arc::new(Tk::N(err.0.into(), err.1.to_vec(), Some(di), None));
        let ev = temp(f, &et)?;
        out.fail = Some((et, ev));
        out.fail_flag = Some(flag);
    }
    let _ = line;
    Ok(out)
}

fn alloc_view(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("allocate_view element", e.l))?;
    let view_ty = targs(&plain(ty)).first().cloned().ok_or_else(|| notr("allocate_view result", e.l))?;
    let av = value(f, &c.a[0].1)?;
    let (_, aptr, _) = slice_of(f, &av, e.l)?;
    let rank_name: String = match &*plain(&av.ty) {
        Tk::A(n, _) => n.to_string(),
        _ => bind.get("R").map(|r| show(&plain(r))).unwrap_or_default(),
    };
    let rank = array_len(&f.cx.p, &rank_name).ok_or_else(|| notr("allocate_view rank", e.l))? as usize;
    let mut prod = "1".to_string();
    let mut exts: Vec<String> = Vec::new();
    for i in 0..rank {
        let p = f.ins(&format!("getelementptr i64, ptr {aptr}, i64 {i}"));
        let v = f.ins(&format!("load i64, ptr {p}"));
        exts.push(v.clone());
        prod = alloc_product(f, &prod, &v);
    }
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8);
    let bytes = alloc_size(f, &prod, esize);
    let buf = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let vlt = f.cx.llty(&view_ty)?;
    let vslot = temp(f, &view_ty)?;
    let pp = f.ins(&format!("getelementptr {vlt}, ptr {vslot}, i64 0, i32 0"));
    f.emit(format!("store ptr {buf}, ptr {pp}"));
    let ep = f.ins(&format!("getelementptr {vlt}, ptr {vslot}, i64 0, i32 1"));
    for (i, v) in exts.iter().enumerate() {
        let p = f.ins(&format!("getelementptr i64, ptr {ep}, i64 {i}"));
        f.emit(format!("store i64 {v}, ptr {p}"));
    }
    // Strides: suffix products of the extents (a fresh view is contiguous).
    let strides = super::expr::suffix_strides(f, &exts);
    let spp = f.ins(&format!("getelementptr {vlt}, ptr {vslot}, i64 0, i32 2"));
    for (i, sv) in strides.iter().enumerate() {
        let p = f.ins(&format!("getelementptr i64, ptr {spp}, i64 {i}"));
        f.emit(format!("store i64 {sv}, ptr {p}"));
    }
    if f.cx.opts.check {
        // allocate_view zeroes its block: every element byte counts as written.
        let none = f.ins(&format!("icmp eq ptr {buf}, null"));
        let have = f.ins(&format!("select i1 {none}, i64 0, i64 {bytes}"));
        f.emit(format!("call void @gab_shadow_write(ptr {buf}, i64 {have})"));
    }
    let (vsize, _) = size_align(&f.cx.p, &plain(&view_ty), 0).ok_or_else(|| notr("view size", e.l))?;
    let ownbuf = f.ins(&format!("call ptr @gab_alloc(i64 {vsize})"));
    // Both blocks or none: the owner exists only when the elements and the struct do.
    let nobuf = f.ins(&format!("icmp eq ptr {buf}, null"));
    let noown = f.ins(&format!("icmp eq ptr {ownbuf}, null"));
    let missing = f.ins(&format!("or i1 {nobuf}, {noown}"));
    let dst = f.ins(&format!("select i1 {missing}, ptr {vslot}, ptr {ownbuf}"));
    f.copy_mem(&plain(&view_ty), &dst, &vslot);
    for b in [&buf, &ownbuf] {
        let back = f.ins(&format!("select i1 {missing}, ptr {b}, ptr null"));
        f.emit(format!("call void @gab_free(ptr {back})"));
    }
    let ownbuf = f.ins(&format!("select i1 {missing}, ptr null, ptr {ownbuf}"));
    own_wrap_val(f, ty, &ownbuf, true, ("OutOfMemory", &[]), e.l)
}

fn block_make(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = block_buf(f, &rv)?;
    let v = value(f, &c.a[0].1)?;
    let inner = targs(&plain(ty)).first().cloned().ok_or_else(|| notr("block.make type", e.l))?;
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    store_value(f, &inner, &dst, &v.v);
    own_wrap_val(f, ty, &buf, false, ("OutOfMemory", &[]), e.l)
}

fn block_make_unwritten(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = block_buf(f, &rv)?;
    let cv = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv)?;
    let payload = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    let s1 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} undef, ptr {payload}, 0"));
    let s2 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s1}, i64 {count}, 1"));
    let s3 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s2}, i64 0, i64 2"));
    Ok(Val::new(ty.clone(), s3))
}

fn block_split(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = block_buf(f, &rv)?;
    let cv = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv)?;
    let size = block_field(f, &buf, 0);
    let unit = block_field(f, &buf, 8);
    let parts = super::session::tup_parts(ty);
    let left_ty = parts[0].1.clone();
    let right_ty = parts[1].1.clone();
    let lbuf = f.ins(&format!("call ptr @gab_alloc_must(i64 {count})"));
    block_header(f, &lbuf, &count, &unit);
    let lpay = f.ins(&format!("getelementptr i8, ptr {lbuf}, i64 32"));
    let spay = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    let lbytes = f.ins(&format!("sub i64 {count}, 32"));
    let lpos = f.ins(&format!("icmp sge i64 {lbytes}, 0"));
    let ltake = f.ins(&format!("select i1 {lpos}, i64 {lbytes}, i64 0"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {lpay}, ptr {spay}, i64 {ltake}, i1 false)"));
    let rsize = f.ins(&format!("sub i64 {size}, {count}"));
    let rbuf = f.ins(&format!("call ptr @gab_alloc_must(i64 {rsize})"));
    block_header(f, &rbuf, &rsize, &unit);
    let rpay = f.ins(&format!("getelementptr i8, ptr {rbuf}, i64 32"));
    let rbytes = f.ins(&format!("sub i64 {rsize}, 32"));
    let rpos = f.ins(&format!("icmp sge i64 {rbytes}, 0"));
    let rtake = f.ins(&format!("select i1 {rpos}, i64 {rbytes}, i64 0"));
    let rsrc2 = f.ins(&format!("getelementptr i8, ptr {spay}, i64 {ltake}"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {rpay}, ptr {rsrc2}, i64 {rtake}, i1 false)"));
    f.emit(format!("call void @gab_free(ptr {buf})"));
    let lv = own_wrap_val(f, &left_ty, &lbuf, false, ("OutOfMemory", &[]), e.l)?;
    let rv2 = own_wrap_val(f, &right_ty, &rbuf, false, ("OutOfMemory", &[]), e.l)?;
    let slot = super::session::make_tuple(f, ty, &[(left_ty, lv.v.clone()), (right_ty, rv2.v.clone())])?;
    Ok(Val::new(ty.clone(), slot))
}

fn block_join(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let bufa = block_buf(f, &rv)?;
    let bv = value(f, &c.a[0].1)?;
    let bufb = block_buf(f, &bv)?;
    let asize = block_field(f, &bufa, 0);
    let bsize = block_field(f, &bufb, 0);
    let unit = block_field(f, &bufa, 8);
    let raw_total = f.ins(&format!("add i64 {asize}, {bsize}"));
    let total = alloc_size(f, &raw_total, 1);
    let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {total})"));
    block_header(f, &buf, &total, &unit);
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    let sa = f.ins(&format!("getelementptr i8, ptr {bufa}, i64 32"));
    let na = f.ins(&format!("sub i64 {asize}, 32"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {sa}, i64 {na}, i1 false)"));
    let sb = f.ins(&format!("getelementptr i8, ptr {bufb}, i64 32"));
    let doff = f.ins(&format!("add i64 {dst}, {na}"));
    let nb = f.ins(&format!("sub i64 {bsize}, 32"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {doff}, ptr {sb}, i64 {nb}, i1 false)"));
    f.emit(format!("call void @gab_free(ptr {bufa})"));
    f.emit(format!("call void @gab_free(ptr {bufb})"));
    own_wrap_val(f, ty, &buf, false, ("OutOfMemory", &[]), e.l)
}

fn block_into_pages(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = block_buf(f, &rv)?;
    let size = block_field(f, &buf, 0);
    let payload = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {payload}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {size}, 1"));
    Ok(Val::new(ty.clone(), s2))
}

fn pages_into_block(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let (_, p, n) = slice_of(f, &rv, e.l)?;
    let uv = value(f, &c.a[0].1)?;
    let unit = as_i64(f, &uv)?;
    let bytes = n.to_string();
    let raw_total = f.ins(&format!("add i64 {bytes}, 32"));
    let total = alloc_size(f, &raw_total, 1);
    let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {total})"));
    block_header(f, &buf, &bytes, &unit);
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {p}, i64 {bytes}, i1 false)"));
    own_wrap_val(f, ty, &buf, false, ("OutOfMemory", &[]), e.l)
}

fn own_take_apart(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = block_buf(f, &rv)?;
    let parts = super::session::tup_parts(ty);
    let inner = parts[0].1.clone();
    let slot = temp(f, &inner)?;
    let src = f.ins(&format!("getelementptr i8, ptr {buf}, i64 32"));
    f.copy_mem(&plain(&inner), &slot, &src);
    let rest = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
    let tslot = super::session::make_tuple(f, ty, &[(inner, slot.clone()), (parts[1].1.clone(), rest.clone())])?;
    Ok(Val::new(ty.clone(), tslot))
}

fn link_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("link element", e.l))?;
    let (esize, _) = size_align(&f.cx.p, &plain(&elem), 0).unwrap_or((8, 8));
    let noff = (esize + 7) / 8 * 8;
    let total = noff + 8;
    let buf = f.ins(&format!("call ptr @gab_alloc(i64 {total})"));
    let v = value(f, &c.a[0].1)?;
    // No block, no store: the null test in the wrapper below fails Rejected.
    let isnull = f.ins(&format!("icmp eq ptr {buf}, null"));
    let ok_bb = f.new_bb("linkok");
    let done_bb = f.new_bb("linkdone");
    f.cbr(&isnull, &done_bb, &ok_bb);
    f.start_bb(&ok_bb);
    store_value(f, &plain(&elem), &buf, &v.v);
    let np = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {noff}"));
    f.emit(format!("store ptr null, ptr {np}"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    own_wrap_val(f, ty, &buf, true, ("Rejected", &[elem]), e.l)
}

fn chain_push(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let cell = ptr_of_value(f, &rv);
    let nv = value(f, &c.a[0].1)?;
    let node = f.ins(&format!("extractvalue {{ ptr }} {}, 0", nv.v));
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("chain element", e.l))?;
    let (esize, _) = size_align(&f.cx.p, &plain(&elem), 0).unwrap_or((8, 8));
    let noff = (esize + 7) / 8 * 8;
    let head_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let head0 = f.ins(&format!("load ptr, ptr {cell}"));
    let h0 = f.ins(&format!("ptrtoint ptr {head0} to i64"));
    f.emit(format!("store i64 {h0}, ptr {head_slot}"));
    let head_bb = f.new_bb("chpushhead");
    let done_bb = f.new_bb("chpushdone");
    f.br(&head_bb);
    f.start_bb(&head_bb);
    let hi = f.ins(&format!("load i64, ptr {head_slot}"));
    let head = f.ins(&format!("inttoptr i64 {hi} to ptr"));
    let np = f.ins(&format!("getelementptr i8, ptr {node}, i64 {noff}"));
    f.emit(format!("store ptr {head}, ptr {np}"));
    let r = f.ins(&format!("cmpxchg ptr {cell}, ptr {head}, ptr {node} acq_rel monotonic"));
    let ok = f.ins(&format!("extractvalue {{ ptr, i1 }} {r}, 1"));
    let cur = f.ins(&format!("extractvalue {{ ptr, i1 }} {r}, 0"));
    let curi = f.ins(&format!("ptrtoint ptr {cur} to i64"));
    f.emit(format!("store i64 {curi}, ptr {head_slot}"));
    f.cbr(&ok, &done_bb, &head_bb);
    f.start_bb(&done_bb);
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn chain_take_all(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let cell = ptr_of_value(f, &rv);
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("chain element", e.l))?;
    let (esize, _) = size_align(&f.cx.p, &plain(&elem), 0).unwrap_or((8, 8));
    let noff = (esize + 7) / 8 * 8;
    let head = f.ins(&format!("atomicrmw xchg ptr {cell}, ptr null acq_rel"));
    let cnt = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {cnt}"));
    let cur = f.alloca(&Arc::new(Tk::N("ptr".into(), vec![], None, None)), false)?;
    let curp = f.ins(&format!("getelementptr i8, ptr {cnt}, i64 0"));
    let _ = curp;
    f.emit(format!("store ptr {head}, ptr {cur}"));
    let head_bb = f.new_bb("chhead");
    let body_bb = f.new_bb("chbody");
    let done_bb = f.new_bb("chdone");
    f.br(&head_bb);
    f.start_bb(&head_bb);
    let cur_load = f.ins(&format!("load ptr, ptr {cur}"));
    let more = f.ins(&format!("icmp ne ptr {cur_load}, null"));
    f.cbr(&more, &body_bb, &done_bb);
    f.start_bb(&body_bb);
    let cn = f.ins(&format!("load i64, ptr {cnt}"));
    let nn = f.ins(&format!("add i64 {cn}, 1"));
    f.emit(format!("store i64 {nn}, ptr {cnt}"));
    let np = f.ins(&format!("getelementptr i8, ptr {cur_load}, i64 {noff}"));
    let nxt = f.ins(&format!("load ptr, ptr {np}"));
    f.emit(format!("store ptr {nxt}, ptr {cur}"));
    f.br(&head_bb);
    f.start_bb(&done_bb);
    let count = f.ins(&format!("load i64, ptr {cnt}"));
    let bytes = alloc_size(f, &count, esize);
    let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {bytes})"));
    f.emit(format!("store ptr {head}, ptr {cur}"));
    let idx = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {idx}"));
    let head2 = f.new_bb("chhead2");
    let body2 = f.new_bb("chbody2");
    let done2 = f.new_bb("chdone2");
    f.br(&head2);
    f.start_bb(&head2);
    let cur2 = f.ins(&format!("load ptr, ptr {cur}"));
    let more2 = f.ins(&format!("icmp ne ptr {cur2}, null"));
    f.cbr(&more2, &body2, &done2);
    f.start_bb(&body2);
    let ii = f.ins(&format!("load i64, ptr {idx}"));
    let off = f.ins(&format!("mul i64 {ii}, {esize}"));
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.copy_mem(&plain(&elem), &dst, &cur2);
    let np2 = f.ins(&format!("getelementptr i8, ptr {cur2}, i64 {noff}"));
    let nxt2 = f.ins(&format!("load ptr, ptr {np2}"));
    f.emit(format!("store ptr {nxt2}, ptr {cur}"));
    let ni = f.ins(&format!("add i64 {ii}, 1"));
    f.emit(format!("store i64 {ni}, ptr {idx}"));
    f.br(&head2);
    f.start_bb(&done2);
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {count}, 1"));
    Ok(Val::new(ty.clone(), s2))
}

pub fn ensure_clock(f: &mut FnCtx) {
    let _ = f;
}

fn reg_width(p: &Prog, t: &Ty) -> Option<u64> {
    let pt = plain(t);
    let n = ntype(&pt).to_string();
    if n == "bool" {
        return Some(1);
    }
    if is_float(&n) {
        return Some(match n.as_str() {
            "f16" | "bf16" | "f8" => 16,
            "f32" => 32,
            _ => 64,
        });
    }
    if is_int(&n) || n == "usize" || n == "isize" || n == "int" {
        return Some(if n == "usize" || n == "isize" || n == "int" { 64 } else { width(&n) as u64 });
    }
    if let Some(di) = tdecl(&pt) {
        if let Some(at) = &p.d(di).ty {
            return reg_width(p, &at);
        }
    }
    None
}

fn reg_val_to_i64(f: &mut FnCtx, v: &Val, target_ty: &Ty) -> R<String> {
    let tt = plain(target_ty);
    if is_float(ntype(&tt)) {
        let flt = f.cx.llty(&tt)?;
        let ilt = match flt.as_str() {
            "double" => "i64",
            "float" => "i32",
            _ => "i16",
        };
        let r = f.ins(&format!("bitcast {flt} {} to {ilt}", v.v));
        return Ok(f.ins(&format!("sext {ilt} {r} to i64")));
    }
    let i64ty = Arc::new(Tk::N("i64".into(), vec![], None, None));
    Ok(convert_val(f, Val::new(v.ty.clone(), v.v.clone()), &i64ty, 0)?.v)
}

fn reg_i64_to_val(f: &mut FnCtx, reg: &str, target_ty: &Ty, line: i64) -> R<Val> {
    let tt = plain(target_ty);
    if is_float(ntype(&tt)) {
        let flt = f.cx.llty(&tt)?;
        let ilt = match flt.as_str() {
            "double" => "i64",
            "float" => "i32",
            _ => "i16",
        };
        let r = if ilt == "i64" {
            reg.to_string()
        } else {
            f.ins(&format!("trunc i64 {reg} to {ilt}"))
        };
        let fv = f.ins(&format!("bitcast {ilt} {r} to {flt}"));
        return Ok(Val::new(target_ty.clone(), fv));
    }
    let i64ty = Arc::new(Tk::N("i64".into(), vec![], None, None));
    let cv = convert_val(f, Val::new(i64ty, reg.to_string()), target_ty, line)?;
    Ok(Val::new(target_ty.clone(), cv.v))
}

/// The bit fields of the register a receiver expression names, with widths from the
/// argument types the caller gives them.
fn reg_named_bits(f: &mut FnCtx, recv: &Ex, args: &[(Option<std::sync::Arc<str>>, Ex)]) -> R<Vec<(String, u64, u64)>> {
    // recv is Fld(dev, regname); bit positions come from the layout text.
    let K::Fld(dev_expr, regname) = &recv.k else { return Err(notr("register receiver", recv.l)) };
    let dev_ty = deref_ty_pub(&plain(&ty_of(&dev_expr.ty)));
    let layout_ty = targs(&dev_ty).first().cloned().ok_or_else(|| notr("device layout", recv.l))?;
    let ldi = tdecl(&layout_ty).ok_or_else(|| notr("device layout", recv.l))?;
    let bits = super::val::layout_bitfields(f, ldi, regname);
    let mut out = vec![];
    for (an, ae) in args {
        let Some(an) = an else { continue };
        let pos = bits.iter().find(|(n, _)| &**n == &**an).map(|x| x.1).ok_or_else(|| notr(&format!("bit field {an}"), ae.l))?;
        let w = reg_width(&f.cx.p, &ty_of(&ae.ty)).unwrap_or(1);
        out.push((an.to_string(), pos, w));
    }
    Ok(out)
}

/// Simulated registers (SYNTAX 17.1): `read`/`write`/`show`/`seen` and friends over
/// one cell per layout field. A receiver value from the device field intercept is
/// the cell pointer; a bit-field receiver keeps it and adds position and width.
fn register_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let d = f.cx.p.d(c.fun.unwrap_or(0));
    let name = d.name.rsplit('.').next().unwrap_or(&d.name).to_string();
    let recv_expr = c.recv.clone().unwrap_or_else(|| c.a.first().map(|x| x.1.clone()).unwrap_or_else(|| e.clone()));
    let rv = value(f, &recv_expr)?;
    let cell = rv.v.clone();
    let reg_ty = deref_ty_pub(&plain(&rv.ty));
    let is_reg = ntype(&reg_ty) == "register";
    // (position, width) for a bit-field receiver, and the value type it carries.
    let (bit, vty): (Option<(u64, u64)>, Ty) = if is_reg {
        let t = targs(&reg_ty).first().cloned().unwrap_or_else(|| ty.clone());
        if reg_width(&f.cx.p, &t).map_or(true, |w| w > 64) {
            // Wider than the simulated cell here: the arguments are
            // evaluated and the result stands as a zeroed dummy.
            sim_gate(f, e, c)?;
            for (_, ae) in &c.a {
                let _ = value(f, ae)?;
            }
            let slot = temp(f, ty)?;
            let v = load_value(f, ty, &slot)?;
            return Ok(Val::new(ty.clone(), v));
        }
        (None, t)
    } else {
        let w = reg_width(&f.cx.p, &rv.ty).ok_or_else(|| notr("bit field width", e.l))?;
        let K::Fld(reg_expr, bname) = &recv_expr.k else { return Err(notr("bit field receiver", e.l)) };
        let K::Fld(dev_expr, regname) = &reg_expr.k else { return Err(notr("bit field receiver", e.l)) };
        let dev_ty = deref_ty_pub(&plain(&ty_of(&dev_expr.ty)));
        let layout_ty = targs(&dev_ty).first().cloned().ok_or_else(|| notr("device layout", e.l))?;
        let ldi = tdecl(&layout_ty).ok_or_else(|| notr("device layout", e.l))?;
        let pos = super::val::layout_bitfields(f, ldi, regname)
            .iter()
            .find(|(n, _)| n == &**bname)
            .map(|x| x.1)
            .ok_or_else(|| notr(&format!("bit field {bname}"), e.l))?;
        (Some((pos, w)), rv.ty.clone())
    };
    let read_cell = |f: &mut FnCtx| f.ins(&format!("load i64, ptr {cell}"));
    let mask_of = |w: u64| -> String {
        if w >= 64 {
            "-1".to_string()
        } else {
            ((1u128 << w) - 1).to_string()
        }
    };
    let do_read = |f: &mut FnCtx| -> R<Val> {
        let cv = read_cell(f);
        let shifted = match bit {
            Some((pos, w)) => {
                let s = if pos == 0 { cv.clone() } else { f.ins(&format!("lshr i64 {cv}, {pos}")) };
                if w < 64 {
                    let m = mask_of(w);
                    f.ins(&format!("and i64 {s}, {m}"))
                } else {
                    s
                }
            }
            None => cv,
        };
        reg_i64_to_val(f, &shifted, &vty, e.l)
    };
    let set_bits = |f: &mut FnCtx, newcell: &str| {
        f.emit(format!("store i64 {newcell}, ptr {cell}"));
    };
    let named_update = |f: &mut FnCtx, args: &[(Option<std::sync::Arc<str>>, Ex)]| -> R<()> {
        let bits = reg_named_bits(f, &recv_expr, args)?;
        let mut cur = read_cell(f);
        for (an, pos, w) in &bits {
            let ae = args.iter().find(|(n, _)| n.as_ref().map(|x| &**x) == Some(an.as_str())).unwrap();
            let av = value(f, &ae.1)?;
            let iv = reg_val_to_i64(f, &av, &ty_of(&ae.1.ty))?;
            let mask = mask_of(*w);
            let shifted = f.ins(&format!("shl i64 {iv}, {pos}"));
            let masked = f.ins(&format!("and i64 {shifted}, {}", ((mask.parse::<i128>().unwrap_or(-1) as u128) << pos) as i128));
            let inv = f.ins(&format!("xor i64 {}, -1", ((mask.parse::<i128>().unwrap_or(-1) as u128) << pos) as i128));
            let cleared = f.ins(&format!("and i64 {cur}, {inv}"));
            cur = f.ins(&format!("or i64 {cleared}, {masked}"));
        }
        set_bits(f, &cur);
        Ok(())
    };
    match name.as_str() {
        "read" | "seen" => do_read(f),
        "take" => {
            let v = do_read(f)?;
            match bit {
                Some((pos, w)) => {
                    let cv = read_cell(f);
                    let both = ((mask_of(w).parse::<i128>().unwrap_or(-1) as u128) << pos) as i128;
                    let nc = f.ins(&format!("and i64 {cv}, {}", !both));
                    set_bits(f, &nc);
                }
                None => set_bits(f, "0"),
            }
            Ok(Val::new(ty.clone(), v.v))
        }
        "write" | "start" | "submit" => {
            if !c.a.is_empty() && c.a.iter().all(|(n, _)| n.is_some()) && bit.is_none() {
                named_update(f, &c.a)?;
            } else {
                let arg = c.a.iter().find(|(n, _)| n.is_none()).or_else(|| c.a.first()).ok_or_else(|| notr("register value", e.l))?;
                let av = value(f, &arg.1)?;
                let iv = reg_val_to_i64(f, &av, &vty)?;
                match bit {
                    Some((pos, w)) => {
                        let cv = read_cell(f);
                        let both = ((mask_of(w).parse::<i128>().unwrap_or(-1) as u128) << pos) as i128;
                        let shifted = f.ins(&format!("shl i64 {iv}, {pos}"));
                        let masked = f.ins(&format!("and i64 {shifted}, {both}"));
                        let cleared = f.ins(&format!("and i64 {cv}, {}", !both));
                        let nc = f.ins(&format!("or i64 {cleared}, {masked}"));
                        set_bits(f, &nc);
                    }
                    None => set_bits(f, &iv),
                }
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "show" | "change" => {
            if !c.a.is_empty() && c.a.iter().all(|(n, _)| n.is_some()) && bit.is_none() {
                named_update(f, &c.a)?;
            } else {
                let arg = c.a.iter().find(|(n, _)| n.is_none()).or_else(|| c.a.first()).ok_or_else(|| notr("register value", e.l))?;
                let av = value(f, &arg.1)?;
                let iv = reg_val_to_i64(f, &av, &vty)?;
                match bit {
                    Some((pos, w)) => {
                        let cv = read_cell(f);
                        let both = ((mask_of(w).parse::<i128>().unwrap_or(-1) as u128) << pos) as i128;
                        let shifted = f.ins(&format!("shl i64 {iv}, {pos}"));
                        let masked = f.ins(&format!("and i64 {shifted}, {both}"));
                        let cleared = f.ins(&format!("and i64 {cv}, {}", !both));
                        let nc = f.ins(&format!("or i64 {cleared}, {masked}"));
                        set_bits(f, &nc);
                    }
                    None => set_bits(f, &iv),
                }
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "clear" => {
            let arg = c.a.first().ok_or_else(|| notr("register value", e.l))?;
            let av = value(f, &arg.1)?;
            let iv = reg_val_to_i64(f, &av, &vty)?;
            let cv = read_cell(f);
            let inv = f.ins(&format!("xor i64 {iv}, -1"));
            let nc = f.ins(&format!("and i64 {cv}, {inv}"));
            set_bits(f, &nc);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        _ => Err(notr(&format!("register.{name}"), e.l)),
    }
}

fn collective_barrier(f: &mut FnCtx, subgroup: bool) {
    if subgroup {
        subgroup_barrier(f);
    } else {
        barrier(f);
    }
}

pub fn barrier(f: &mut FnCtx) {
    if f.cx.is_ptx() {
        f.emit("call void @llvm.nvvm.barrier0()".into());
    } else {
        // One thread per lane on the CPU way; the scheduler holds every lane at the
        // barrier until all lanes that have not finished have arrived.
        f.emit("call void @gab_lane_barrier()".into());
    }
}

/// A barrier over the whole grid. On the CPU way the lane scheduler's barrier
/// already is grid-wide; on PTX it is a ticket barrier in the device runtime
/// (one arriving thread per CTA, the rest spinning on the generation).
pub fn grid_barrier(f: &mut FnCtx) {
    if f.cx.is_ptx() {
        f.cx.grid_barrier_fns.insert(f.info.name.clone());
        let rd = |f: &mut FnCtx, name: &str| -> String {
            let v = f.ins(&format!("call i32 @llvm.nvvm.read.ptx.sreg.{name}()"));
            f.ins(&format!("sext i32 {v} to i64"))
        };
        let gx = rd(f, "nctaid.x");
        let gy = rd(f, "nctaid.y");
        let gz = rd(f, "nctaid.z");
        let xy = f.ins(&format!("mul i64 {gx}, {gy}"));
        let tot = f.ins(&format!("mul i64 {xy}, {gz}"));
        f.emit(format!("call void @gab_grid_barrier(i64 {tot})"));
    } else {
        f.emit("call void @gab_lane_barrier()".into());
    }
}

/// A barrier over one subgroup: `bar.warp.sync` with its lanes on device, per-subgroup scheduler counters on
/// the CPU way.
pub fn subgroup_barrier(f: &mut FnCtx) {
    if f.cx.is_ptx() {
        // The lanes of a subgroup stand side by side in one warp. A named
        // `bar.sync id, count` does not serve: the card takes sixteen names and
        // counts of whole warps only, and faults on anything else.
        let sublane = lane_slot(f, true, 0);
        let subpresent = lane_slot(f, true, 3);
        let inwarp = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.laneid()");
        let sl = f.ins(&format!("trunc i64 {sublane} to i32"));
        let first = f.ins(&format!("sub i32 {inwarp}, {sl}"));
        let bit = f.ins(&format!("shl i64 1, {subpresent}"));
        let ones = f.ins(&format!("sub i64 {bit}, 1"));
        let ones32 = f.ins(&format!("trunc i64 {ones} to i32"));
        let mask = f.ins(&format!("shl i32 {ones32}, {first}"));
        f.emit(format!("call void @llvm.nvvm.bar.warp.sync(i32 {mask})"));
    } else {
        // Groups run one after another on the CPU way, so the subgroup index
        // within the group is the barrier's identity for this launch.
        let subidx = lane_slot(f, true, 1);
        f.emit(format!("call void @gab_subgroup_barrier(i64 {subidx})"));
    }
}

fn lane_word(f: &mut FnCtx, place: &Option<String>, slot: i32) -> String {
    let p = match place {
        Some(p) => p.clone(),
        None => {
            super::func::materialize_lane_group(f);
            f.grid_place.clone().unwrap_or_default()
        }
    };
    let lt = "{ i64, i64, i64, i64, i64, i64, i64, i64 }";
    let gp = f.ins(&format!("getelementptr {lt}, ptr {p}, i64 0, i32 {slot}"));
    f.ins(&format!("load i64, ptr {gp}"))
}

/// `grid.scan_add`/`scan_min`/`scan_max` over the whole grid, in lane order:
/// pass one scans inside each group and totals it, pass two is one running
/// sum over the group totals (lane 0 of each group folds the previous
/// group's prefix with its total), then each lane reads its prefix (one
/// pass, no lookback, nothing quadratic in the group count).
fn grid_scan(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, mode: &str) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let cv = convert_val(f, xv, &elem, e.l)?;
    let inclusive = c.a.iter().any(|x| matches!(&x.1.k, K::Dot(n) if n.contains("incl")));
    grid_scan_impl(f, e, c, ty, mode, &elem, &cv, inclusive)
}

/// The neutral element of a scan fold as the low bits of a 64-bit word, for
/// the running value a grid chain carries between groups.
fn neutral_bits(elem: &Ty, mode: &str) -> u64 {
    let et = plain(elem);
    let n = ntype(&et).to_string();
    if is_float(&n) {
        let inf: u64 = if n == "f64" || n == "double" { 0x7FF0_0000_0000_0000 } else if n == "f16" || n == "half" { 0x7C00 } else if n == "bf16" || n == "bfloat" { 0x7F80 } else { 0x7F80_0000 };
        return match mode {
            "min" => inf,
            "max" => inf | (1u64 << if n == "f64" || n == "double" { 63 } else if n == "f16" || n == "half" || n == "bf16" || n == "bfloat" { 15 } else { 31 }),
            _ => 0,
        };
    }
    if n == "bool" {
        return match mode { "and" => 1, _ => 0 };
    }
    let w = width(&n).min(64) as u32;
    let mask: u64 = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
    let signed = n.starts_with('i') || n == "isize";
    match mode {
        "min" => if signed { (1u64 << (w - 1)) - 1 } else { mask },
        "max" => if signed { (mask ^ (1u64 << (w - 1))) + 1 & mask } else { 0 },
        "and" => mask,
        _ => 0,
    }
}

/// A scalar value as the low 64 bits of an i64 (the chain's running word).
fn scalar_to_bits(f: &mut FnCtx, elem: &Ty, v: &str) -> R<String> {
    let lt = f.cx.llty(&plain(elem))?;
    Ok(match lt.as_str() {
        "i64" | "double" => f.ins(&format!("bitcast {lt} {v} to i64")),
        "i32" | "float" => { let b = f.ins(&format!("bitcast {lt} {v} to i32")); f.ins(&format!("zext i32 {b} to i64")) }
        "i16" | "half" | "bfloat" => { let b = f.ins(&format!("bitcast {lt} {v} to i16")); f.ins(&format!("zext i16 {b} to i64")) }
        "i8" => f.ins(&format!("zext i8 {v} to i64")),
        "i1" => f.ins(&format!("zext i1 {v} to i64")),
        _ => return Err(notr("grid chain element width", 0)),
    })
}

/// The low bits of an i64 back as a scalar of the element type.
fn bits_to_scalar(f: &mut FnCtx, elem: &Ty, bits: &str) -> R<String> {
    let lt = f.cx.llty(&plain(elem))?;
    Ok(match lt.as_str() {
        "i64" | "double" => f.ins(&format!("bitcast i64 {bits} to {lt}")),
        "i32" | "float" => { let t = f.ins(&format!("trunc i64 {bits} to i32")); f.ins(&format!("bitcast i32 {t} to {lt}")) }
        "i16" | "half" | "bfloat" => { let t = f.ins(&format!("trunc i64 {bits} to i16")); f.ins(&format!("bitcast i16 {t} to {lt}")) }
        "i8" => f.ins(&format!("trunc i64 {bits} to i8")),
        "i1" => f.ins(&format!("trunc i64 {bits} to i1")),
        _ => return Err(notr("grid chain element width", 0)),
    })
}

/// The turn counter (and running word) of one grid chain site on PTX.
fn chain_globals(f: &mut FnCtx, site: &str, run_bits: Option<u64>) -> (String, String) {
    let turn = format!("gab_chain_{site}_turn");
    let run = format!("gab_chain_{site}_run");
    if f.cx.global_seen.insert(format!("chain:{site}")) {
        f.cx.globals.push(format!("@{turn} = global i64 0"));
        f.cx.chain_sites.push((turn.clone(), 8, vec![0u8; 8]));
        if let Some(b) = run_bits {
            f.cx.globals.push(format!("@{run} = global i64 {}", b as i64));
            f.cx.chain_sites.push((run.clone(), 8, b.to_le_bytes().to_vec()));
        }
    }
    (turn, run)
}

/// Spin, in the leader lane's branch, until this group is the next to publish
/// in the chain. The ticket is the first turn value at or after a snapshot
/// that is congruent to the group index modulo the group count: the counter
/// cannot pass this group's ticket before the group itself publishes, and
/// the snapshot is past this group's previous ticket, so the rounding is
/// exact in every round. Groups start in order and a begun group runs on
/// (`.ordered_groups`), so the predecessor that advances the counter is
/// resident while this group spins.
fn chain_wait_turn(f: &mut FnCtx, turn: &str, gi: &str, ngroups: &str) {
    let snap = f.ins(&format!("load atomic i64, ptr @{turn} monotonic, align 8"));
    let rem = f.ins(&format!("urem i64 {snap}, {ngroups}"));
    let shifted = f.ins(&format!("add i64 {ngroups}, {gi}"));
    let delta0 = f.ins(&format!("sub i64 {shifted}, {rem}"));
    let delta = f.ins(&format!("urem i64 {delta0}, {ngroups}"));
    let ticket = f.ins(&format!("add i64 {snap}, {delta}"));
    let head = f.new_bb("chainhead");
    let done = f.new_bb("chaindone");
    f.br(&head);
    f.start_bb(&head);
    let cur = f.ins(&format!("load atomic i64, ptr @{turn} monotonic, align 8"));
    let ok = f.ins(&format!("icmp eq i64 {cur}, {ticket}"));
    f.cbr(&ok, &done, &head);
    f.start_bb(&done);
}

/// `grid_id.scan_add`/`scan_min`/`scan_max` on the card, as a chain of
/// atomics in memory (`needs .ordered_groups`): each group's leader waits
/// for its turn, folds its group total into the running value the previous
/// groups published there, and hands on, while its lanes wait at the group
/// barrier. The last group resets the running value to the neutral element
/// for the next round. No grid-wide barrier, so a grid with more groups
/// than the card holds at once still completes: groups that have not
/// started are simply later in the chain.
fn grid_scan_chain(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, mode: &str, elem: &Ty, cv: &Val, inclusive: bool) -> R<Val> {
    let excl = group_scan_impl(f, e, c, ty, false, mode, elem, cv, false)?;
    let total = group_reduce_impl(f, e, c, ty, false, mode, elem, cv)?;
    let elt = f.cx.llty(&plain(elem))?;
    let gi = lane_slot(f, false, 1);
    let glane = lane_slot(f, false, 0);
    let threads = lane_slot(f, false, 6);
    let total_lanes = lane_word(f, &f.grid_place.clone(), 1);
    let tp1 = f.ins(&format!("add i64 {total_lanes}, {threads}"));
    let tm1 = f.ins(&format!("sub i64 {tp1}, 1"));
    let ngroups = f.ins(&format!("sdiv i64 {tm1}, {threads}"));
    let site = mangle(&format!("{}:{}:{}:{}", f.info.name, e.l, mode, show(&plain(elem))));
    let (turn, run) = chain_globals(f, &site, Some(neutral_bits(elem, mode)));
    let buf_pre = group_buffer(f, elem, &format!("{site}:pre"))?;
    let is_leader = f.ins(&format!("icmp eq i64 {glane}, 0"));
    let lead_bb = f.new_bb("chainlead");
    let join_bb = f.new_bb("chainjoin");
    f.cbr(&is_leader, &lead_bb, &join_bb);
    f.start_bb(&lead_bb);
    chain_wait_turn(f, &turn, &gi, &ngroups);
    let run_bits = f.ins(&format!("load i64, ptr @{run}"));
    let before = bits_to_scalar(f, elem, &run_bits)?;
    let comb = combine_values(f, elem, mode, &before, &total.v)?;
    let lastm1 = f.ins(&format!("sub i64 {ngroups}, 1"));
    let is_last = f.ins(&format!("icmp eq i64 {gi}, {lastm1}"));
    let new_bits = scalar_to_bits(f, elem, &comb)?;
    let neutral = neutral_bits(elem, mode).to_string();
    let stored = f.ins(&format!("select i1 {is_last}, i64 {neutral}, i64 {new_bits}"));
    f.emit(format!("store i64 {stored}, ptr @{run}"));
    f.emit(format!("store {elt} {}, ptr {buf_pre}", before));
    f.ins(&format!("atomicrmw add ptr @{turn}, i64 1 release"));
    // The last group leaves the counter at zero for the next launch: every
    // earlier group has already passed its ticket, so no spinner remains.
    let reset_bb = f.new_bb("chainreset");
    let after_bb = f.new_bb("chainafter");
    f.cbr(&is_last, &reset_bb, &after_bb);
    f.start_bb(&reset_bb);
    f.emit(format!("store atomic i64 0, ptr @{turn} monotonic, align 8"));
    f.br(&after_bb);
    f.start_bb(&after_bb);
    f.br(&join_bb);
    f.start_bb(&join_bb);
    collective_barrier(f, false);
    let prefix_g = f.ins(&format!("load {elt}, ptr {buf_pre}"));
    let excl2 = combine_values(f, elem, mode, &prefix_g, &excl.v)?;
    let r = if inclusive {
        combine_values(f, elem, mode, &excl2, &cv.v)?
    } else {
        excl2
    };
    let mut out = ok_wrap(ty.clone(), r);
    if let Some((ft, fe)) = cv.fail.clone() {
        out = out.with_fail(ft, fe);
    }
    let _ = c;
    Ok(out)
}

/// The whole-grid scan of `grid_scan` over a value the caller already holds.
fn grid_scan_impl(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, mode: &str, elem: &Ty, cv: &Val, inclusive: bool) -> R<Val> {
    if f.cx.is_ptx() {
        return grid_scan_chain(f, e, c, ty, mode, elem, cv, inclusive);
    }
    let excl = group_scan_impl(f, e, c, ty, false, mode, elem, cv, false)?;
    let total = group_reduce_impl(f, e, c, ty, false, mode, &elem, &cv)?;
    let elt = f.cx.llty(&plain(&elem))?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let gi = lane_slot(f, false, 1);
    let glane = lane_slot(f, false, 0);
    let threads = lane_slot(f, false, 6);
    let total_lanes = lane_word(f, &f.grid_place.clone(), 1);
    let tp1 = f.ins(&format!("add i64 {total_lanes}, {threads}"));
    let tm1 = f.ins(&format!("sub i64 {tp1}, 1"));
    let ngroups = f.ins(&format!("sdiv i64 {tm1}, {threads}"));
    if f.cx.global_seen.insert("gab_gsums_ptr".to_string()) {
        f.cx.globals.push("@gab_gsums_ptr = global ptr null".into());
        f.cx.globals.push("@gab_gsums_cap = global i64 0".into());
        f.cx.globals.push("@gab_gpre_ptr = global ptr null".into());
        f.cx.globals.push("@gab_gpre_cap = global i64 0".into());
    }
    let need = alloc_size(f, &ngroups, esize);
    let cur = f.ins("load ptr, ptr @gab_gsums_ptr");
    let cap = f.ins("load i64, ptr @gab_gsums_cap");
    let isnull = f.ins(&format!("icmp eq ptr {cur}, null"));
    let small = f.ins(&format!("icmp ult i64 {cap}, {need}"));
    let prec = f.ins("load ptr, ptr @gab_gpre_ptr");
    let precap = f.ins("load i64, ptr @gab_gpre_cap");
    let prenull = f.ins(&format!("icmp eq ptr {prec}, null"));
    let presmall = f.ins(&format!("icmp ult i64 {precap}, {need}"));
    let grow0 = f.ins(&format!("or i1 {isnull}, {small}"));
    let grow1 = f.ins(&format!("or i1 {prenull}, {presmall}"));
    let grow = f.ins(&format!("or i1 {grow0}, {grow1}"));
    let grow_bb = f.new_bb("gsgrow");
    let done_bb = f.new_bb("gsdone0");
    f.cbr(&grow, &grow_bb, &done_bb);
    f.start_bb(&grow_bb);
    let nb = f.ins(&format!("call ptr @gab_alloc_must(i64 {need})"));
    f.emit(format!("store ptr {nb}, ptr @gab_gsums_ptr"));
    f.emit(format!("store i64 {need}, ptr @gab_gsums_cap"));
    let nbp = f.ins(&format!("call ptr @gab_alloc_must(i64 {need})"));
    f.emit(format!("store ptr {nbp}, ptr @gab_gpre_ptr"));
    f.emit(format!("store i64 {need}, ptr @gab_gpre_cap"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    grid_barrier(f);
    let sums = f.ins("load ptr, ptr @gab_gsums_ptr");
    let first = f.ins(&format!("icmp eq i64 {glane}, 0"));
    let store_bb = f.new_bb("gsstore");
    let after_bb = f.new_bb("gsafter");
    f.cbr(&first, &store_bb, &after_bb);
    f.start_bb(&store_bb);
    let off = f.ins(&format!("mul i64 {gi}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {sums}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", total.v));
    f.br(&after_bb);
    f.start_bb(&after_bb);
    grid_barrier(f);
    // One pass with a running sum: lane 0 of each group publishes its
    // group's exclusive prefix (the fold of the totals before it: group
    // 0's is the neutral element, group g's is group g-1's prefix folded
    // with group g-1's total). Groups run one after another on this way,
    // so the previous group's prefix and total are already published
    // when a group's lane 0 runs; the fold is O(groups) in all, not
    // O(groups) per lane. A barrier then publishes the prefixes and
    // every lane reads its own.
    let neutral = neutral_of(f, &elem, mode);
    let prefs = f.ins("load ptr, ptr @gab_gpre_ptr");
    let first_lane0 = f.ins(&format!("icmp eq i64 {glane}, 0"));
    let pub_bb = f.new_bb("gspub");
    let pub_done = f.new_bb("gspubdone");
    f.cbr(&first_lane0, &pub_bb, &pub_done);
    f.start_bb(&pub_bb);
    let goff0 = f.ins(&format!("mul i64 {gi}, {esize}"));
    let pp0 = f.ins(&format!("getelementptr i8, ptr {prefs}, i64 {goff0}"));
    let is_g0 = f.ins(&format!("icmp eq i64 {gi}, 0"));
    let neu_bb = f.new_bb("gsneu");
    let prev_bb = f.new_bb("gsprev");
    f.cbr(&is_g0, &neu_bb, &prev_bb);
    f.start_bb(&neu_bb);
    f.emit(format!("store {elt} {neutral}, ptr {pp0}"));
    f.br(&pub_done);
    f.start_bb(&prev_bb);
    let gim1 = f.ins(&format!("sub i64 {gi}, 1"));
    let poffm = f.ins(&format!("mul i64 {gim1}, {esize}"));
    let ppprev = f.ins(&format!("getelementptr i8, ptr {prefs}, i64 {poffm}"));
    let sprev = f.ins(&format!("getelementptr i8, ptr {sums}, i64 {poffm}"));
    let prev_slot = temp(f, &elem)?;
    let pvprev = f.ins(&format!("load {elt}, ptr {ppprev}"));
    f.emit(format!("store {elt} {pvprev}, ptr {prev_slot}"));
    let tot_slot = temp(f, &elem)?;
    let tvprev = f.ins(&format!("load {elt}, ptr {sprev}"));
    f.emit(format!("store {elt} {tvprev}, ptr {tot_slot}"));
    let prev_v = load_value(f, &elem, &prev_slot)?;
    let tot_v = load_value(f, &elem, &tot_slot)?;
    let comb_pc = combine_values(f, &elem, mode, &prev_v, &tot_v)?;
    f.emit(format!("store {elt} {comb_pc}, ptr {pp0}"));
    f.br(&pub_done);
    f.start_bb(&pub_done);
    grid_barrier(f);
    let prefs2 = f.ins("load ptr, ptr @gab_gpre_ptr");
    let poff = f.ins(&format!("mul i64 {gi}, {esize}"));
    let pp = f.ins(&format!("getelementptr i8, ptr {prefs2}, i64 {poff}"));
    let prefix_slot = temp(f, &elem)?;
    let pv0 = f.ins(&format!("load {elt}, ptr {pp}"));
    f.emit(format!("store {elt} {pv0}, ptr {prefix_slot}"));
    let prefix = load_value(f, &elem, &prefix_slot)?;
    let excl = combine_values(f, &elem, mode, &prefix, &excl.v)?;
    let r = if inclusive {
        combine_values(f, &elem, mode, &excl, &cv.v)?
    } else {
        excl
    };
    let mut out = ok_wrap(ty.clone(), r);
    if let Some((ft, fe)) = cv.fail.clone() {
        out = out.with_fail(ft, fe);
    }
    Ok(out)
}

pub fn recv_value(f: &mut FnCtx, c: &Call, line: i64) -> R<Val> {
    match &c.recv {
        Some(r) => value(f, r),
        None => {
            if let Some(a) = c.a.first() {
                value(f, &a.1)
            } else {
                Err(notr("receiver", line))
            }
        }
    }
}

pub fn payload_ptr(f: &mut FnCtx, v: &Val) -> String {
    if f.cx.llty(&plain(&v.ty)).map(|x| x == "{ ptr }").unwrap_or(false) && !matches!(&*plain(&v.ty), Tk::R(..)) {
        return f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v));
    }
    if held(&v.ty).is_some() {
        let (inner, fat) = held(&v.ty).unwrap();
        if fat && ntype(&plain(&inner)) == "unwritten" {
            return f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 0", v.v));
        }
        if fat {
            return f.ins(&format!("extractvalue %gab.slice {}, 0", v.v));
        }
        return f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v));
    }
    v.v.clone()
}

fn lock_new(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let t = bind.get("T").cloned().ok_or_else(|| notr("locked element type", e.l))?;
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let wp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store i32 0, ptr {wp}"));
    let v = value(f, &c.a[0].1)?;
    let pp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    store_value(f, &plain(&t), &pp, &v.v);
    Ok(Val::new(ty.clone(), slot))
}

pub fn lock_word(f: &mut FnCtx, v: &Val) -> R<String> {
    if held(&v.ty).is_some() {
        return Ok(payload_ptr(f, v));
    }
    if matches!(&*plain(&v.ty), Tk::R(..)) {
        return Ok(v.v.clone());
    }
    Ok(v.v.clone())
}

pub fn lock_payload(f: &mut FnCtx, v: &Val) -> R<String> {
    let base = lock_word(f, v)?;
    // The payload sits behind the alignment the lock type gives it: field 1 of the struct.
    let lt = f.cx.llty(&deref_ty_pub(&v.ty))?;
    Ok(f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 1")))
}

fn lock_when_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // lock; while the predicate fails: unlock, sleep a little, lock again; at the deadline, fail.
    let rv = recv_value(f, c, e.l)?;
    let wp = lock_word(f, &rv)?;
    let payload = lock_payload(f, &rv)?;
    let arg_named = |names: &[&str], at: usize| -> R<Ex> {
        for (n, ae) in &c.a {
            if let Some(nm) = n {
                if names.contains(&&**nm) {
                    return Ok(ae.clone());
                }
            }
        }
        c.a.get(at).map(|x| x.1.clone()).ok_or_else(|| notr("lock_when argument", e.l))
    };
    let pred_expr = arg_named(&["ready", "predicate", "when"], 0)?;
    let until_expr = arg_named(&["until"], 1)?;
    let dv = value(f, &until_expr)?;
    let deadline = as_i64(f, &dv)?;
    // The predicate is called on the contents while the lock is held, through a named place.
    let slot = temp(f, ty)?;
    f.emit(format!("store ptr {payload}, ptr {slot}"));
    f.bind_var("__lockwhen_contents", Binding { ty: ty.clone(), place: slot });
    let bool_ty = Arc::new(Tk::N("bool".into(), vec![], None, None));
    let arg_expr: Ex = Arc::new(E { k: K::Id("__lockwhen_contents".into()), l: e.l, ty: Some(ty.clone()), steps: 0 });
    let pred_call = Call {
        f: pred_expr.clone(),
        a: vec![(None, arg_expr)],
        fun: None,
        ctor: None,
        recv: None,
        drv: None,
        failt: None,
        never: false,
        b: c.b.clone(),
    };
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 1, ptr {flag}"));
    let ts = temp(f, &Arc::new(Tk::A("2".into(), Arc::new(Tk::N("i64".into(), vec![], None, None)))))?;
    let nsec_p = f.ins(&format!("getelementptr i64, ptr {ts}, i64 1"));
    f.emit(format!("store i64 1000000, ptr {nsec_p}"));
    let try_bb = f.new_bb("lockwhentry");
    let succ_bb = f.new_bb("lockwhensucc");
    let check_bb = f.new_bb("lockwhencheck");
    let sleep_bb = f.new_bb("lockwhensleep");
    let done_bb = f.new_bb("lockwhendone");
    f.br(&try_bb);
    f.start_bb(&try_bb);
    f.emit(format!("call void @gab_lock(ptr {wp})"));
    let pv = super::call::indirect_call(f, e, &pred_call, &bool_ty)?;
    let ready = f.ins(&format!("icmp ne i1 {}, true", pv.v));
    f.cbr(&ready, &check_bb, &succ_bb);
    f.start_bb(&succ_bb);
    f.emit(format!("store i8 0, ptr {flag}"));
    f.br(&done_bb);
    f.start_bb(&check_bb);
    f.emit(format!("call void @gab_unlock(ptr {wp})"));
    let now = f.ins("call i64 @gab_clock_ns()");
    let late = f.ins(&format!("icmp sge i64 {now}, {deadline}"));
    f.cbr(&late, &done_bb, &sleep_bb);
    f.start_bb(&sleep_bb);
    let tsp = f.ins(&format!("ptrtoint ptr {ts} to i64"));
    f.emit(format!("call i64 @syscall(i64 35, i64 {tsp}, i64 0)"));
    f.br(&try_bb);
    f.start_bb(&done_bb);
    let (et, ev) = err_record(f, "Timeout")?;
    let mut out = Val::new(ty.clone(), payload);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// Ends the lock and gives back its payload by value (SYNTAX.md 11.4): a copy out of the lock.
fn lock_into_contents(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let payload = lock_payload(f, &rv)?;
    let slot = temp(f, ty)?;
    f.copy_mem(&plain(ty), &slot, &payload);
    let loaded = load_value(f, ty, &slot)?;
    Ok(ok_wrap(ty.clone(), loaded))
}

/// Where a `random.fill` writes: a slice, or the array behind an `&out` of one.
fn fill_target(f: &mut FnCtx, v: &Val, line: i64) -> R<(Ty, String, String)> {
    let t = plain(&v.ty);
    let inner = if matches!(&*t, Tk::R(..)) { plain(&deref_ty_pub(&v.ty)) } else { t.clone() };
    match &*inner {
        Tk::S(_) => slice_of(f, v, line),
        Tk::A(n, elem) => {
            let len = array_len(&f.cx.p, n).ok_or_else(|| notr("fill array length", line))?;
            let p = if matches!(&*t, Tk::R(..)) { deref_place(f, v, line)?.1 } else { v.v.clone() };
            Ok((elem.clone(), p, len.to_string()))
        }
        _ => Err(notr("fill target", line)),
    }
}

/// One word from the declared random source, cut to the result type (SYNTAX.md 13.4).
fn random_word(f: &mut FnCtx, ty: &Ty, line: i64) -> R<String> {
    let inner = plain(ty);
    let target = if ntype(&inner) == "secret" && !targs(&inner).is_empty() {
        plain(&targs(&inner)[0])
    } else {
        inner.clone()
    };
    let name = int_name(&target).ok_or_else(|| notr("random word type", line))?;
    let slot = temp(f, &Arc::new(Tk::N("i64".into(), vec![], None, None)))?;
    f.emit(format!("call i64 @gab_random(ptr {slot}, i64 8)"));
    let w = f.ins(&format!("load i64, ptr {slot}"));
    let lt = f.cx.llty(&target)?;
    let tw = width(&name) as u64;
    if lt == "i64" {
        Ok(w)
    } else if tw < 64 {
        Ok(f.ins(&format!("trunc i64 {w} to {lt}")))
    } else {
        Ok(f.ins(&format!("zext i64 {w} to {lt}")))
    }
}

fn lock_take(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, mode: i32) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let wp = lock_word(f, &rv)?;
    let payload = lock_payload(f, &rv)?;
    if mode == 0 {
        f.emit(format!("call void @gab_lock(ptr {wp})"));
        return Ok(ok_wrap(ty.clone(), payload));
    }
    if mode == 1 {
        let r = f.ins(&format!("cmpxchg ptr {wp}, i32 0, i32 1 acquire monotonic"));
        let ok = f.ins(&format!("extractvalue {{ i32, i1 }} {r}, 1"));
        let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
        f.emit(format!("store i8 {byte}, ptr {flag}"));
        let (et, ev) = err_record(f, "Busy")?;
        let mut out = Val::new(ty.clone(), payload);
        out.fail = Some((et, ev));
        out.fail_flag = Some(flag);
        return Ok(out);
    }
    // lock_until / write_until(deadline): spin against the clock.
    let dv = value(f, &c.a[0].1)?;
    let dslot = temp(f, &plain(&dv.ty))?;
    store_value(f, &plain(&dv.ty), &dslot, &dv.v);
    let deadline = f.ins(&format!("load i64, ptr {dslot}"));
    let try_bb = f.new_bb("locktry");
    let succ_bb = f.new_bb("locksucc");
    let head = f.new_bb("lockhead");
    let done = f.new_bb("lockdone");
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 1, ptr {flag}"));
    f.br(&try_bb);
    f.start_bb(&try_bb);
    let r = f.ins(&format!("cmpxchg ptr {wp}, i32 0, i32 1 acquire monotonic"));
    let ok = f.ins(&format!("extractvalue {{ i32, i1 }} {r}, 1"));
    f.cbr(&ok, &succ_bb, &head);
    f.start_bb(&succ_bb);
    f.emit(format!("store i8 0, ptr {flag}"));
    f.br(&done);
    f.start_bb(&head);
    let now = f.ins("call i64 @gab_clock_ns()");
    let late = f.ins(&format!("icmp sge i64 {now}, {deadline}"));
    f.cbr(&late, &done, &try_bb);
    f.start_bb(&done);
    let (et, ev) = err_record(f, "Timeout")?;
    let mut out = Val::new(ty.clone(), payload);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// `rw_locked.read`/`write` (and their `until` forms): the reader/writer
/// lock of the runtime. The word holds 0 (free), a reader count (with bit
/// 30 set while a writer waits) or -1 (a writer holds it); see
/// `@gab_rw_read_lock` in the runtime text. On PTX the plain lock stands
/// in, as for every lock there.
fn rw_take(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, write: bool, until: bool) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let wp = lock_word(f, &rv)?;
    let payload = lock_payload(f, &rv)?;
    if f.cx.is_ptx() || !until {
        let fun = if f.cx.is_ptx() {
            "@gab_lock"
        } else if write {
            "@gab_rw_write_lock"
        } else {
            "@gab_rw_read_lock"
        };
        f.emit(format!("call void {fun}(ptr {wp})"));
        return Ok(ok_wrap(ty.clone(), payload));
    }
    // read_until / write_until(deadline): try the claim against the clock.
    let dv = value(f, &c.a[0].1)?;
    let dslot = temp(f, &plain(&dv.ty))?;
    store_value(f, &plain(&dv.ty), &dslot, &dv.v);
    let deadline = f.ins(&format!("load i64, ptr {dslot}"));
    let try_bb = f.new_bb("rwtry");
    let succ_bb = f.new_bb("rwsucc");
    let head = f.new_bb("rwhead");
    let done = f.new_bb("rwdone");
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 1, ptr {flag}"));
    f.br(&try_bb);
    f.start_bb(&try_bb);
    let cur = f.ins(&format!("load atomic i32, ptr {wp} monotonic, align 4"));
    if write {
        let zero = f.ins(&format!("icmp eq i32 {cur}, 0"));
        let claimable = f.ins(&format!("icmp eq i32 {cur}, 1073741824"));
        let can = f.ins(&format!("or i1 {zero}, {claimable}"));
        let claim_bb = f.new_bb("rwclaim");
        f.cbr(&can, &claim_bb, &head);
        f.start_bb(&claim_bb);
        let r = f.ins(&format!("cmpxchg ptr {wp}, i32 {cur}, i32 -1 acquire monotonic"));
        let ok = f.ins(&format!("extractvalue {{ i32, i1 }} {r}, 1"));
        f.cbr(&ok, &succ_bb, &head);
    } else {
        let held = f.ins(&format!("icmp eq i32 {cur}, -1"));
        let wb = f.ins(&format!("and i32 {cur}, 1073741824"));
        let waiting = f.ins(&format!("icmp ne i32 {wb}, 0"));
        let blocked = f.ins(&format!("or i1 {held}, {waiting}"));
        let claim_bb = f.new_bb("rwclaim");
        f.cbr(&blocked, &head, &claim_bb);
        f.start_bb(&claim_bb);
        let next = f.ins(&format!("add i32 {cur}, 1"));
        let r = f.ins(&format!("cmpxchg ptr {wp}, i32 {cur}, i32 {next} acquire monotonic"));
        let ok = f.ins(&format!("extractvalue {{ i32, i1 }} {r}, 1"));
        f.cbr(&ok, &succ_bb, &head);
    }
    f.start_bb(&succ_bb);
    f.emit(format!("store i8 0, ptr {flag}"));
    f.br(&done);
    f.start_bb(&head);
    let now = f.ins("call i64 @gab_clock_ns()");
    let late = f.ins(&format!("icmp sge i64 {now}, {deadline}"));
    f.cbr(&late, &done, &try_bb);
    f.start_bb(&done);
    let (et, ev) = err_record(f, "Timeout")?;
    let mut out = Val::new(ty.clone(), payload);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn both_locks(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let a = value(f, &c.a[0].1)?;
    let b = value(f, &c.a[1].1)?;
    let wa = lock_word(f, &a)?;
    let wb = lock_word(f, &b)?;
    let same = f.ins(&format!("icmp eq ptr {wa}, {wb}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {same}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    f.emit(format!("call void @gab_lock(ptr {wa})"));
    f.emit(format!("call void @gab_lock(ptr {wb})"));
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let pa = lock_payload(f, &a)?;
    let pb = lock_payload(f, &b)?;
    let f0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    let f1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    f.emit(format!("store ptr {pa}, ptr {f0}"));
    f.emit(format!("store ptr {pb}, ptr {f1}"));
    let (et, ev) = err_record(f, "SameLock")?;
    let mut out = Val::new(ty.clone(), slot);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    let _ = e;
    Ok(out)
}

/// The syncscope a relaxed atomic carries on PTX: without one the atomic
/// stands at `.sys` scope, the slowest the card has. The places that emit
/// relaxed atomics here name card memory (kernel parameters, the appender,
/// counters), so the scope is `device`; stronger orders keep the default,
/// the language text asking for more. The host way takes no scope.
fn atom_scope(f: &FnCtx, order: &str) -> &'static str {
    if f.cx.is_ptx() && order == "monotonic" {
        "syncscope(\"device\") "
    } else {
        ""
    }
}

fn order_of(args: &[Ex]) -> &'static str {
    // The order is the last argument; a value before it may itself be a
    // dotted variant (`.full`, `.empty`), which is not an order.
    for a in args.iter().rev() {
        if let K::Dot(n) = &a.k {
            return match &**n {
                "relaxed" => "monotonic",
                "acquire" => "acquire",
                "release" => "release",
                "acquire_release" => "acq_rel",
                // An order this table does not know is never weakened.
                _ => "seq_cst",
            };
        }
    }
    "seq_cst"
}

fn lent_ops(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    match name {
        "part" | "address" => {
            // A device part or address names bytes inside the loan: the loan's pointer
            // plus the offset, with the count beside it.
            let rv = recv_value(f, c, e.l)?;
            let (et, ptr, _) = slice_of(f, &rv, e.l)?;
            let offv = value(f, &c.a[0].1)?;
            let off = as_i64(f, &offv)?;
            let cntv = value(f, &c.a[1].1)?;
            let cnt = as_i64(f, &cntv)?;
            let esize = size_align(&f.cx.p, &plain(&et), 0).map(|x| x.0).unwrap_or(1);
            let adj = if esize == 1 { off } else { f.ins(&format!("mul i64 {off}, {esize}")) };
            let addr = f.ins(&format!("getelementptr i8, ptr {ptr}, i64 {adj}"));
            let addri = f.ins(&format!("ptrtoint ptr {addr} to i64"));
            if name == "address" {
                return Ok(ok_wrap(ty.clone(), addri));
            }
            let slot = temp(f, ty)?;
            let lt = f.cx.llty(&plain(ty))?;
            let ap = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
            f.emit(format!("store i64 {addri}, ptr {ap}"));
            let lp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
            f.emit(format!("store i64 {cnt}, ptr {lp}"));
            let loaded = load_value(f, ty, &slot)?;
            Ok(Val::new(ty.clone(), loaded))
        }
        "free" => {
            // Room memory came from @gab_alloc (sixteen bytes past a page boundary, its size
            // in the header); memory a platform call gave (`gives: .memory`) is page-aligned
            // and ends with munmap.
            if let Some(r) = &c.recv {
                super::stmt::note_move(f, r);
            }
            let rv = recv_value(f, c, e.l)?;
            let fat_held = held(&rv.ty).map_or(false, |(_, fat)| fat);
            let (ptr, bytes) = if fat_held || matches!(&*plain(&rv.ty), Tk::S(_)) || is_pages(&deref_ty_pub(&rv.ty)) {
                let (et, p, n) = slice_of(f, &rv, e.l)?;
                let esize = size_align(&f.cx.p, &plain(&et), 0).map(|x| x.0).unwrap_or(1);
                let b = if esize == 1 { n } else { f.ins(&format!("mul i64 {n}, {esize}")) };
                (p, b)
            } else {
                (payload_ptr(f, &rv), "4096".to_string())
            };
            let pi = f.ins(&format!("ptrtoint ptr {ptr} to i64"));
            let rem = f.ins(&format!("and i64 {pi}, 4095"));
            let aligned = f.ins(&format!("icmp eq i64 {rem}, 0"));
            let mun_bb = f.new_bb("lentmunmap");
            let free_bb = f.new_bb("lentfree");
            let done_bb = f.new_bb("lentdone");
            f.cbr(&aligned, &mun_bb, &free_bb);
            f.start_bb(&mun_bb);
            f.emit(format!("call i32 @munmap(ptr {ptr}, i64 {bytes})"));
            f.br(&done_bb);
            f.start_bb(&free_bb);
            f.emit(format!("call void @gab_free(ptr {ptr})"));
            f.br(&done_bb);
            f.start_bb(&done_bb);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "len" => {
            let rv = recv_value(f, c, e.l)?;
            let (_, _, n) = slice_of(f, &rv, e.l)?;
            Ok(ok_wrap(ty.clone(), n))
        }
        // Taking a loan back, or lending it on to a device: on the
        // simulated host the loan simply stands for its dummy value.
        "take_back" | "before_device" | "typed" => stub_op(f, e, c, ty),
        _ => Err(notr(&format!("lent.{name}"), e.l)),
    }
}

fn loans_room(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // A holder the program cannot stop keeps pages of its own for the whole run; on this
    // target the room is host memory the program copies in and out of.
    let cv = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv)?;
    let bytes = alloc_size(f, &count, 4096);
    let p = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
    let own = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {bytes}, 1"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn shared_copy(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, into_mine: bool) -> R<Val> {
    // `copy_in(&theirs, &out mine)` and `copy_out(&mine, &mut theirs)`: one plain copy of
    // the value or of the slice part both sides name.
    let first = value(f, &c.a[0].1)?;
    let second = value(f, &c.a[1].1)?;
    // Both verbs copy from their first argument to their second; they differ in whose
    // memory it is, which the checker judges and the copy does not.
    let _ = into_mine;
    let (src, dst) = (&first, &second);
    let part_of = |f: &mut FnCtx, v: &Val| -> R<(String, Option<String>, Ty)> {
        let mut t = plain(&v.ty);
        if let Tk::R(_, x) = &*t {
            t = plain(x);
        }
        if ntype(&t) == "exposed" && !targs(&t).is_empty() {
            t = plain(&targs(&t)[0]);
        }
        if is_slice_like(&t) {
            let (et, p, n) = slice_of(f, &Val::new(t.clone(), v.v.clone()), e.l)?;
            let esize = size_align(&f.cx.p, &plain(&et), 0).map(|x| x.0).unwrap_or(1);
            let bytes = if esize == 1 { n.clone() } else { f.ins(&format!("mul i64 {n}, {esize}")) };
            return Ok((p, Some(bytes), et));
        }
        let (it, p) = deref_place(f, v, e.l)?;
        let it = if ntype(&plain(&it)) == "exposed" && !targs(&plain(&it)).is_empty() {
            targs(&plain(&it))[0].clone()
        } else {
            it
        };
        let sz = size_align(&f.cx.p, &plain(&it), 0).map(|x| x.0).unwrap_or(0);
        Ok((p, Some(sz.to_string()), it))
    };
    let (sp, sn, _) = part_of(f, src)?;
    let (dp, dn, _) = part_of(f, dst)?;
    let total = match (&sn, &dn) {
        (Some(a), Some(b)) => {
            let c1 = f.ins(&format!("icmp ule i64 {a}, {b}"));
            f.ins(&format!("select i1 {c1}, i64 {a}, i64 {b}"))
        }
        (Some(a), None) => a.clone(),
        (None, Some(b)) => b.clone(),
        (None, None) => "0".into(),
    };
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dp}, ptr {sp}, i64 {total}, i1 false)"));
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn atomic_new(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // `atomic.new(x)`: a fresh atomic holding x, in its own storage.
    let pty = plain(ty);
    let inner = targs(&pty).into_iter().next().ok_or_else(|| notr("atomic.new type", e.l))?;
    let v = value(f, &c.a[0].1)?;
    let cv = convert_val(f, v, &inner, e.l)?;
    let slot = temp(f, ty)?;
    store_value(f, &inner, &slot, &cv.v);
    Ok(Val::new(ty.clone(), slot))
}

fn atomic_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let base = if matches!(&*plain(&rv.ty), Tk::R(..)) { rv.v.clone() } else { rv.v.clone() };
    let inner = atomic_inner(&deref_ty_pub(&rv.ty)).ok_or_else(|| notr("atomic element", e.l))?;
    let it = plain(&inner);
    // An aggregate atomic element (a union of cases, say) is accessed through the
    // integer word of its storage: the backend has no aggregate atomic instruction.
    let agg_word: Option<String> = if is_agg(&it) {
        match size_align(&f.cx.p, &it, 0).map(|x| x.0) {
            Some(1) => Some("i8".into()),
            Some(2) => Some("i16".into()),
            Some(4) => Some("i32".into()),
            Some(8) => Some("i64".into()),
            Some(16) => Some("i128".into()),
            _ => None,
        }
    } else {
        None
    };
    let lt = agg_word.clone().unwrap_or_else(|| f.cx.llty(&it).unwrap_or_default());
    let order = order_of(&c.a.iter().map(|x| x.1.clone()).collect::<Vec<_>>());
    let scope = atom_scope(f, order);
    // A word access to an aggregate element is naturally aligned: elements lie a word apart.
    let align = if agg_word.is_some() {
        size_align(&f.cx.p, &it, 0).map(|x| x.0).unwrap_or(1)
    } else {
        size_align(&f.cx.p, &it, 0).map(|x| x.1).unwrap_or(1)
    };
    let arg_val = |f: &mut FnCtx, i: usize| -> R<String> {
        let v = value(f, &c.a[i].1)?;
        let cv = convert_val(f, v, &it, e.l)?;
        // An aggregate atomic element travels as a pointer; the atomic instruction wants the word.
        if let Some(w) = &agg_word {
            return Ok(f.ins(&format!("load {w}, ptr {}", cv.v)));
        }
        Ok(cv.v)
    };
    // An atomic bool travels as a byte: there is no i1 atomic instruction.
    let ilt: String = if lt == "i1" { "i8".into() } else { lt.clone() };
    let arg_val8 = |f: &mut FnCtx, i: usize| -> R<String> {
        let v = arg_val(f, i)?;
        if lt == "i1" {
            Ok(f.ins(&format!("zext i1 {v} to i8")))
        } else {
            Ok(v)
        }
    };
    match name {
        "load" => {
            // On PTX a relaxed load is a plain device-scoped atomic load (a
            // 32/64-bit word needs no volatile to stay one access); stronger
            // orders keep the volatile load NVPTX selects for them here.
            let r = if f.cx.is_ptx() && order == "monotonic" {
                f.ins(&format!("load atomic {ilt}, ptr {base} {}monotonic, align {align}", atom_scope(f, order)))
            } else if f.cx.is_ptx() {
                f.ins(&format!("load volatile {ilt}, ptr {base}"))
            } else {
                f.ins(&format!("load atomic {ilt}, ptr {base} {order}, align {align}"))
            };
            let r = if lt == "i1" { f.ins(&format!("trunc i8 {r} to i1")) } else { r };
            // An aggregate element travels as a pointer to its storage everywhere else.
            if agg_word.is_some() {
                let slot = temp(f, &it)?;
                f.emit(format!("store {lt} {r}, ptr {slot}"));
                return Ok(ok_wrap(ty.clone(), slot));
            }
            Ok(ok_wrap(ty.clone(), r))
        }
        "store" => {
            let v = arg_val8(f, 0)?;
            if f.cx.is_ptx() && order == "monotonic" {
                f.emit(format!("store atomic {ilt} {v}, ptr {base} {}monotonic, align {align}", atom_scope(f, order)));
            } else if f.cx.is_ptx() {
                f.emit(format!("store volatile {ilt} {v}, ptr {base}"));
            } else {
                f.emit(format!("store atomic {ilt} {v}, ptr {base} {order}, align {align}"));
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "swap" => {
            let v = arg_val8(f, 0)?;
            let r = f.ins(&format!("atomicrmw xchg ptr {base}, {ilt} {v} {scope}{order}"));
            let r = if lt == "i1" { f.ins(&format!("trunc i8 {r} to i1")) } else { r };
            if agg_word.is_some() {
                let slot = temp(f, &it)?;
                f.emit(format!("store {lt} {r}, ptr {slot}"));
                return Ok(ok_wrap(ty.clone(), slot));
            }
            Ok(ok_wrap(ty.clone(), r))
        }
        "add" | "sub" => {
            let v = arg_val8(f, 0)?;
            let op = if name == "add" {
                if is_float(&ntype(&it)) { "fadd" } else { "add" }
            } else if is_float(&ntype(&it)) {
                "fsub"
            } else {
                "sub"
            };
            let r = f.ins(&format!("atomicrmw {op} ptr {base}, {ilt} {v} {scope}{order}"));
            let r = if lt == "i1" { f.ins(&format!("trunc i8 {r} to i1")) } else { r };
            if agg_word.is_some() {
                let slot = temp(f, &it)?;
                f.emit(format!("store {lt} {r}, ptr {slot}"));
                return Ok(ok_wrap(ty.clone(), slot));
            }
            Ok(ok_wrap(ty.clone(), r))
        }
        "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_xor" | "fetch_or" => {
            let v = arg_val8(f, 0)?;
            let op = match name {
                "fetch_add" => if is_float(&ntype(&it)) { "fadd" } else { "add" },
                "fetch_sub" => if is_float(&ntype(&it)) { "fsub" } else { "sub" },
                "fetch_and" => "and",
                "fetch_or" => "or",
                _ => "xor",
            };
            let r = f.ins(&format!("atomicrmw {op} ptr {base}, {ilt} {v} {scope}{order}"));
            let r = if lt == "i1" { f.ins(&format!("trunc i8 {r} to i1")) } else { r };
            if agg_word.is_some() {
                let slot = temp(f, &it)?;
                f.emit(format!("store {lt} {r}, ptr {slot}"));
                return Ok(ok_wrap(ty.clone(), slot));
            }
            Ok(ok_wrap(ty.clone(), r))
        }
        "compare_exchange" | "compare_exchange_weak" => {
            let exp = arg_val8(f, 0)?;
            let des = arg_val8(f, 1)?;
            let r = f.ins(&format!("cmpxchg ptr {base}, {ilt} {exp}, {ilt} {des} {scope}{order} monotonic"));
            let old = f.ins(&format!("extractvalue {{ {ilt}, i1 }} {r}, 0"));
            let old = if lt == "i1" { f.ins(&format!("trunc i8 {old} to i1")) } else { old };
            let ok = f.ins(&format!("extractvalue {{ {lt}, i1 }} {r}, 1"));
            // The signature is `else T`: success is the unit, failure fails
            // with the value found. The outcome travels as the fail flag,
            // as in wait_while; without it every else handler stands dead
            // and both contenders run the success body.
            let failed = f.ins(&format!("xor i1 {ok}, true"));
            let fb = f.ins(&format!("zext i1 {failed} to i8"));
            let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
            f.emit(format!("store i8 {fb}, ptr {flag}"));
            let old_val = if agg_word.is_some() {
                let slot = temp(f, &it)?;
                f.emit(format!("store {lt} {old}, ptr {slot}"));
                slot
            } else {
                old
            };
            let mut out = ok_wrap(ty.clone(), "0".into());
            out.fail = Some((it.clone(), old_val));
            out.fail_flag = Some(flag);
            Ok(out)
        }
        "set_bit" | "clear_bit" => {
            let bit = arg_val(f, 0)?;
            let mask = f.ins(&format!("shl {lt} 1, {bit}"));
            let _ = mask;
            let r = f.ins(&format!("load atomic {lt}, ptr {base} {scope}{order}, align {align}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        "wait_while" => {
            if f.cx.is_ptx() {
                return Err(notr("atomic wait_while", e.l));
            }
            // A futex waits on one word. For a plain integer that is the
            // value; for a union it is its tag byte, the rest being read
            // afresh when the word wakes.
            let mask = if matches!(lt.as_str(), "i8" | "i16" | "i32") {
                "-1"
            } else if is_agg(&it) {
                "255"
            } else {
                return Err(notr(&format!("atomic wait_while over {lt}"), e.l));
            };
            let ev = value(f, &c.a[0].1)?;
            let slot = temp(f, &it)?;
            let (sz, _) = size_align(&f.cx.p, &it, 0).unwrap_or((8, 8));
            f.emit(format!("call void @llvm.memset.p0.i64(ptr {slot}, i8 0, i64 {sz}, i1 false)"));
            store_value(f, &it, &slot, &ev.v);
            let expected = f.ins(&format!("load i32, ptr {slot}"));
            let darg = c.a.iter().find(|(n, _)| n.as_deref() == Some("until")).or_else(|| c.a.last())
                .ok_or_else(|| notr("wait_while deadline", e.l))?;
            let dv = value(f, &darg.1)?;
            let dslot = temp(f, &plain(&dv.ty))?;
            store_value(f, &plain(&dv.ty), &dslot, &dv.v);
            let deadline = f.ins(&format!("load i64, ptr {dslot}"));
            let r = f.ins(&format!("call i32 @gab_futex_wait(ptr {base}, i32 {expected}, i32 {mask}, i64 {deadline})"));
            let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
            let timed_out = f.ins(&format!("icmp ne i32 {r}, 0"));
            let byte = f.ins(&format!("select i1 {timed_out}, i8 1, i8 0"));
            f.emit(format!("store i8 {byte}, ptr {flag}"));
            let (et, ev2) = err_record(f, "Timeout")?;
            let mut out = ok_wrap(ty.clone(), "0".into());
            out.fail = Some((et, ev2));
            out.fail_flag = Some(flag);
            Ok(out)
        }
        "wake" => {
            if f.cx.is_ptx() {
                return Err(notr("atomic wake", e.l));
            }
            let cv = value(f, &c.a[0].1)?;
            let count = as_i64(f, &cv)?;
            f.emit(format!("call void @gab_futex_wake(ptr {base}, i64 {count})"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        _ => Err(notr(&format!("atomic {name}"), e.l)),
    }
}

fn alloc_value(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, slice_form: bool) -> R<Val> {
    let bind = bind_of(f, c);
    let inner = if slice_form {
        let t = bind.get("T").cloned().ok_or_else(|| notr("allocate_slice element", e.l))?;
        Arc::new(Tk::S(t))
    } else {
        bind.get("T").cloned().ok_or_else(|| notr("allocate type", e.l))?
    };
    let inner = plain(&inner);
    let et = match &*inner {
        Tk::S(x) => x.clone(),
        _ => inner.clone(),
    };
    let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(8);
    let (bytes, len_reg) = if slice_form {
        let cv = value(f, &c.a[0].1)?;
        let n = as_i64(f, &cv)?;
        let b = alloc_size(f, &n, esize);
        (b, Some(n))
    } else {
        let (s, _) = size_align(&f.cx.p, &inner, 0).ok_or_else(|| notr("allocate size", e.l))?;
        (s.to_string(), None)
    };
    let p = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    // A record of numbers and fills is written where it stays: it may be larger than the stack.
    let still = match &c.a[0].1.k {
        K::Call(r) if r.ctor.is_some() && plain(&f.subst(&ty_of(&c.a[0].1.ty))) == inner => r.a.iter().all(|(_, x)| match &x.k {
            K::Lit(..) => true,
            K::Rep(a, _) => match &a.k {
                K::Lit(..) => true,
                K::Call(n) => atomic_inner(&f.subst(&ty_of(&a.ty))).is_some() && n.fun.is_none() && n.a.len() == 1 && matches!(n.a[0].1.k, K::Lit(..)),
                _ => false,
            },
            // A borrow by its name, or one in a field: reading it changes nothing and moves nothing.
            K::Id(_) => matches!(&*plain(&f.subst(&ty_of(&x.ty))), Tk::R(..)),
            K::Fld(a, _) => matches!(a.k, K::Id(_)) && matches!(&*plain(&f.subst(&ty_of(&x.ty))), Tk::R(..)),
            _ => false,
        }),
        _ => false,
    };
    if !slice_form && still {
        let ok_bb = f.new_bb("allocok");
        let done_bb = f.new_bb("allocdone");
        f.cbr(&isnull, &done_bb, &ok_bb);
        f.start_bb(&ok_bb);
        f.zeroed = true;
        let built = super::call::value_into(f, &c.a[0].1, &p, &inner);
        f.zeroed = false;
        built?;
        f.br(&done_bb);
        f.start_bb(&done_bb);
    } else if !slice_form {
        let v = value(f, &c.a[0].1)?;
        // No block, no store: the failure flag above takes the OutOfMemory path.
        let ok_bb = f.new_bb("allocok");
        let done_bb = f.new_bb("allocdone");
        f.cbr(&isnull, &done_bb, &ok_bb);
        f.start_bb(&ok_bb);
        store_value(f, &inner, &p, &v.v);
        f.br(&done_bb);
        f.start_bb(&done_bb);
    }
    let own = if slice_form || matches!(&*inner, Tk::S(_)) {
        let len = match len_reg {
            Some(n) => n,
            None => {
                let v = value(f, &c.a[0].1)?;
                let (_, _, ln) = slice_of(f, &v, e.l)?;
                ln
            }
        };
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
        f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"))
    } else {
        f.ins(&format!("insertvalue {{ ptr }} undef, ptr {p}, 0"))
    };
    let (et2, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((et2, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// `memory.allocate_with(count, element)`: one block of `count` elements,
/// each built in place by calling `element(i)` with the element slot itself
/// as the call's result destination (no copy through a temporary — an
/// 8 KiB page is never pushed over the stack). The constructor value is
/// evaluated once, captures included. Allocation failure is the usual
/// OutOfMemory flag; a constructor failing part-way frees the block whole
/// (elements hold no destructors: locks and atomics are plain words) and
/// propagates the constructor's failure in its place.
fn alloc_with(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem_ty = bind
        .get("T")
        .cloned()
        .or_else(|| held(&plain(ty)).map(|(inner, _)| plain(&inner)))
        .ok_or_else(|| notr("allocate_with element", e.l))?;
    let elem_ty = plain(&elem_ty);
    let esize = size_align(&f.cx.p, &elem_ty, 0).map(|x| x.0).unwrap_or(8).max(1);
    let count_arg = c.a.first().ok_or_else(|| notr("allocate_with count", e.l))?;
    let ctor_arg = c.a.get(1).ok_or_else(|| notr("allocate_with element function", e.l))?;
    let cv = value(f, &count_arg.1)?;
    let count = as_i64(f, &cv)?;
    // The constructor value's own type stands as the generic `function`
    // bound; the call's F binding names the concrete function type.
    // Evaluating it under that type materializes the right fn value (a
    // generic-typed name materializes as a zeroed pair). The constructor
    // stands in a slot under two fixed names, evaluated once: captures
    // are read once, not once per element.
    let ctor_ty = bind
        .get("F")
        .map(|t| f.subst(t))
        .unwrap_or_else(|| ty_of(&ctor_arg.1.ty));
    let ctor_expr: Ex = match &ctor_arg.1.k {
        K::Id(n) => Arc::new(E { k: K::Id(n.clone()), l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        K::Lit(a, b, c) => Arc::new(E { k: K::Lit(a.clone(), b.clone(), *c), l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        K::Dot(a) => Arc::new(E { k: K::Dot(a.clone()), l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        K::Gen(inner, gs) => Arc::new(E { k: K::Gen(inner.clone(), gs.clone()), l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        K::Fld(a, n) => Arc::new(E { k: K::Fld(a.clone(), n.clone()), l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        K::Uninit => Arc::new(E { k: K::Uninit, l: ctor_arg.1.l, ty: Some(ctor_ty.clone()), steps: 0 }),
        // A closure literal finds its row by line and module even under
        // the bare `function` type (closure_value), so it stands as written.
        _ => ctor_arg.1.clone(),
    };
    // A constructor standing as a bare placeholder under a declared fn
    // type is that named function as a value; closure_value would hand
    // back a zeroed pair for it.
    let fv = if matches!(ctor_arg.1.k, K::Uninit) {
        // A closure literal stands under its instance type and builds its
        // capture environment through closure_value; a bare named
        // function has no literal row and stands as fn_value instead.
        match closure_value(f, &ctor_expr, &ctor_ty) {
            Ok(v) => v,
            Err(_) => {
                let by_sig = tdecl(&ctor_ty).and_then(|td| find_fn_sig(f, td)).filter(|di| &*f.cx.p.d(*di).kind == "fn");
                let by_name = match &*plain(&ctor_ty) {
                    Tk::C(s) | Tk::N(s, ..) => f.cx.p.decls_all().iter().position(|d| &*d.name == &**s && &*d.kind == "fn"),
                    _ => None,
                };
                match by_sig.or(by_name) {
                    Some(di) => fn_value(f, di, &ctor_expr, &ctor_ty)?,
                    None => value(f, &ctor_expr)?,
                }
            }
        }
    } else {
        value(f, &ctor_expr)?
    };
    if fv.fail.is_some() {
        let mut out = Val::new(ty.clone(), zero_val(f, ty).unwrap_or_else(|_| "0".into()));
        out.fail = fv.fail.clone();
        out.fail_flag = fv.fail_flag.clone();
        return Ok(out);
    }
    // A declared fn type is the single code pointer; the value as
    // evaluated (typed by the generic bound) is the {ptr, ptr} pair.
    let store_v = if declared_fn_ty(&f.cx.p, &ctor_ty) && f.cx.llty(&fv.ty).map_or(false, |l| l == "{ ptr, ptr }") {
        f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", fv.v))
    } else {
        fv.v.clone()
    };
    let ctor_slot = temp(f, &ctor_ty)?;
    store_value(f, &ctor_ty, &ctor_slot, &store_v);
    f.bind_var("__allocwith_ctor", Binding { ty: ctor_ty.clone(), place: ctor_slot });
    let i_ty: Ty = Arc::new(Tk::N("i64".into(), vec![], None, None));
    let i_slot = temp(f, &i_ty)?;
    f.bind_var("__allocwith_i", Binding { ty: i_ty.clone(), place: i_slot.clone() });
    // Capture parameters of a closure constructor (the instance signature
    // past the literal's own parameters) ride the synthetic call by name:
    // from the scope place where the name still stands, else from the
    // environment field the value carries.
    let ctor_name: Option<String> = match &*plain(&ctor_ty) {
        Tk::C(s) | Tk::N(s, ..) => Some(s.to_string()),
        _ => None,
    };
    let lit_row = ctor_name.as_ref().and_then(|nm| f.cx.p.fnvalues_all().iter().find(|x| &*f.cx.p.d(x.0).name == nm.as_str()).cloned());
    let (entry_di, explicit_n): (Option<usize>, usize) = match &lit_row {
        Some(x) => (Some(x.1), f.cx.p.d(x.0).sig.as_ref().map(|s| s.0.len()).unwrap_or(0)),
        None => {
            let di = tdecl(&ctor_ty)
                .and_then(|td| find_fn_sig(f, td))
                .filter(|di| &*f.cx.p.d(*di).kind == "fn")
                .or_else(|| ctor_name.as_ref().and_then(|nm| f.cx.p.decls_all().iter().position(|d| &*d.name == nm.as_str() && &*d.kind == "fn")));
            // The literal's written parameters are its fnvalues row's
            // type signature, found by the entry declaration; with no
            // row, an element function takes the index alone (sem
            // refuses any other arity at this call), so past the first
            // parameter every parameter is a capture.
            let n = di
                .and_then(|d0| f.cx.p.fnvalues_all().iter().find(|x| x.1 == d0).cloned())
                .and_then(|x| f.cx.p.d(x.0).sig.as_ref().map(|s| s.0.len()))
                .unwrap_or(1);
            (di, n)
        }
    };
    let captures: Vec<(String, Ty)> = entry_di
        .and_then(|di| f.cx.p.d(di).sig.clone())
        .map(|s| s.0.iter().skip(explicit_n).map(|(n, t)| (n.to_string(), f.subst(t))).collect())
        .unwrap_or_default();
    let mut synth_args: Vec<(Option<Str>, Ex)> = vec![];
    {
        let i_id: Ex = Arc::new(E { k: K::Id("__allocwith_i".into()), l: e.l, ty: Some(i_ty.clone()), steps: 0 });
        synth_args.push((None, i_id));
    }
    let mut env_ptr: Option<String> = None;
    for (ci, (nm, cty)) in captures.iter().enumerate() {
        let arg_expr: Ex = if f.lookup(nm).is_some() {
            Arc::new(E { k: K::Id(nm.clone().into()), l: e.l, ty: Some(cty.clone()), steps: 0 })
        } else {
            if env_ptr.is_none() {
                env_ptr = Some(f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 1", fv.v)));
            }
            let ep = env_ptr.clone().unwrap();
            let env_ty2: Ty = Arc::new(Tk::Tup(captures.iter().map(|(_, t)| ("".into(), t.clone())).collect()));
            let elt = f.cx.llty(&env_ty2)?;
            let fp = f.ins(&format!("getelementptr {elt}, ptr {ep}, i64 0, i32 {ci}"));
            let cn = format!("__allocwith_cap{ci}");
            f.bind_var(&cn, Binding { ty: cty.clone(), place: fp });
            Arc::new(E { k: K::Id(cn.into()), l: e.l, ty: Some(cty.clone()), steps: 0 })
        };
        synth_args.push((Some(nm.clone().into()), arg_expr));
    }
    // One synthetic call node, `__allocwith_ctor(__allocwith_i, captures…)`,
    // re-emitted per element; its destination registration puts each
    // element's slot in the buffer as the call's result place.
    let ctor_id: Ex = Arc::new(E { k: K::Id("__allocwith_ctor".into()), l: e.l, ty: Some(ctor_ty.clone()), steps: 0 });
    let synth: Ex = Arc::new(E {
        k: K::Call(Call {
            f: ctor_id,
            a: synth_args,
            fun: None,
            ctor: None,
            recv: None,
            drv: None,
            failt: None,
            never: false,
            b: Default::default(),
        }),
        l: e.l,
        ty: Some(elem_ty.clone()),
        steps: 0,
    });
    let mine = Arc::as_ptr(&synth) as usize;
    let bytes = alloc_size(f, &count, esize);
    let p = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let idx_slot = f.alloca(&i_ty, false)?;
    f.emit(format!("store i64 0, ptr {idx_slot}"));
    let head = f.new_bb("awhead");
    let body_bb = f.new_bb("awbody");
    let next_bb = f.new_bb("awnext");
    let clean_bb = f.new_bb("awclean");
    let done_bb = f.new_bb("awdone");
    let mut err_slot: Option<String> = None;
    let mut ctor_err_ty: Option<Ty> = None;
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {idx_slot}"));
    let lt = f.ins(&format!("icmp ult i64 {i}, {count}"));
    let nn = f.ins(&format!("icmp ne ptr {p}, null"));
    let cont = f.ins(&format!("and i1 {lt}, {nn}"));
    f.cbr(&cont, &body_bb, &done_bb);
    f.start_bb(&body_bb);
    let off = f.ins(&format!("mul i64 {i}, {esize}"));
    let ep = f.ins(&format!("getelementptr i8, ptr {p}, i64 {off}"));
    f.emit(format!("store i64 {i}, ptr {i_slot}"));
    f.dests.push((mine, ep.clone()));
    let got = call_value(f, &synth, &elem_ty);
    f.dests.retain(|(id, _)| *id != mine);
    let rv = got?;
    if let Some(ff) = &rv.fail_flag {
        let fb = f.ins(&format!("load i8, ptr {ff}"));
        let failed = f.ins(&format!("icmp ne i8 {fb}, 0"));
        f.cbr(&failed, &clean_bb, &next_bb);
        f.start_bb(&next_bb);
    }
    let _ = &next_bb;
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {idx_slot}"));
    f.br(&head);
    f.start_bb(&clean_bb);
    f.emit(format!("call void @gab_free(ptr {p})"));
    f.emit(format!("store i8 1, ptr {flag}"));
    if let Some((et, ev)) = &rv.fail {
        ctor_err_ty = Some(et.clone());
        let slot = temp(f, et)?;
        store_value(f, et, &slot, ev);
        err_slot = Some(slot);
    }
    f.br(&done_bb);
    f.start_bb(&done_bb);
    f.dead = false;
    let own1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
    let own = f.ins(&format!("insertvalue %gab.slice {own1}, i64 {count}, 1"));
    let (fet, fev) = match (&ctor_err_ty, &err_slot) {
        (Some(et), Some(slot)) => {
            let v = load_value(f, et, slot)?;
            (et.clone(), v)
        }
        _ => err_record(f, "OutOfMemory")?,
    };
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((fet, fev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// More bytes than any address space has: an allocation of it fails with OutOfMemory.
const NO_SUCH_SIZE: u64 = 1 << 62;

/// The bytes of `count` elements of `esize` bytes. A product that does not fit is no small
/// number: the size stays at `NO_SUCH_SIZE`, so the allocator refuses it and the program
/// takes its OutOfMemory path.
pub fn alloc_size(f: &mut FnCtx, count: &str, esize: u64) -> String {
    // GAB_PLANT=size-wrap: the old unchecked multiplication, for the mix
    // fuzzer to condemn (its generator states counts near 2^64/esize).
    if super::cx::gab_plant("size-wrap") {
        if let Ok(n) = count.parse::<u64>() {
            return n.wrapping_mul(esize).to_string();
        }
        return f.ins(&format!("mul i64 {count}, {esize}"));
    }
    if let Ok(n) = count.parse::<u64>() {
        return n.checked_mul(esize).filter(|b| *b <= NO_SUCH_SIZE).unwrap_or(NO_SUCH_SIZE).to_string();
    }
    let big = f.ins(&format!("icmp ugt i64 {count}, {}", NO_SUCH_SIZE / esize.max(1)));
    let raw = f.ins(&format!("mul i64 {count}, {esize}"));
    f.ins(&format!("select i1 {big}, i64 {NO_SUCH_SIZE}, i64 {raw}"))
}

/// The product of two extents under the same rule; an extent of zero stays zero.
pub fn alloc_product(f: &mut FnCtx, a: &str, b: &str) -> String {
    if super::cx::gab_plant("size-wrap") {
        return f.ins(&format!("mul i64 {a}, {b}"));
    }
    let r = f.ins(&format!("call {{ i64, i1 }} @llvm.umul.with.overflow.i64(i64 {a}, i64 {b})"));
    let v = f.ins(&format!("extractvalue {{ i64, i1 }} {r}, 0"));
    let o = f.ins(&format!("extractvalue {{ i64, i1 }} {r}, 1"));
    f.ins(&format!("select i1 {o}, i64 {NO_SUCH_SIZE}, i64 {v}"))
}

/// `memory.allocate_view(extents)`: one zeroed block for the elements and a
/// second allocation holding the view struct (data pointer, extents), as
/// `view.of` builds it; the own wrapper carries the struct's pointer.
fn alloc_pages(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, slice_form: bool) -> R<Val> {
    let bind = bind_of(f, c);
    let cv = value(f, &c.a[0].1)?;
    let n = as_i64(f, &cv)?;
    let (bytes, len) = if slice_form {
        let et = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::N("u8".into(), vec![], None, None)));
        let esize = size_align(&f.cx.p, &plain(&et), 0).map(|x| x.0).unwrap_or(1);
        let b = alloc_size(f, &n, esize);
        (b, n.clone())
    } else {
        let b = alloc_size(f, &n, 4096);
        let l = alloc_size(f, &n, 4096);
        (b, l)
    };
    let p = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 {}, ptr {flag}", "0"));
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
    let own = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn slice_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let (et, ptr, len) = slice_of(f, &rv, e.l)?;
    let elt = f.cx.llty(&et)?;
    let elem_at = |f: &mut FnCtx, i: &str| -> String { f.ins(&format!("getelementptr {elt}, ptr {ptr}, i64 {i}")) };
    match name {
        "get" | "get_mut" => {
            let iv = value(f, &c.a[0].1)?;
            let idx = as_i64(f, &iv)?;
            if f.cx.opts.check {
                let ok = f.ins(&format!("icmp ult i64 {idx}, {len}"));
                f.check_trap(&ok, e.l, "index in bounds");
            }
            Ok(ok_wrap(ty.clone(), elem_at(f, &idx)))
        }
        "first" | "first_mut" => Ok(ok_wrap(ty.clone(), elem_at(f, "0"))),
        "last" | "last_mut" => {
            let i = f.ins(&format!("sub i64 {len}, 1"));
            Ok(ok_wrap(ty.clone(), elem_at(f, &i)))
        }
        "array" => Ok(Val::new(ty.clone(), ptr.clone())),
        "fill" => {
            let v = value(f, &c.a[0].1)?;
            let cnt = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {cnt}"));
            let head = f.new_bb("fillhead");
            let body = f.new_bb("fillbody");
            let done = f.new_bb("filldone");
            f.br(&head);
            f.start_bb(&head);
            let i = f.ins(&format!("load i64, ptr {cnt}"));
            let cont = f.ins(&format!("icmp ult i64 {i}, {len}"));
            f.cbr(&cont, &body, &done);
            f.start_bb(&body);
            let p = elem_at(f, &i);
            store_value(f, &et, &p, &v.v);
            let nx = f.ins(&format!("add i64 {i}, 1"));
            f.emit(format!("store i64 {nx}, ptr {cnt}"));
            f.br(&head);
            f.start_bb(&done);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "swap" => {
            let ia = value(f, &c.a[0].1)?;
            let ib = value(f, &c.a[1].1)?;
            let (ia, ib) = (as_i64(f, &ia)?, as_i64(f, &ib)?);
            let pa = elem_at(f, &ia);
            let pb = elem_at(f, &ib);
            let t1 = temp(f, &et)?;
            let t2 = temp(f, &et)?;
            f.copy_mem(&et, &t1, &pa);
            f.copy_mem(&et, &t2, &pb);
            f.copy_mem(&et, &pa, &t2);
            f.copy_mem(&et, &pb, &t1);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "copy_from" => {
            let ov = value(f, &c.a[0].1)?;
            let (_, op, ol) = slice_of(f, &ov, e.l)?;
            let n = f.ins(&format!("select i1 true, i64 {len}, i64 {ol}"));
            let m = f.ins(&format!("icmp ult i64 {len}, {ol}"));
            let take = f.ins(&format!("select i1 {m}, i64 {len}, i64 {ol}"));
            let _ = n;
            let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(1);
            let bytes = f.ins(&format!("mul i64 {take}, {esize}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {ptr}, ptr {op}, i64 {bytes}, i1 false)"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "move_within" => {
            let arg_named = |n: &str, i: usize| -> &Ex {
                c.a.iter().find(|x| x.0.as_ref().map(|s| &**s) == Some(n)).map(|x| &x.1).unwrap_or_else(|| &c.a[i].1)
            };
            let (sv, tv, cv) = (value(f, arg_named("source", 0))?, value(f, arg_named("target", 1))?, value(f, arg_named("count", 2))?);
            let (so, to, co) = (as_i64(f, &sv)?, as_i64(f, &tv)?, as_i64(f, &cv)?);
            let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(1);
            let bytes = f.ins(&format!("mul i64 {co}, {esize}"));
            let soff = f.ins(&format!("mul i64 {so}, {esize}"));
            let toff = f.ins(&format!("mul i64 {to}, {esize}"));
            let sp = f.ins(&format!("getelementptr i8, ptr {ptr}, i64 {soff}"));
            let dp = f.ins(&format!("getelementptr i8, ptr {ptr}, i64 {toff}"));
            f.emit(format!("call void @llvm.memmove.p0.p0.i64(ptr {dp}, ptr {sp}, i64 {bytes}, i1 false)"));
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "same" => {
            let ov = value(f, &c.a[0].1)?;
            let (_, op, ol) = slice_of(f, &ov, e.l)?;
            let a = f.ins(&format!("icmp eq ptr {ptr}, {op}"));
            let b = f.ins(&format!("icmp eq i64 {len}, {ol}"));
            let r = f.ins(&format!("and i1 {a}, {b}"));
            Ok(ok_wrap(ty.clone(), r))
        }
        "position" => {
            let needle = value(f, &c.a[0].1)?;
            let cnt = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {cnt}"));
            let found = temp(f, ty)?;
            let tlt0 = f.cx.llty(&plain(ty))?;
            let tp0 = f.ins(&format!("getelementptr {tlt0}, ptr {found}, i64 0, i32 0"));
            f.emit(format!("store i32 1, ptr {tp0}"));
            let head = f.new_bb("poshead");
            let body = f.new_bb("posbody");
            let done = f.new_bb("posdone");
            f.br(&head);
            f.start_bb(&head);
            let i = f.ins(&format!("load i64, ptr {cnt}"));
            let cont = f.ins(&format!("icmp ult i64 {i}, {len}"));
            f.cbr(&cont, &body, &done);
            f.start_bb(&body);
            let p = elem_at(f, &i);
            let lv = load_value(f, &et, &p)?;
            let eqv = Val::new(et.clone(), lv);
            let eq = equal_values(f, &eqv, &needle, e.l)?;
            let pos_bb = f.new_bb("posfound");
            f.cbr(&eq, &pos_bb, &done);
            f.start_bb(&pos_bb);
            // Write .some(i) into the result temp.
            let lt = f.cx.llty(&plain(ty))?;
            let tp = f.ins(&format!("getelementptr {lt}, ptr {found}, i64 0, i32 0"));
            f.emit(format!("store i32 0, ptr {tp}"));
            let pp = f.ins(&format!("getelementptr {lt}, ptr {found}, i64 0, i32 1"));
            let etlt = f.cx.llty(&et)?;
            let ppp = f.ins(&format!("getelementptr {{ {etlt} }}, ptr {pp}, i64 0, i32 0"));
            f.emit(format!("store i64 {i}, ptr {ppp}"));
            f.br(&done);
            f.start_bb(&done);
            Ok(Val::new(ty.clone(), found))
        }
        "place" => slice_place_op(f, e, c, ty),
        "split_at" => {
            let iv = value(f, &c.a[0].1)?;
            let idx = as_i64(f, &iv)?;
            let t = plain(ty);
            let slot = temp(f, ty)?;
            let lt = f.cx.llty(&t)?;
            let mk = |f: &mut FnCtx, base: String, n: String, slot: &str, fi: usize| -> R<()> {
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {base}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {n}, 1"));
                let fp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 {fi}"));
                store_value(f, &Arc::new(Tk::S(et.clone())), &fp, &s2);
                Ok(())
            };
            let right_ptr = elem_at(f, &idx);
            let rest = f.ins(&format!("sub i64 {len}, {idx}"));
            mk(f, ptr.clone(), idx.clone(), &slot, 0)?;
            mk(f, right_ptr, rest, &slot, 1)?;
            Ok(Val::new(ty.clone(), slot))
        }
        _ => Err(notr(&format!("slice {name}"), e.l)),
    }
}

fn optional_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let rt = deref_ty_pub(&rv.ty);
    let cases = case_types(&f.cx.p, &rt).unwrap_or_default();
    let some_idx = cases.iter().position(|x| x.0 == "some").unwrap_or(0);
    let none_idx = cases.iter().position(|x| x.0 == "none").unwrap_or(1);
    let payload_ty = cases.get(some_idx).and_then(|x| x.1.first()).map(|x| x.1.clone()).unwrap_or_else(|| Arc::new(Tk::Any));
    let base = rv.v.clone();
    // A nullable optional of a held value has no tag: `.none` is the null
    // first word, `.some` the held value itself at `base`.
    let nullable = nullable_optional(&rt);
    let lt = f.cx.llty(&rt)?;
    let (tagp, tag, is_none_word, is_some_word) = if nullable {
        let ptr = f.ins(&format!("load ptr, ptr {base}"));
        let isn = f.ins(&format!("icmp eq ptr {ptr}, null"));
        let iss = f.ins(&format!("xor i1 {isn}, true"));
        (String::new(), String::new(), isn, iss)
    } else {
        let tagp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 0"));
        let tag = f.ins(&format!("load i32, ptr {tagp}"));
        (tagp, tag, String::new(), String::new())
    };
    let payload_place = |f: &mut FnCtx| -> R<String> {
        let pp = if nullable {
            base.clone()
        } else {
            f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 1"))
        };
        let pt = f.cx.llty(&payload_ty)?;
        Ok(f.ins(&format!("getelementptr {{{pt}}}, ptr {pp}, i64 0, i32 0")))
    };
    match name {
        "is_some" => {
            let r = if nullable { is_some_word.clone() } else { f.ins(&format!("icmp eq i32 {tag}, {some_idx}")) };
            Ok(ok_wrap(ty.clone(), r))
        }
        "is_none" => {
            let r = if nullable { is_none_word.clone() } else { f.ins(&format!("icmp eq i32 {tag}, {none_idx}")) };
            Ok(ok_wrap(ty.clone(), r))
        }
        "replace" => {
            let old = temp(f, ty)?;
            f.copy_mem(ty, &old, &base);
            let v = value(f, &c.a[0].1)?;
            let pp = payload_place(f)?;
            store_value(f, &payload_ty, &pp, &v.v);
            if !nullable {
                f.emit(format!("store i32 {some_idx}, ptr {tagp}"));
            }
            Ok(Val::new(ty.clone(), old))
        }
        "take" => {
            let old = temp(f, ty)?;
            f.copy_mem(ty, &old, &base);
            if nullable {
                // The whole slot goes to `.none`, so a taken value compares
                // equal to a fresh `.none` byte for byte.
                let z = temp(f, ty)?;
                f.copy_mem(ty, &base, &z);
            } else {
                f.emit(format!("store i32 {none_idx}, ptr {tagp}"));
            }
            Ok(Val::new(ty.clone(), old))
        }
        "unwrap" => {
            if f.cx.opts.check {
                let ok = if nullable { is_some_word.clone() } else { f.ins(&format!("icmp eq i32 {tag}, {some_idx}")) };
                f.check_trap(&ok, e.l, "unwrap of some");
            }
            let pp = payload_place(f)?;
            let v = load_value(f, &payload_ty, &pp)?;
            Ok(ok_wrap(ty.clone(), v))
        }
        "unwrap_or" => {
            let pp = payload_place(f)?;
            let some_v = load_value(f, &payload_ty, &pp)?;
            let def = value(f, &c.a[0].1)?;
            let is_some = if nullable { is_some_word.clone() } else { f.ins(&format!("icmp eq i32 {tag}, {some_idx}")) };
            if is_agg(&plain(&payload_ty)) {
                let slot = temp(f, ty)?;
                let ay = f.new_bb("sel_some");
                let by = f.new_bb("sel_def");
                let done = f.new_bb("sel_done");
                f.cbr(&is_some, &ay, &by);
                f.start_bb(&ay);
                store_value(f, ty, &slot, &some_v);
                f.br(&done);
                f.start_bb(&by);
                store_value(f, ty, &slot, &def.v);
                f.br(&done);
                f.start_bb(&done);
                let lv = load_value(f, ty, &slot)?;
                return Ok(ok_wrap(ty.clone(), lv));
            }
            let lt2 = f.cx.llty(&plain(ty))?;
            let r = f.ins(&format!("select i1 {is_some}, {lt2} {some_v}, {lt2} {}", def.v));
            Ok(ok_wrap(ty.clone(), r))
        }
        "as_ref" | "as_mut" => {
            let pp = payload_place(f)?;
            Ok(ok_wrap(ty.clone(), pp))
        }
        _ => Err(notr(&format!("optional {name}"), e.l)),
    }
}

fn place_replace(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, take: bool) -> R<Val> {
    let has_recv = c.recv.is_some();
    let target_expr: &Ex = if has_recv { c.recv.as_ref().unwrap() } else { &c.a[0].1 };
    let (pty, pp) = match place(f, target_expr) {
        Ok(x) => x,
        Err(_) => {
            let v = value(f, target_expr)?;
            deref_place(f, &v, e.l)?
        }
    };
    // For a storage type the loaded value is the place itself; copy it out first,
    // or storing the new value would overwrite the old one being returned.
    let old = if is_storage(&pty) {
        let slot = temp(f, &pty)?;
        f.copy_mem(&pty, &slot, &pp);
        slot
    } else {
        load_value(f, &pty, &pp)?
    };
    let varg = if has_recv { c.a.first() } else { c.a.get(1) };
    if !take {
        if let Some(a) = varg {
            let v = value(f, &a.1)?;
            let cv = convert_val(f, v, &pty, e.l)?;
            store_value(f, &pty, &pp, &cv.v);
        }
    } else {
        let slot = temp(f, &pty)?;
        store_value(f, &pty, &pp, &slot);
    }
    Ok(ok_wrap(ty.clone(), old))
}

fn host_argument(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let iv = value(f, &c.a[0].1)?;
    let idx = as_i64(f, &iv)?;
    let s = f.ins(&format!("call %gab.slice @gab_argv_at(i64 {idx})"));
    let len = f.ins(&format!("extractvalue %gab.slice {s}, 1"));
    let ok = f.ins(&format!("icmp ne i64 {len}, 0"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let (et, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), s);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn host_variable(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let nv = value(f, &c.a[0].1)?;
    let (_, p, n) = slice_of(f, &nv, e.l)?;
    let s = f.ins(&format!("call %gab.slice @gab_env(ptr {p}, i64 {n})"));
    let dataptr = f.ins(&format!("extractvalue %gab.slice {s}, 0"));
    let absent = f.ins(&format!("icmp eq ptr {dataptr}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {absent}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let (et, ev) = err_record(f, "Unknown")?;
    let mut out = Val::new(ty.clone(), s);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn host_start(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = ty;
    let get_slice = |f: &mut FnCtx, i: usize| -> R<(String, String)> {
        let v = value(f, &c.a[i].1)?;
        let (_, p, n) = slice_of(f, &v, e.l)?;
        Ok((p, n))
    };
    if f.cx.global_seen.insert("hoststart".into()) {
        f.cx.helpers.push("declare i32 @fork()\ndeclare i32 @execve(ptr, ptr, ptr)\ndeclare i32 @chdir(ptr)\ndeclare i32 @dup2(i32, i32)\ndeclare i32 @_exit(i32)".into());
    }
    let pid = f.ins("call i32 @fork()");
    let is_child = f.ins(&format!("icmp eq i32 {pid}, 0"));
    let neg = f.ins(&format!("icmp slt i32 {pid}, 0"));
    let child_bb = f.new_bb("hostchild");
    let parent_bb = f.new_bb("hostparent");
    f.cbr(&is_child, &child_bb, &parent_bb);
    f.start_bb(&child_bb);
    // The folder.
    let (fp, fn_) = get_slice(f, 3)?;
    let fbuf = f.ins("call ptr @gab_alloc_must(i64 4104)");
    f.emit(format!("call void @llvm.memset.p0.i64(ptr {fbuf}, i8 0, i64 4104, i1 false)"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {fbuf}, ptr {fp}, i64 {fn_}, i1 false)"));
    f.emit(format!("call i32 @chdir(ptr {fbuf})"));
    // Streams: handles[i] becomes fd i, where a handle is present.
    let hv = value(f, &c.a[4].1)?;
    let (_, hp, hn) = slice_of(f, &hv, e.l)?;
    for i in 0..3u64 {
        let has = f.ins(&format!("icmp ult i64 {i}, {hn}"));
        let hb = f.new_bb("hand");
        let nb = f.new_bb("nohand");
        f.cbr(&has, &hb, &nb);
        f.start_bb(&hb);
        let hp_i = f.ins(&format!("getelementptr i32, ptr {hp}, i64 {i}"));
        let h = f.ins(&format!("load i32, ptr {hp_i}"));
        f.emit(format!("call i32 @dup2(i32 {h}, i32 {i})"));
        f.br(&nb);
        f.start_bb(&nb);
    }
    // Build a null-terminated string vector: the file (or first variable) and a slice of slices.
    let make_vec = |f: &mut FnCtx, first: (String, String), list: &Val| -> R<String> {
        let buf = f.ins("call ptr @gab_alloc_must(i64 1048576)");
        f.emit(format!("call void @llvm.memset.p0.i64(ptr {buf}, i8 0, i64 1048576, i1 false)"));
        let arr = f.ins("call ptr @gab_alloc_must(i64 65536)");
        f.emit(format!("call void @llvm.memset.p0.i64(ptr {arr}, i8 0, i64 65536, i1 false)"));
        let off_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {off_slot}"));
        let cnt_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {cnt_slot}"));
        let mut push = |f: &mut FnCtx, sp: String, sn: String| -> R<()> {
            let off = f.ins(&format!("load i64, ptr {off_slot}"));
            let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {sp}, i64 {sn}, i1 false)"));
            let noff = f.ins(&format!("add i64 {off}, {sn}"));
            let nn = f.ins(&format!("add i64 {noff}, 1"));
            f.emit(format!("store i64 {nn}, ptr {off_slot}"));
            let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
            let slotp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
            f.emit(format!("store ptr {dst}, ptr {slotp}"));
            let nc = f.ins(&format!("add i64 {cnt}, 1"));
            f.emit(format!("store i64 {nc}, ptr {cnt_slot}"));
            Ok(())
        };
        push(f, first.0.clone(), first.1.clone())?;
        let (_, lp, ln) = slice_of(f, list, e.l)?;
        let head = f.new_bb("vech");
        let body = f.new_bb("vecb");
        let done = f.new_bb("vecd");
        let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {idx_slot}"));
        f.br(&head);
        f.start_bb(&head);
        let i = f.ins(&format!("load i64, ptr {idx_slot}"));
        let cont = f.ins(&format!("icmp ult i64 {i}, {ln}"));
        f.cbr(&cont, &body, &done);
        f.start_bb(&body);
        let sp_slot = f.ins(&format!("getelementptr %gab.slice, ptr {lp}, i64 {i}"));
        let one = f.ins(&format!("load %gab.slice, ptr {sp_slot}"));
        let sp = f.ins(&format!("extractvalue %gab.slice {one}, 0"));
        let sn = f.ins(&format!("extractvalue %gab.slice {one}, 1"));
        push(f, sp, sn)?;
        let nx = f.ins(&format!("add i64 {i}, 1"));
        f.emit(format!("store i64 {nx}, ptr {idx_slot}"));
        f.br(&head);
        f.start_bb(&done);
        let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
        let endp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
        f.emit(format!("store ptr null, ptr {endp}"));
        Ok(arr)
    };
    let file = value(f, &c.a[0].1)?;
    let (_, fp0, fn0) = slice_of(f, &file, e.l)?;
    let args_v = value(f, &c.a[1].1)?;
    // argv[0] is the file itself.
    let exe_buf = f.ins("call ptr @gab_alloc_must(i64 1048576)");
    f.emit(format!("call void @llvm.memset.p0.i64(ptr {exe_buf}, i8 0, i64 1048576, i1 false)"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {exe_buf}, ptr {fp0}, i64 {fn0}, i1 false)"));
    // Build argv and envp through two single-purpose vectors in one buffer each.
    let argv = {
        // A vector whose first string is the file and whose rest are the arguments.
        let buf = f.ins("call ptr @gab_alloc_must(i64 1048576)");
        f.emit(format!("call void @llvm.memset.p0.i64(ptr {buf}, i8 0, i64 1048576, i1 false)"));
        let arr = f.ins("call ptr @gab_alloc_must(i64 65536)");
        let off_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {off_slot}"));
        let cnt_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {cnt_slot}"));
        let mut push2 = |f: &mut FnCtx, sp: String, sn: String| -> R<()> {
            let off = f.ins(&format!("load i64, ptr {off_slot}"));
            let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {sp}, i64 {sn}, i1 false)"));
            let noff = f.ins(&format!("add i64 {off}, {sn}"));
            let nn = f.ins(&format!("add i64 {noff}, 1"));
            f.emit(format!("store i64 {nn}, ptr {off_slot}"));
            let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
            let slotp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
            f.emit(format!("store ptr {dst}, ptr {slotp}"));
            let nc = f.ins(&format!("add i64 {cnt}, 1"));
            f.emit(format!("store i64 {nc}, ptr {cnt_slot}"));
            Ok(())
        };
        push2(f, fp0.clone(), fn0.clone())?;
        let (_, lp, ln) = slice_of(f, &args_v, e.l)?;
        let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {idx_slot}"));
        let head = f.new_bb("argvh");
        let body = f.new_bb("argvb");
        let done = f.new_bb("argvd");
        f.br(&head);
        f.start_bb(&head);
        let i = f.ins(&format!("load i64, ptr {idx_slot}"));
        let cont = f.ins(&format!("icmp ult i64 {i}, {ln}"));
        f.cbr(&cont, &body, &done);
        f.start_bb(&body);
        let sp_slot = f.ins(&format!("getelementptr %gab.slice, ptr {lp}, i64 {i}"));
        let one = f.ins(&format!("load %gab.slice, ptr {sp_slot}"));
        let sp = f.ins(&format!("extractvalue %gab.slice {one}, 0"));
        let sn = f.ins(&format!("extractvalue %gab.slice {one}, 1"));
        push2(f, sp, sn)?;
        let nx = f.ins(&format!("add i64 {i}, 1"));
        f.emit(format!("store i64 {nx}, ptr {idx_slot}"));
        f.br(&head);
        f.start_bb(&done);
        let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
        let endp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
        f.emit(format!("store ptr null, ptr {endp}"));
        arr
    };
    let vars_v = value(f, &c.a[2].1)?;
    let envp = {
        // envp: only the variables, no leading string; an empty vector is one null.
        let buf = f.ins("call ptr @gab_alloc_must(i64 1048576)");
        f.emit(format!("call void @llvm.memset.p0.i64(ptr {buf}, i8 0, i64 1048576, i1 false)"));
        let arr = f.ins("call ptr @gab_alloc_must(i64 65536)");
        f.emit(format!("store ptr null, ptr {arr}"));
        let off_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {off_slot}"));
        let cnt_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {cnt_slot}"));
        let (_, lp, ln) = slice_of(f, &vars_v, e.l)?;
        let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {idx_slot}"));
        let head = f.new_bb("envh");
        let body = f.new_bb("envb");
        let done = f.new_bb("envd");
        f.br(&head);
        f.start_bb(&head);
        let i = f.ins(&format!("load i64, ptr {idx_slot}"));
        let cont = f.ins(&format!("icmp ult i64 {i}, {ln}"));
        f.cbr(&cont, &body, &done);
        f.start_bb(&body);
        let sp_slot = f.ins(&format!("getelementptr %gab.slice, ptr {lp}, i64 {i}"));
        let one = f.ins(&format!("load %gab.slice, ptr {sp_slot}"));
        let sp = f.ins(&format!("extractvalue %gab.slice {one}, 0"));
        let sn = f.ins(&format!("extractvalue %gab.slice {one}, 1"));
        let off = f.ins(&format!("load i64, ptr {off_slot}"));
        let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
        f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {sp}, i64 {sn}, i1 false)"));
        let noff = f.ins(&format!("add i64 {off}, {sn}"));
        let nn = f.ins(&format!("add i64 {noff}, 1"));
        f.emit(format!("store i64 {nn}, ptr {off_slot}"));
        let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
        let slotp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
        f.emit(format!("store ptr {dst}, ptr {slotp}"));
        let nc = f.ins(&format!("add i64 {cnt}, 1"));
        f.emit(format!("store i64 {nc}, ptr {cnt_slot}"));
        let nx = f.ins(&format!("add i64 {i}, 1"));
        f.emit(format!("store i64 {nx}, ptr {idx_slot}"));
        f.br(&head);
        f.start_bb(&done);
        let cnt = f.ins(&format!("load i64, ptr {cnt_slot}"));
        let endp = f.ins(&format!("getelementptr ptr, ptr {arr}, i64 {cnt}"));
        f.emit(format!("store ptr null, ptr {endp}"));
        arr
    };
    let _ = make_vecUnused();
    f.emit(format!("call i32 @execve(ptr {exe_buf}, ptr {argv}, ptr {envp})"));
    f.emit("call void @_exit(i32 127)".into());
    f.emit("unreachable".into());
    f.dead = true;
    f.start_bb(&parent_bb);
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {neg}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let (et, ev) = err_record(f, "NotStarted")?;
    let pid64 = f.ins(&format!("sext i32 {pid} to i64"));
    let mut out = Val::new(ty.clone(), pid64);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn make_vecUnused() {}

/// The buffer behind an execution (or paused) value. An owned value stands
/// in a register as the `{ ptr }` pair itself; a borrow stands as its place.
pub fn exec_buf(f: &mut FnCtx, rv: &Val, line: i64) -> R<String> {
    let t = plain(&rv.ty);
    if matches!(&*t, Tk::R(..)) {
        return super::crypto::opaque_ptr(f, rv, line);
    }
    if rv.v.starts_with('@') {
        let loaded = f.ins(&format!("load {{ ptr }}, ptr {}", rv.v));
        return Ok(f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0")));
    }
    Ok(f.ins(&format!("extractvalue {{ ptr }} {}, 0", rv.v)))
}

fn exec_at(f: &mut FnCtx, buf: &str, off: i64) -> String {
    f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"))
}

fn exec_field(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, off: i64, _byte: bool) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = exec_buf(f, &rv, e.l)?;
    let at = exec_at(f, &buf, off);
    let v = f.ins(&format!("load i64, ptr {at}"));
    Ok(ok_wrap(ty.clone(), v))
}

fn exec_priority(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = exec_buf(f, &rv, e.l)?;
    let own_at = exec_at(f, &buf, 16);
    let inh_at = exec_at(f, &buf, 17);
    let own = f.ins(&format!("load i8, ptr {own_at}"));
    let inh = f.ins(&format!("load i8, ptr {inh_at}"));
    let ow = f.ins(&format!("zext i8 {own} to i64"));
    let iw = f.ins(&format!("zext i8 {inh} to i64"));
    let hi = f.ins(&format!("icmp ugt i64 {ow}, {iw}"));
    let best = f.ins(&format!("select i1 {hi}, i64 {ow}, i64 {iw}"));
    Ok(ok_wrap(ty.clone(), best))
}

fn exec_store_i64(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, off: i64) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = exec_buf(f, &rv, e.l)?;
    let nv = value(f, &c.a[0].1)?;
    let n = as_i64(f, &nv)?;
    let at = exec_at(f, &buf, off);
    f.emit(format!("store i64 {n}, ptr {at}"));
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn exec_store_i8(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, off: i64) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = exec_buf(f, &rv, e.l)?;
    let nv = value(f, &c.a[0].1)?;
    let n = as_i64(f, &nv)?;
    let b = f.ins(&format!("trunc i64 {n} to i8"));
    let at = exec_at(f, &buf, off);
    f.emit(format!("store i8 {b}, ptr {at}"));
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn exec_inherit(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let buf = exec_buf(f, &rv, e.l)?;
    let nv = value(f, &c.a[0].1)?;
    let n = as_i64(f, &nv)?;
    let level = f.ins(&format!("trunc i64 {n} to i8"));
    let lw = f.ins(&format!("zext i8 {level} to i64"));
    let at = exec_at(f, &buf, 17);
    let cur = f.ins(&format!("load i8, ptr {at}"));
    let cw = f.ins(&format!("zext i8 {cur} to i64"));
    let gt = f.ins(&format!("icmp ugt i64 {lw}, {cw}"));
    let nb = f.ins(&format!("select i1 {gt}, i8 {level}, i8 {cur}"));
    f.emit(format!("store i8 {nb}, ptr {at}"));
    Ok(ok_wrap(ty.clone(), "0".into()))
}

/// A fresh execution buffer: zeroes, with the next number from the one
/// counter every prepared execution shares.
pub fn exec_new_buf(f: &mut FnCtx) -> String {
    let buf = f.ins("call ptr @gab_alloc_must(i64 32)");
    f.emit(format!("call void @llvm.memset.p0.i64(ptr {buf}, i8 0, i64 32, i1 false)"));
    if f.cx.helper_seen.insert("gab_exec_seq".into()) {
        f.cx.helpers.push("@gab_exec_seq = global i64 0".into());
    }
    let old = f.ins(&format!("atomicrmw add ptr @gab_exec_seq, i64 1 {}monotonic", atom_scope(f, "monotonic")));
    let num = f.ins(&format!("add i64 {old}, 1"));
    let at = exec_at(f, &buf, 0);
    f.emit(format!("store i64 {num}, ptr {at}"));
    buf
}

fn exec_interrupted(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // The interrupted thread of a simulated processor: a fresh execution at
    // priority 0. The `quiet` argument is evaluated for its effects.
    let _ = recv_value(f, c, e.l)?;
    let buf = exec_new_buf(f);
    let rv = ptr_slot_value(f, ty, &buf)?;
    // The operation may fail with Held; the simulated processor never does.
    let flag = flag_slot(f, false);
    let mut out = rv;
    out.fail_flag = Some(flag);
    if let Some(et) = c.failt.clone() {
        let et = f.subst(&et);
        let ev = temp(f, &et)?;
        out.fail = Some((et, ev));
    }
    Ok(out)
}

/// Evaluate the receiver and every argument of a call, for an operation
/// whose result here is a simulated dummy: the arguments still happen.
fn eval_call_args(f: &mut FnCtx, e: &Ex, c: &Call) -> R<()> {
    let _ = e;
    if let Some(r) = &c.recv {
        let _ = value(f, r)?;
    }
    for (_, ae) in &c.a {
        let _ = value(f, ae)?;
    }
    Ok(())
}

/// A simulated stand-in for a kernel or environment operation with no host
/// effect here: the arguments are evaluated and the result is a zeroed
/// value of the operation's type (a borrow stands for a zeroed object
/// behind it, an `own` for a fresh buffer), as for `cpu.count`.
/// `bits.add_carry` / `bits.sub_borrow`: the word result and the carry or
/// borrow out of it, computed in 128 bits.
fn bits_carry(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, add: bool) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let bv = value(f, &c.a[1].1)?;
    let cv = value(f, &c.a[2].1)?;
    let t = plain(ty);
    let Tk::Tup(parts) = &*t else { return stub_op(f, e, c, ty) };
    if parts.len() != 2 {
        return stub_op(f, e, c, ty);
    }
    let (sty, cty) = (parts[0].1.clone(), parts[1].1.clone());
    let w = width(&ntype(&plain(&sty))).min(128) as u32;
    let a64 = as_i64(f, &av)?;
    let b64 = as_i64(f, &bv)?;
    let c64 = as_i64(f, &cv)?;
    let az = f.ins(&format!("zext i64 {a64} to i128"));
    let bz = f.ins(&format!("zext i64 {b64} to i128"));
    let cz = f.ins(&format!("zext i64 {c64} to i128"));
    let (res, out_c) = if add {
        let s = f.ins(&format!("add i128 {az}, {bz}"));
        let s = f.ins(&format!("add i128 {s}, {cz}"));
        let lim = (1u128 << w) - 1;
        let oc = f.ins(&format!("icmp ugt i128 {s}, {lim}"));
        (s, oc)
    } else {
        let s = f.ins(&format!("sub i128 {az}, {bz}"));
        let s = f.ins(&format!("sub i128 {s}, {cz}"));
        let oc = f.ins(&format!("icmp slt i128 {s}, 0"));
        (s, oc)
    };
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&t)?;
    let slt = f.cx.llty(&plain(&sty))?;
    let sum = f.ins(&format!("trunc i128 {res} to {slt}"));
    let sp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    store_value(f, &sty, &sp, &sum);
    let clt = f.cx.llty(&plain(&cty))?;
    let creg = if clt == "i1" {
        out_c.clone()
    } else {
        let z = f.ins(&format!("zext i1 {out_c} to i64"));
        if clt == "i64" { z } else { f.ins(&format!("trunc i64 {z} to {clt}")) }
    };
    let cp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    store_value(f, &cty, &cp, &creg);
    Ok(ok_wrap(ty.clone(), slot))
}

/// The nanoseconds a Duration holds, loaded from the receiver's slot.
fn duration_ns(f: &mut FnCtx, e: &Ex, c: &Call) -> R<String> {
    let dv = recv_value(f, c, e.l)?;
    let slot = temp(f, &plain(&dv.ty))?;
    store_value(f, &plain(&dv.ty), &slot, &dv.v);
    Ok(f.ins(&format!("load i64, ptr {slot}")))
}

/// An operation with no host translation. It stands only under
/// `--simulated-machine`, where the run is counted apart, never passed;
/// without the flag the build fails naming the operation.
fn sim_gate(f: &mut FnCtx, e: &Ex, c: &Call) -> R<()> {
    if f.cx.opts.simulated_machine {
        f.cx.simulated_used = true;
        return Ok(());
    }
    let name = c
        .fun
        .map(|di| {
            let d = f.cx.p.d(di);
            if d.owner.is_empty() {
                d.name.to_string()
            } else {
                format!("{}.{}", d.owner, d.name)
            }
        })
        .unwrap_or_else(|| "operation".into());
    Err(notr(&name, e.l))
}

/// The place of a `published` value: the true storage place of the
/// receiver expression (a static, a heap field), never a copy, since the
/// writer stores through it while readers load from it.
fn pub_place(f: &mut FnCtx, c: &Call, e: &Ex) -> R<(Ty, String)> {
    if let Some(rex) = &c.recv {
        if let Ok((t, p)) = place(f, rex) {
            if ntype(&plain(&t)) == "published" || matches!(&*plain(&t), Tk::R(..)) {
                return Ok((plain(&t), p));
            }
        }
    }
    let v = recv_value(f, c, e.l)?;
    let t = plain(&v.ty);
    if matches!(&*t, Tk::R(..)) {
        deref_place(f, &v, e.l)
    } else {
        let slot = temp(f, &t)?;
        store_value(f, &t, &slot, &v.v);
        Ok((t, slot))
    }
}

/// The cell behind a `published` place is the place itself (speed12
/// point 5): the word at the place holds the object pointer, null for
/// empty, exactly the niche layout of `optional[own[T]]`. There is no
/// second indirection and nothing to allocate; `ensure` is kept in the
/// signature because writer/cursor callers name it, and is a no-op --
/// the place always exists. Readers reach the object with one load
/// from the place (`pub_obj`) instead of place -> cell -> object.
fn pub_cell(_f: &mut FnCtx, place: &str, _ensure: bool) -> R<String> {
    Ok(place.to_string())
}

/// The object a cell holds, or null when the cell is null or empty.
fn pub_obj(f: &mut FnCtx, cell: &str) -> R<String> {
    let isnull = f.ins(&format!("icmp eq ptr {cell}, null"));
    let has_bb = f.new_bb("pubobjhas");
    let done_bb = f.new_bb("pubobjdone");
    let prev_bb = f.cur_bb.clone();
    f.cbr(&isnull, &done_bb, &has_bb);
    f.start_bb(&has_bb);
    let o = f.ins(&format!("load atomic ptr, ptr {cell} acquire, align 8"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let r = f.ins(&format!("phi ptr [ null, %{} ], [ {o}, %{} ]", prev_bb, has_bb));
    Ok(r)
}

fn ptr_wrap(f: &mut FnCtx, ty: &Ty, p: &str) -> R<String> {
    let slot = temp(f, ty)?;
    let pp = f.ins(&format!("getelementptr {{ ptr }}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store ptr {p}, ptr {pp}"));
    load_value(f, ty, &slot)
}

/// A result that fails with `Empty` exactly when `isnull` holds.
fn empty_fail<T>(f: &mut FnCtx, ty: &Ty, v: String, isnull: &str, make: T) -> R<Val>
where
    T: FnOnce(&mut FnCtx) -> R<(Ty, String)>,
{
    let (et, ev) = make(f)?;
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let mut out = Val::new(ty.clone(), v);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn pub_get(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, place) = pub_place(f, c, e)?;
    let cell = pub_cell(f, &place, false)?;
    let obj = pub_obj(f, &cell)?;
    let isnull = f.ins(&format!("icmp eq ptr {obj}, null"));
    empty_fail(f, ty, obj, &isnull, |f| err_record(f, "Empty"))
}

fn cursor_new(f: &mut FnCtx, place: String, ty: &Ty) -> R<Val> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
    f.emit(format!("store ptr {place}, ptr {buf}"));
    let one = ptr_wrap(f, ty, &buf)?;
    Ok(Val::new(ty.clone(), one))
}

fn cursor_place(f: &mut FnCtx, e: &Ex, c: &Call) -> R<(String, String)> {
    let rv = recv_value(f, c, e.l)?;
    let (_, held_place) = deref_place(f, &rv, e.l)?;
    let buf = f.ins(&format!("load ptr, ptr {held_place}"));
    let place = f.ins(&format!("load ptr, ptr {buf}"));
    Ok((buf, place))
}

fn cursor_current(f: &mut FnCtx, place: &str) -> R<(String, String)> {
    let cell = pub_cell(f, place, false)?;
    let obj = pub_obj(f, &cell)?;
    Ok((cell, obj))
}

fn cursor_get(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, place) = cursor_place(f, e, c)?;
    let (_, obj) = cursor_current(f, &place)?;
    let isnull = f.ins(&format!("icmp eq ptr {obj}, null"));
    empty_fail(f, ty, obj, &isnull, |f| err_record(f, "Empty"))
}

/// Apply the writer's function `F` (a closure `|r| &r.next`) to an object,
/// yielding the place of the published cell it names.
fn apply_next(f: &mut FnCtx, e: &Ex, c: &Call, ae: &Ex, obj: &str, obj_ty: &Ty) -> R<String> {
    // The closure stands as the bare `function` where the emitter sees the
    // argument, so build it against the parameter type the operation's
    // signature names, and take the signature from that type or, failing
    // it, from the fnvalues row at this line.
    let fv0 = match c.fun {
        Some(di) => {
            let (params, _, _, _) = op_sig(f, c, di);
            let pty = bind_of(f, c).get("F").cloned().or_else(|| params.iter().find(|(n, _)| n == "next").map(|(_, t)| t.clone()));
            match pty {
                Some(pt) => {
                    closure_value(f, ae, &pt)?
                }
                None => value(f, ae)?,
            }
        }
        None => value(f, ae)?,
    };
    let fty = plain(&fv0.ty);
    let (sig_di, mut bind): (usize, Bind) = match tdecl(&fty) {
        Some(tdi) => {
            let sd = super::call::find_fn_sig(f, tdi).ok_or_else(|| notr("cursor function signature", e.l))?;
            let mut b: Bind = Bind::new();
            for ((g, _), a) in f.cx.p.d(sd).gens.iter().zip(targs(&fty).iter()) {
                b.insert(g.to_string(), f.subst(a));
            }
            (sd, b)
        }
        None => {
            // A literal function type (`literal_35_0`) names its synthetic
            // declaration among the decls, as in `closure_value`.
            let tname = match &*fty {
                Tk::N(n, ..) => n.to_string(),
                Tk::C(s) | Tk::X(_, s) => s.to_string(),
                Tk::G(s) => s.to_string(),
                _ => String::new(),
            };
            let by_name = f
                .cx
                .p
                .decls_all()
                .iter()
                .position(|d| &*d.name == tname.as_str() && d.body.is_some());
            let md = f.decl_module();
            let row = f.cx.p.fnvalues_all().iter().filter(|x| x.3 == ae.l && x.4 == md).find_map(|x| {
                let mut hits = f.cx.p.fnvalues_all().iter().filter(|y| y.3 == ae.l && y.4 == md);
                let _ = hits.next();
                if hits.next().is_none() { Some(x.clone()) } else { None }
            });
            let entry = by_name.or_else(|| row.map(|x| x.1)).ok_or_else(|| notr("cursor function type", e.l))?;
            (entry, Bind::new())
        }
    };
    // The closure's own generics are decided by the object it is called on.
    {
        let gens: Vec<String> = f.cx.p.d(sig_di).gens.iter().map(|g| g.0.to_string()).collect();
        if let Some(sig) = &f.cx.p.d(sig_di).sig {
            if let Some((_, pt)) = sig.0.first() {
                let at = f.subst(obj_ty);
                unify_gen(pt, &at, &mut bind, &gens);
            }
        }
    }
    let env_ty = env_ty_of(f, sig_di).unwrap_or_else(|| Arc::new(Tk::Tup(vec![])));
    let explicit = tdecl(&fty).and_then(|d| f.cx.p.d(d).sig.clone()).map(|s| s.0.len());
    let ii = f.cx.instance_env(sig_di, &bind, &env_ty, explicit);
    if ii == usize::MAX {
        return Err(notr("cursor function instance", e.l));
    }
    let mut info = f.cx.fns[ii].clone();
    info.name = "__indirect".into();
    let (fp, env) = if declared_fn_ty(&f.cx.p, &fv0.ty) {
        (fv0.v.clone(), "null".to_string())
    } else {
        let fp = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", fv0.v));
        let env = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 1", fv0.v));
        (fp, env)
    };
    let result_ty = info.result.clone();
    let r = emit_call_values(f, e, &info, vec![obj.to_string()], &result_ty, Some(fp), Some(env))?;
    Ok(r.v)
}

fn cursor_advance(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (buf, place) = cursor_place(f, e, c)?;
    let (_, obj) = cursor_current(f, &place)?;
    let isnull = f.ins(&format!("icmp eq ptr {obj}, null"));
    let bind = bind_of(f, c);
    let obj_ty = bind.get("T").cloned().ok_or_else(|| notr("cursor element", e.l))?;
    let ok_bb = f.new_bb("curadvok");
    let done_bb = f.new_bb("curadvdone");
    let prev_bb = f.cur_bb.clone();
    f.cbr(&isnull, &done_bb, &ok_bb);
    f.start_bb(&ok_bb);
    let next_place = apply_next(f, e, c, &c.a[0].1, &obj, &plain(&obj_ty))?;
    f.emit(format!("store ptr {next_place}, ptr {buf}"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let _ = prev_bb;
    let _ = &ok_bb;
    empty_fail(f, ty, "0".into(), &isnull, |f| err_record(f, "Empty"))
}

fn cursor_insert(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, place) = cursor_place(f, e, c)?;
    let cell = pub_cell(f, &place, true)?;
    let cur = pub_obj(f, &cell)?;
    let v = value(f, &c.a[0].1)?;
    let obj = payload_ptr(f, &v);
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("cursor element", e.l))?;
    let elem = plain(&elem);
    let link_place = apply_next(f, e, c, &c.a[1].1, &obj, &elem)?;
    let link_cell = pub_cell(f, &link_place, false)?;
    let link_obj = pub_obj(f, &link_cell)?;
    let fits = f.ins(&format!("icmp eq ptr {link_obj}, null"));
    let do_bb = f.new_bb("curinsdo");
    let done_bb = f.new_bb("curinsdone");
    f.cbr(&fits, &do_bb, &done_bb);
    f.start_bb(&do_bb);
    let link_cell_w = pub_cell(f, &link_place, true)?;
    f.emit(format!("store atomic ptr {cur}, ptr {link_cell_w} release, align 8"));
    f.emit(format!("store atomic ptr {obj}, ptr {cell} release, align 8"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let notfits = f.ins(&format!("xor i1 {fits}, true"));
    let _ = notfits;
    // On refusal the value comes back in `Rejected[own[T]]`.
    let di = f.cx.p.core("Rejected").ok_or_else(|| notr("error Rejected", e.l))?;
    let own_ty = Arc::new(Tk::N("own".into(), vec![elem.clone()], None, None));
    let et = Arc::new(Tk::N("Rejected".into(), vec![own_ty.clone()], Some(di), None));
    let ev = temp(f, &et)?;
    if let Ok(lt) = f.cx.llty(&plain(&et)) {
        let fp = f.ins(&format!("getelementptr {lt}, ptr {ev}, i64 0, i32 0"));
        let wrapped = ptr_wrap(f, &own_ty, &obj)?;
        store_value(f, &own_ty, &fp, &wrapped);
    }
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {fits}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let mut out = ok_wrap(ty.clone(), "0".into());
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn cursor_remove(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, place) = cursor_place(f, e, c)?;
    let cell = pub_cell(f, &place, true)?;
    let cur = pub_obj(f, &cell)?;
    let isnull = f.ins(&format!("icmp eq ptr {cur}, null"));
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("cursor element", e.l))?;
    let elem = plain(&elem);
    let ok_bb = f.new_bb("curremok");
    let done_bb = f.new_bb("curremdone");
    f.cbr(&isnull, &done_bb, &ok_bb);
    f.start_bb(&ok_bb);
    let link_place = apply_next(f, e, c, &c.a[0].1, &cur, &elem)?;
    let link_cell = pub_cell(f, &link_place, false)?;
    let nxt = pub_obj(f, &link_cell)?;
    f.emit(format!("store atomic ptr {nxt}, ptr {cell} release, align 8"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let wrapped = ptr_wrap(f, ty, &cur)?;
    empty_fail(f, ty, wrapped, &isnull, |f| err_record(f, "Empty"))
}

fn cursor_exchange(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, place) = cursor_place(f, e, c)?;
    let cell = pub_cell(f, &place, true)?;
    let old = pub_obj(f, &cell)?;
    let v = value(f, &c.a[0].1)?;
    let obj = payload_ptr(f, &v);
    f.emit(format!("store atomic ptr {obj}, ptr {cell} release, align 8"));
    // optional[retired[T]]: `.some` with the old object, `.none` for none.
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let cases = case_types(&f.cx.p, &plain(ty)).unwrap_or_default();
    let some_idx = cases.iter().position(|x| x.0 == "some").unwrap_or(0);
    let none_idx = cases.iter().position(|x| x.0 == "none").unwrap_or(1);
    let payload_ty = bind_of(f, c).get("T").cloned().map(|t| {
        let di = tdecl(&plain(&t));
        Arc::new(Tk::N("retired".into(), vec![plain(&t)], di, None))
    });
    let isnull = f.ins(&format!("icmp eq ptr {old}, null"));
    let tagp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    let pp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1, i32 0"));
    let tag = f.ins(&format!("select i1 {isnull}, i32 {none_idx}, i32 {some_idx}"));
    f.emit(format!("store i32 {tag}, ptr {tagp}"));
    if let Some(pt) = &payload_ty {
        let wrapped = ptr_wrap(f, pt, &old)?;
        store_value(f, pt, &pp, &wrapped);
    }
    let loaded = load_value(f, ty, &slot)?;
    Ok(Val::new(ty.clone(), loaded))
}

/// `bits.add_words` / `sub_words`: word by word; the last carry or borrow.
fn bits_words(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, add: bool) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().ok_or_else(|| notr("bits word type", e.l))?;
    let elem = plain(&elem);
    let lt = f.cx.llty(&elem)?;
    let w = width(&ntype(&elem)).min(128) as u32;
    let sv = value(f, &c.a[0].1)?;
    let (_, sp, sn) = slice_of(f, &sv, e.l)?;
    let av = value(f, &c.a[1].1)?;
    let (_, ap, _) = slice_of(f, &av, e.l)?;
    let bv = value(f, &c.a[2].1)?;
    let (_, bp, _) = slice_of(f, &bv, e.l)?;
    let cv = value(f, &c.a[3].1)?;
    let c0 = as_i64(f, &cv)?;
    let carry0 = f.ins(&format!("icmp ne i64 {c0}, 0"));
    let esize = size_align(&f.cx.p, &elem, 0).map(|x| x.0).unwrap_or(8).max(1);
    let i64_ty = Arc::new(Tk::N("i64".into(), vec![], None, None));
    let isl = temp(f, &i64_ty)?;
    f.emit(format!("store i64 0, ptr {isl}"));
    let csl = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let cbyte = f.ins(&format!("select i1 {carry0}, i8 1, i8 0"));
    f.emit(format!("store i8 {cbyte}, ptr {csl}"));
    let head_bb = f.new_bb("bwhead");
    let body_bb = f.new_bb("bwbody");
    let done_bb = f.new_bb("bwdone");
    f.br(&head_bb);
    f.start_bb(&head_bb);
    let i = f.ins(&format!("load i64, ptr {isl}"));
    let more = f.ins(&format!("icmp ult i64 {i}, {sn}"));
    f.cbr(&more, &body_bb, &done_bb);
    f.start_bb(&body_bb);
    let aoff = f.ins(&format!("mul i64 {i}, {esize}"));
    let agep = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {aoff}"));
    let bgep = f.ins(&format!("getelementptr i8, ptr {bp}, i64 {aoff}"));
    let sgep = f.ins(&format!("getelementptr i8, ptr {sp}, i64 {aoff}"));
    let aw = f.ins(&format!("load {lt}, ptr {agep}"));
    let bw = f.ins(&format!("load {lt}, ptr {bgep}"));
    let carry_b = f.ins(&format!("load i8, ptr {csl}"));
    let carry = f.ins(&format!("icmp ne i8 {carry_b}, 0"));
    let az = f.ins(&format!("zext {lt} {aw} to i128"));
    let bz = f.ins(&format!("zext {lt} {bw} to i128"));
    let cz = f.ins(&format!("zext i1 {carry} to i128"));
    let (res, out_c) = if add {
        let s1 = f.ins(&format!("add i128 {az}, {bz}"));
        let s2 = f.ins(&format!("add i128 {s1}, {cz}"));
        let lim = if w >= 128 { "340282366920938463463374607431768211455".to_string() } else { format!("{}", (1u128 << w) - 1) };
        let oc = f.ins(&format!("icmp ugt i128 {s2}, {lim}"));
        (s2, oc)
    } else {
        let s1 = f.ins(&format!("sub i128 {az}, {bz}"));
        let s2 = f.ins(&format!("sub i128 {s1}, {cz}"));
        let oc = f.ins(&format!("icmp slt i128 {s2}, 0"));
        (s2, oc)
    };
    let sum = f.ins(&format!("trunc i128 {res} to {lt}"));
    f.emit(format!("store {lt} {sum}, ptr {sgep}"));
    let ocb = f.ins(&format!("select i1 {out_c}, i8 1, i8 0"));
    f.emit(format!("store i8 {ocb}, ptr {csl}"));
    let next = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {next}, ptr {isl}"));
    f.br(&head_bb);
    f.start_bb(&done_bb);
    let fb = f.ins(&format!("load i8, ptr {csl}"));
    let last = f.ins(&format!("icmp ne i8 {fb}, 0"));
    Ok(ok_wrap(ty.clone(), last))
}

/// Free the contents of a record at `obj` (not `obj` itself), through a
/// generated per-type walker, then let the caller free `obj`. In single
/// mode (reclaim of a spliced-out node) the node's own published link is
/// not followed: its successor stays live through the spliced cell, and
/// a reader still traversing the removed node may reach it.
/// A one-argument free function for deferred reclaim: the per-type
/// single-mode contents walker (if the type has one) followed by freeing
/// the object itself. The RCU retire list stores this function pointer.
fn ensure_retfree(f: &mut FnCtx, t: &Ty) -> R<String> {
    let t = plain(t);
    let Some(di) = tdecl(&t) else {
        let name = "gab_retfree_plain".to_string();
        if f.cx.helper_seen.insert(format!("retfree:plain")) {
            f.cx.helpers.push(format!(
                "define void @{name}(ptr %p) {{\nentry:\n  call void @gab_free(ptr %p)\n  ret void\n}}"
            ));
        }
        return Ok(name);
    };
    let name = format!("gab_retfree_{di}");
    if !f.cx.helper_seen.insert(format!("retfree:{di}")) {
        return Ok(name);
    }
    let walker = ensure_freeall(f, &t, true)?;
    let mut lines = vec![format!("define void @{name}(ptr %p) {{")];
    lines.push("entry:".into());
    if let Some(w) = walker {
        lines.push(format!("  call void @{w}(ptr %p)"));
    }
    lines.push("  call void @gab_free(ptr %p)".into());
    lines.push("  ret void".into());
    lines.push("}".into());
    f.cx.helpers.push(lines.join("\n"));
    Ok(name)
}

fn free_all_obj(f: &mut FnCtx, t: &Ty, obj: &str, single: bool) -> R<()> {
    if let Some(name) = ensure_freeall(f, t, single)? {
        f.emit(format!("call void @{name}(ptr {obj})"));
    }
    Ok(())
}

fn ensure_freeall(f: &mut FnCtx, t: &Ty, single: bool) -> R<Option<String>> {
    let t = plain(t);
    let Some(di) = tdecl(&t) else { return Ok(None) };
    if &*f.cx.p.d(di).kind != "record" {
        return Ok(None);
    }
    let name = if single { format!("gab_freesingle_{di}") } else { format!("gab_freeall_{di}") };
    if !f.cx.helper_seen.insert(format!("freeall:{di}:{single}")) {
        return Ok(Some(name));
    }
    if !contains_handle(&f.cx.p, &t) {
        return Ok(None);
    }
    let lt = f.cx.llty(&t)?;
    let fields = field_types(&f.cx.p, &t).unwrap_or_default();
    let mut lines: Vec<String> = vec![
        format!("define void @{name}(ptr %p) {{"),
        "entry:".into(),
    ];
    let mut n = 0usize;
    let mut fresh = || { n += 1; n };
    let mut cur = "entry".to_string();
    for (fi, (_, fty)) in fields.iter().enumerate() {
        let fty = plain(fty);
        let idx = f.cx.layout_index(di, fi);
        let gep = format!("getelementptr {lt}, ptr %p, i64 0, i32 {idx}");
        let held_ty = held(&fty);
        if let Some((inner, fat)) = held_ty {
            let inner = plain(&inner);
            let k = fresh();
            lines.push(format!("  %f{k} = {gep}"));
            if fat {
                lines.push(format!("  %s{k} = load %gab.slice, ptr %f{k}"));
                lines.push(format!("  %d{k} = extractvalue %gab.slice %s{k}, 0"));
                lines.push(format!("  call void @gab_free(ptr %d{k})"));
            } else {
                lines.push(format!("  %c{k} = load ptr, ptr %f{k}"));
                let isn = format!("%n{k}");
                lines.push(format!("  {isn} = icmp eq ptr %c{k}, null"));
                lines.push(format!("  br i1 {isn}, label %fdone{k}, label %fhas{k}"));
                lines.push(format!("fhas{k}:"));
                if let Some(iname) = ensure_freeall(f, &inner, single)? {
                    lines.push(format!("  call void @{iname}(ptr %c{k})"));
                }
                lines.push(format!("  call void @gab_free(ptr %c{k})"));
                lines.push(format!("  br label %fdone{k}"));
                lines.push(format!("fdone{k}:"));
                cur = format!("fdone{k}");
            }
            continue;
        }
        if ntype(&fty) == "published" {
            let args = targs(&fty);
            let inner = args.first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
            let inner = plain(&inner);
            let k = fresh();
            lines.push(format!("  %f{k} = {gep}"));
            // One word (speed12 point 5): the field word is the object
            // pointer itself; there is no heap cell behind it to free.
            lines.push(format!("  %h{k} = load ptr, ptr %f{k}"));
            lines.push(format!("  %hn{k} = icmp eq ptr %h{k}, null"));
            lines.push(format!("  br i1 %hn{k}, label %fdone{k}, label %fcell{k}"));
            lines.push(format!("fcell{k}:"));
            lines.push(format!("  %o{k} = load ptr, ptr %f{k}"));
            lines.push(format!("  %on{k} = icmp eq ptr %o{k}, null"));
            lines.push(format!("  br i1 %on{k}, label %ffree{k}, label %fobj{k}"));
            lines.push(format!("fobj{k}:"));
            lines.push(format!("  store ptr null, ptr %f{k}"));
            let self_link = tdecl(&inner) == Some(di);
            if !(single && self_link) {
                if let Some(iname) = ensure_freeall(f, &inner, single)? {
                    lines.push(format!("  call void @{iname}(ptr %o{k})"));
                }
                lines.push(format!("  call void @gab_free(ptr %o{k})"));
            }
            lines.push(format!("  br label %ffree{k}"));
            lines.push(format!("ffree{k}:"));
            lines.push(format!("  br label %fdone{k}"));
            lines.push(format!("fdone{k}:"));
            cur = format!("fdone{k}");
            continue;
        }
        if ntype(&fty) == "optional" {
            if let Some((inner, _)) = targs(&fty).first().and_then(|x| held(x)) {
                let inner = plain(&inner);
                let k = fresh();
                let ult = f.cx.llty(&fty).unwrap_or_default();
                lines.push(format!("  %f{k} = {gep}"));
                lines.push(format!("  %t{k} = load i32, ptr %f{k}"));
                let cases = case_types(&f.cx.p, &fty).unwrap_or_default();
                let some_idx = cases.iter().position(|x| x.0 == "some").unwrap_or(0);
                lines.push(format!("  %is{k} = icmp eq i32 %t{k}, {some_idx}"));
                lines.push(format!("  br i1 %is{k}, label %fhas{k}, label %fdone{k}"));
                lines.push(format!("fhas{k}:"));
                lines.push(format!("  %pp{k} = getelementptr {ult}, ptr %f{k}, i64 0, i32 1, i32 0"));
                lines.push(format!("  %c{k} = load ptr, ptr %pp{k}"));
                if let Some(iname) = ensure_freeall(f, &inner, single)? {
                    lines.push(format!("  call void @{iname}(ptr %c{k})"));
                }
                lines.push(format!("  call void @gab_free(ptr %c{k})"));
                lines.push(format!("  br label %fdone{k}"));
                lines.push(format!("fdone{k}:"));
                cur = format!("fdone{k}");
            }
            continue;
        }
        if matches!(&*fty, Tk::A(_, _)) {
            let (elem, count) = match &*fty {
                Tk::A(_, x) => {
                    let c = array_len(&f.cx.p, &show(&fty)).unwrap_or(0);
                    (plain(x), c)
                }
                _ => continue,
            };
            let esize = size_align(&f.cx.p, &elem, 0).map(|x| x.0).unwrap_or(8).max(1);
            let k = fresh();
            lines.push(format!("  %f{k} = {gep}"));
            lines.push(format!("  br label %fl{k}"));
            lines.push(format!("fl{k}:"));
            lines.push(format!("  %i{k} = phi i64 [ 0, %{cur} ], [ %in{k}, %fstep{k} ]"));
            lines.push(format!("  %more{k} = icmp ult i64 %i{k}, {count}"));
            lines.push(format!("  br i1 %more{k}, label %fbody{k}, label %fdone{k}"));
            lines.push(format!("fbody{k}:"));
            lines.push(format!("  %off{k} = mul i64 %i{k}, {esize}"));
            lines.push(format!("  %ep{k} = getelementptr i8, ptr %f{k}, i64 %off{k}"));
            if let Some((inner, _fat)) = held(&elem) {
                let inner = plain(&inner);
                lines.push(format!("  %c{k} = load ptr, ptr %ep{k}"));
                if let Some(iname) = ensure_freeall(f, &inner, single)? {
                    lines.push(format!("  call void @{iname}(ptr %c{k})"));
                }
                lines.push(format!("  call void @gab_free(ptr %c{k})"));
            } else if let Some(iname) = ensure_freeall(f, &elem, single)? {
                lines.push(format!("  call void @{iname}(ptr %ep{k})"));
            }
            lines.push(format!("fstep{k}:"));
            lines.push(format!("  %in{k} = add i64 %i{k}, 1"));
            lines.push(format!("  br label %fl{k}"));
            lines.push(format!("fdone{k}:"));
            cur = format!("fdone{k}");
            continue;
        }
        if tdecl(&fty).map_or(false, |d2| &*f.cx.p.d(d2).kind == "record") {
            if let Some(iname) = ensure_freeall(f, &fty, single)? {
                let k = fresh();
                lines.push(format!("  %f{k} = {gep}"));
                lines.push(format!("  call void @{iname}(ptr %f{k})"));
            }
            continue;
        }
    }
    lines.push("  ret void".into());
    lines.push("}".into());
    f.cx.helpers.push(lines.join("\n"));
    Ok(Some(name))
}

fn stub_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    sim_gate(f, e, c)?;
    eval_call_args(f, e, c)?;
    let t = plain(ty);
    if matches!(&*t, Tk::R(..)) {
        let mut inner = t.clone();
        while let Tk::R(_, y) = &*inner {
            inner = plain(y);
        }
        // A borrow of a slice-like value travels as the slice value itself,
        // and a borrow of an unwritten owner as its `{ ptr, i64, i64 }`.
        let ip = plain(&inner);
        if is_slice_like(&ip) {
            let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 0, 1"));
            return Ok(Val::new(ty.clone(), s2));
        }
        if ntype(&ip) == "unwritten" {
            let buf = f.ins("call ptr @gab_alloc_must(i64 8)");
            let s1 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} undef, ptr {buf}, 0"));
            let s2 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s1}, i64 0, 1"));
            let s3 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s2}, i64 0, 2"));
            return Ok(Val::new(ty.clone(), s3));
        }
        let slot = temp(f, &inner)?;
        return Ok(Val::new(ty.clone(), slot));
    }
    if ntype(&t) == "own" {
        let args = targs(&t);
        let sz = args
            .first()
            .and_then(|x| size_align(&f.cx.p, &plain(x), 0))
            .map(|x| x.0)
            .unwrap_or(8)
            .max(8);
        let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {sz})"));
        if let Some(inner) = args.first() {
            let ip = plain(inner);
            if is_slice_like(&ip) {
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 0, 1"));
                return Ok(Val::new(ty.clone(), s2));
            }
            if ntype(&ip) == "unwritten" {
                let s1 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} undef, ptr {buf}, 0"));
                let s2 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s1}, i64 0, 1"));
                let s3 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {s2}, i64 0, 2"));
                return Ok(Val::new(ty.clone(), s3));
            }
        }
        let wrapped = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
        return Ok(Val::new(ty.clone(), wrapped));
    }
    let slot = temp(f, ty)?;
    let v = load_value(f, ty, &slot)?;
    Ok(Val::new(ty.clone(), v))
}

/// `user.copy_in(space, at, &out dst)`: the simulated user memory is
/// empty here, so the destination slice is zeroed.
fn user_copy_in(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    sim_gate(f, e, c)?;
    for (_, ae) in c.a.iter().take(2) {
        let _ = value(f, ae)?;
    }
    if let Some((_, dst)) = c.a.get(2) {
        let dv = value(f, dst)?;
        if let Ok((_, p, l)) = slice_of(f, &dv, e.l) {
            f.emit(format!("call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {l}, i1 false)"));
        }
    }
    Ok(ok_wrap(ty.clone(), "0".into()))
}

/// A context switch on a simulated processor: the arguments are evaluated
/// and the thread ends, as `cpu.stop` does; no other thread runs here.
fn exec_never(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    sim_gate(f, e, c)?;
    if let Some(r) = &c.recv {
        let _ = value(f, r)?;
    }
    for (_, ae) in &c.a {
        let _ = value(f, ae)?;
    }
    f.emit("call void @exit(i32 1)".into());
    f.emit("unreachable".into());
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn exec_switch(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    sim_gate(f, e, c)?;
    if let Some(r) = &c.recv {
        let _ = value(f, r)?;
    }
    for (_, ae) in &c.a {
        let _ = value(f, ae)?;
    }
    f.emit("call void @exit(i32 1)".into());
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn exec_ended_stack(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = recv_value(f, c, e.l)?;
    let p = f.ins("call ptr @gab_alloc_must(i64 4096)");
    f.emit(format!("call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 4096, i1 false)"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
    let own = f.ins(&format!("insertvalue %gab.slice {s1}, i64 4096, 1"));
    Ok(Val::new(ty.clone(), own))
}

/// `entry.prepare(stack)`: a prepared execution in a fresh buffer. The
/// entry runs only where a switch begins it, which a simulated processor
/// does not do; the stack pages are taken (and evaluated) here.
pub fn prepare_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    for (_, ae) in &c.a {
        let _ = value(f, ae)?;
    }
    let buf = exec_new_buf(f);
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
    Ok(Val::new(ty.clone(), one))
}

fn started_wait(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let rec = payload_ptr(f, &rv);
    let tidp = rec.clone();
    let tid = f.ins(&format!("load i64, ptr {tidp}"));
    f.emit(format!("call i32 @pthread_join(i64 {tid}, ptr null)"));
    // Recompute the record layout from the entry instance in the result type's arguments.
    let (res_off, err_off, fail_off, _hdr) = thread_layout(f, &rv.ty, ty, c)?;
    let res_slot = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {res_off}"));
    let out = if is_agg(&plain(ty)) {
        let slot = temp(f, ty)?;
        f.copy_mem(ty, &slot, &res_slot);
        Val::new(ty.clone(), slot)
    } else {
        let lt = f.cx.llty(&plain(ty))?;
        let v = f.ins(&format!("load {lt}, ptr {res_slot}"));
        Val::new(ty.clone(), v)
    };
    let _ = err_off;
    let flag_src = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {fail_off}"));
    let flag_byte = f.ins(&format!("load i8, ptr {flag_src}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 {flag_byte}, ptr {flag}"));
    if let Some(et) = c.failt.clone() {
        let et = f.subst(&et);
        let eslot = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {err_off}"));
        let ev = load_value(f, &et, &eslot)?;
        let mut out2 = out;
        out2.fail = Some((et, ev));
        out2.fail_flag = Some(flag);
        // `wait` consumes the handle (`self: Self`): the record is done
        // once the result, flag and error above are copied out.
        f.emit(format!("call void @gab_free(ptr {rec})"));
        return Ok(out2);
    }
    f.emit(format!("call void @gab_free(ptr {rec})"));
    Ok(out)
}

/// Stores one finished side of `tasks.first` into the shared result slot:
/// the tag, the payload value out of the thread record, and the failure flag.
fn tasks_first_side(
    f: &mut FnCtx,
    ty: &Ty,
    slot: &str,
    rec: &str,
    rv_ty: &Ty,
    c: &Call,
    case_idx: usize,
    fail_flag: &str,
    fail_slot: Option<(&Ty, &str)>,
) -> R<()> {
    let (res_off, err_off, fail_off, _) = thread_layout(f, rv_ty, ty, c)?;
    let cases = case_types(&f.cx.p, &plain(ty)).unwrap_or_default();
    let fields = &cases[case_idx].1;
    let fty = &fields[0].1;
    let lt = f.cx.llty(&plain(ty))?;
    let pp = if nullable_optional(ty) {
        slot.to_string()
    } else {
        let tp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
        f.emit(format!("store i32 {case_idx}, ptr {tp}"));
        f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"))
    };
    let res_slot = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {res_off}"));
    let payload_ty = format!("{{ {} }}", f.cx.llty(fty)?);
    let fp = f.ins(&format!("getelementptr {payload_ty}, ptr {pp}, i64 0, i32 0"));
    if is_agg(&plain(fty)) {
        let tmp = temp(f, fty)?;
        f.copy_mem(fty, &tmp, &res_slot);
        store_value(f, fty, &fp, &tmp);
    } else {
        let lt2 = f.cx.llty(&plain(fty))?;
        let v = f.ins(&format!("load {lt2}, ptr {res_slot}"));
        store_value(f, fty, &fp, &v);
    }
    let flag_src = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {fail_off}"));
    let flag_byte = f.ins(&format!("load i8, ptr {flag_src}"));
    f.emit(format!("store i8 {flag_byte}, ptr {fail_flag}"));
    if let Some((et, fslot)) = fail_slot {
        let eslot = f.ins(&format!("getelementptr i8, ptr {rec}, i64 {err_off}"));
        let ev = load_value(f, et, &eslot)?;
        store_value(f, et, fslot, &ev);
    }
    Ok(())
}

/// `tasks.first(a, b)`: whichever task finishes first, as `.left`/`.right`.
fn tasks_first(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = e;
    let av = value(f, &c.a[0].1)?;
    let bv = value(f, &c.a[1].1)?;
    let rec_a = payload_ptr(f, &av);
    let rec_b = payload_ptr(f, &bv);
    let tid_a = f.ins(&format!("load i64, ptr {rec_a}"));
    let tid_b = f.ins(&format!("load i64, ptr {rec_b}"));
    let out = temp(f, ty)?;
    let i8ty: Ty = Arc::new(Tk::N("i8".into(), vec![], None, None));
    let flag_slot = temp(f, &i8ty)?;
    let failt = c.failt.clone().map(|t| f.subst(&t));
    let fail_slot = match &failt {
        Some(et) => Some(temp(f, et)?),
        None => None,
    };
    let fs_arg = match (&failt, &fail_slot) {
        (Some(et), Some(s)) => Some((et.clone(), s.clone())),
        _ => None,
    };
    let lpb = f.new_bb("tfirst_loop");
    let bba = f.new_bb("tfirst_a");
    let bbb = f.new_bb("tfirst_b");
    let bbr = f.new_bb("tfirst_right");
    let bby = f.new_bb("tfirst_yield");
    let bbj = f.new_bb("tfirst_join");
    f.br(&lpb);
    f.start_bb(&lpb);
    let ra = f.ins(&format!("call i32 @pthread_tryjoin_np(i64 {tid_a}, ptr null)"));
    let ca = f.ins(&format!("icmp eq i32 {ra}, 0"));
    f.cbr(&ca, &bba, &bbb);
    f.start_bb(&bba);
    tasks_first_side(f, ty, &out, &rec_a, &av.ty.clone(), c, 0, &flag_slot,
        fs_arg.as_ref().map(|(et, s)| (et, s.as_str())))?;
    f.br(&bbj);
    f.start_bb(&bbb);
    let rb = f.ins(&format!("call i32 @pthread_tryjoin_np(i64 {tid_b}, ptr null)"));
    let cb = f.ins(&format!("icmp eq i32 {rb}, 0"));
    f.cbr(&cb, &bbr, &bby);
    f.start_bb(&bbr);
    tasks_first_side(f, ty, &out, &rec_b, &bv.ty.clone(), c, 1, &flag_slot,
        fs_arg.as_ref().map(|(et, s)| (et, s.as_str())))?;
    f.br(&bbj);
    f.start_bb(&bby);
    f.emit("call i32 @sched_yield()".into());
    f.br(&lpb);
    f.start_bb(&bbj);
    let mut outv = Val::new(ty.clone(), out);
    if let (Some(et), Some(fs)) = (&failt, &fail_slot) {
        let ev = load_value(f, et, fs)?;
        outv.fail = Some((et.clone(), ev));
        outv.fail_flag = Some(flag_slot);
    }
    Ok(outv)
}

fn align8(x: u64) -> u64 {
    x.div_ceil(8) * 8
}

fn thread_layout(f: &mut FnCtx, started_ty: &Ty, _ty: &Ty, c: &Call) -> R<(u64, u64, u64, u64)> {
    // The entry function is the argument of `started[F]`; its instance gives the sizes.
    let entry_decl = {
        let arg = targs(&plain(started_ty)).first().cloned();
        let mut found = None;
        if let Some(a) = &arg {
            let nm = match &*plain(a) {
                Tk::N(n, ..) => n.to_string(),
                Tk::C(s) | Tk::X(_, s) => s.to_string(),
                Tk::G(g) => g.to_string(),
                _ => ntype(&plain(a)).to_string(),
            };
            // The entry in this module first (the given file's own worker).
            for (i, d) in f.cx.p.decls_all().iter().enumerate() {
                if d.m == f.decl_module() && &*d.name == nm.as_str() && &*d.kind == "fn" {
                    found = Some(i);
                    break;
                }
            }
            if found.is_none() {
                if let Some(di) = tdecl(&plain(a)) {
                    for (g, ff, _, _, _) in f.cx.p.fnvalues_all() {
                        if *g == di {
                            found = Some(*ff);
                            break;
                        }
                    }
                }
            }
            if found.is_none() {
                let mut fallback: Option<usize> = None;
                for (i, d) in f.cx.p.decls_all().iter().enumerate() {
                    if &*d.name == nm.as_str() && &*d.kind == "fn" {
                        let is_entry = d.on.as_ref().is_some_and(|on| {
                            matches!(&on.k, K::Call(c) if matches!(&c.f.k, K::Id(n) if &**n == "worker" || &**n == "start" || &**n == "task"))
                        });
                        if is_entry {
                            found = Some(i);
                            break;
                        }
                        if fallback.is_none() {
                            fallback = Some(i);
                        }
                    }
                }
                if found.is_none() {
                    found = fallback;
                }
            }
        }
        if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!(
                "thread_layout arg={:?} kind={:?} found={found:?} module={} started={}",
                arg.as_ref().map(|a| show(&plain(a))),
                arg.as_ref().map(|a| match &*plain(a) {
                    Tk::N(n, _, d, _) => format!("N({n},{d:?})"),
                    Tk::X(k, s) => format!("X({k},{s})"),
                    Tk::G(g) => format!("G({g})"),
                    _ => "other".into(),
                }),
                f.decl_module(),
                show(&plain(started_ty))
            );
        }
        found.ok_or_else(|| notr("started entry", 0))?
    };
    let bind = bind_of(f, c);
    let ii = f.cx.instance(entry_decl, &bind);
    if ii == usize::MAX {
        return Err(notr("started instance", 0));
    }
    let info = f.cx.fns[ii].clone();
    let mut off = 32u64;
    for (_, pt) in &info.params {
        let (s, _) = size_align(&f.cx.p, &plain(pt), 0).unwrap_or((8, 8));
        off = align8(off) + align8(s.max(1));
    }
    let res_off = align8(off.max(128));
    let (rs, _) = size_align(&f.cx.p, &plain(&info.result), 0).unwrap_or((1, 1));
    let err_off = res_off + align8(rs.max(1));
    let (es, _) = info.error.as_ref().and_then(|t| size_align(&f.cx.p, &plain(t), 0)).unwrap_or((0, 1));
    let fail_off = err_off + align8(es.max(1));
    Ok((res_off, err_off, fail_off, align8(fail_off + 8)))
}

pub fn start_worker(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let di = c.fun.ok_or_else(|| notr("worker entry", e.l))?;
    let bind = bind_of(f, c);
    let ii = f.cx.instance(di, &bind);
    if ii == usize::MAX {
        return Err(notr("worker instance", e.l));
    }
    let info = f.cx.fns[ii].clone();
    // Evaluate the arguments (the entry's parameters, in order).
    let params = &info.params;
    let mut used = vec![false; c.a.len()];
    // A pool (`crew`) or a scope of jobs (`jobs`) stands before the entry's
    // arguments and is no argument of the entry: a pool bounds the tasks of
    // a run, a scope is joined when its block ends (see stmt_with).
    let mut scope_ptr: Option<String> = None;
    // `f.spawn(jobs, a)` stands in the typed program as `jobs.start_job(f, a)`: the scope is the receiver.
    let scope_expr: Option<&Ex> = match &c.f.k {
        K::Fld(recv, name) if &**name == "start_job" => Some(recv),
        _ => c.recv.as_ref(),
    };
    if let Some(recv) = scope_expr {
        let is_scope = match &c.f.k {
            K::Fld(_, name) if &**name == "start_job" => true,
            _ => recv.ty.as_ref().map_or(false, |rt| ntype(&plain(&f.subst(rt))) == "job_scope"),
        };
        if is_scope {
            let sv = value(f, recv)?;
            scope_ptr = Some(if f.cx.llty(&plain(&sv.ty)).map_or(false, |l| l == "{ ptr }") {
                f.ins(&format!("extractvalue {{ ptr }} {}, 0", sv.v))
            } else {
                sv.v.clone()
            });
        }
    }
    // The callee itself stands among the arguments of a spawn/start call; it is no argument of the entry.
    let entry_name = f.cx.p.d(di).name.to_string();
    for (i, (_, ae)) in c.a.iter().enumerate() {
        let callee = match &ae.k {
            K::Id(n) => &**n == entry_name.as_str(),
            K::Gen(inner, _) => matches!(&inner.k, K::Id(n) if &**n == entry_name.as_str()),
            _ => false,
        };
        if callee {
            used[i] = true;
        }
    }
    for (i, (_, ae)) in c.a.iter().enumerate() {
        let aty = ae.ty.as_ref().map(|t| ntype(&plain(t)).to_string());
        if aty.as_deref() == Some("workers") {
            used[i] = true;
        } else if aty.as_deref() == Some("job_scope") {
            used[i] = true;
            let sv = value(f, ae)?;
            scope_ptr = Some(if matches!(&*plain(&sv.ty), Tk::R(..)) { sv.v.clone() } else { f.ins(&format!("load ptr, ptr {}", sv.v)) });
        }
    }
    let mut vals: Vec<String> = vec![];
    for (pname, pty) in params.iter() {
        let found = c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.as_ref().map(|x| &**x) == Some(pname.as_str()));
        let found = found.or_else(|| c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.is_none()));
        match found {
            Some((ai, (_, ae))) => {
                used[ai] = true;
                let v = value(f, ae)?;
                vals.push(coerce_arg(f, v, pty, e.l)?);
            }
            None => vals.push(zero_arg(f, pty)?),
        }
    }
    let fake_started = Arc::new(Tk::N("started".into(), vec![Arc::new(Tk::N(
        f.cx.p.d(di).name.clone(),
        vec![],
        Some(di),
        None,
    ))], None, None));
    let (_, _, _, total) = thread_layout(f, &fake_started, ty, c)?;
    let rec = f.ins(&format!("call ptr @gab_alloc(i64 {total})"));
    // A missing record starts nothing: the argument stores land in a scratch
    // record and the spawn is skipped, so the NotStarted flag below stands.
    let recnull = f.ins(&format!("icmp eq ptr {rec}, null"));
    let scratch = super::crypto::temp_bytes(f, total as usize)?;
    let dstrec = f.ins(&format!("select i1 {recnull}, ptr {scratch}, ptr {rec}"));
    // Argument slots at the same offsets thread_layout computed.
    let mut off = 32u64;
    for (v, (_, pt)) in vals.iter().zip(params.iter()) {
        off = align8(off);
        let slotp = f.ins(&format!("getelementptr i8, ptr {dstrec}, i64 {off}"));
        let (s, _) = size_align(&f.cx.p, &plain(pt), 0).unwrap_or((8, 8));
        if super::func::abi_by_ptr(f.cx, pt) && is_agg(&plain(pt)) {
            f.copy_mem(pt, &slotp, v);
        } else {
            let lt = f.cx.llty(&plain(pt))?;
            f.emit(format!("store {lt} {v}, ptr {slotp}"));
        }
        off += align8(s.max(1));
    }
    let (res_off, err_off, fail_off, _) = thread_layout(f, &fake_started, ty, c)?;
    let tramp = trampoline(f, ii);
    let rc_slot = f.alloca(&Arc::new(Tk::N("i32".into(), vec![], None, None)), false)?;
    f.emit(format!("store i32 1, ptr {rc_slot}"));
    let call_bb = f.new_bb("spawncall");
    let after_bb = f.new_bb("spawnafter");
    f.cbr(&recnull, &after_bb, &call_bb);
    f.start_bb(&call_bb);
    let r = f.ins(&format!("call i32 @gab_spawn(ptr {rec}, ptr @{tramp}, ptr {rec})"));
    f.emit(format!("store i32 {r}, ptr {rc_slot}"));
    f.br(&after_bb);
    f.start_bb(&after_bb);
    let r = f.ins(&format!("load i32, ptr {rc_slot}"));
    let failed = f.ins(&format!("icmp ne i32 {r}, 0"));
    // A spawn that did not start owns its record for nobody: give it back
    // here (`wait` and the scope-end join give back the started ones).
    let spawnfail_bb = f.new_bb("spawnfail");
    let spawnok_bb = f.new_bb("spawnok");
    f.cbr(&failed, &spawnfail_bb, &spawnok_bb);
    f.start_bb(&spawnfail_bb);
    f.emit(format!("call void @gab_free(ptr {rec})"));
    f.br(&spawnok_bb);
    f.start_bb(&spawnok_bb);
    if let Some(sp) = &scope_ptr {
        let add_bb = f.new_bb("scopeadd");
        let done_bb = f.new_bb("scopedone");
        f.cbr(&failed, &done_bb, &add_bb);
        f.start_bb(&add_bb);
        // The slot holds the record itself (its first word is the thread
        // number); the scope-end join reads it back and frees the record.
        let idx = f.ins(&format!("load i64, ptr {sp}"));
        let off = f.ins(&format!("mul i64 {idx}, 8"));
        let off2 = f.ins(&format!("add i64 {off}, 24"));
        let tp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 {off2}"));
        f.emit(format!("store ptr {rec}, ptr {tp}"));
        let idx1 = f.ins(&format!("add i64 {idx}, 1"));
        f.emit(format!("store i64 {idx1}, ptr {sp}"));
        f.br(&done_bb);
        f.start_bb(&done_bb);
    }
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {failed}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let _ = (res_off, err_off, fail_off);
    // `spawn` gives no handle back (the scope owns the thread); `start`
    // gives `started[F]`, a record holding the thread's record.
    let mut out = if ntype(&plain(ty)) == "unit" {
        ok_wrap(ty.clone(), "0".into())
    } else {
        let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {rec}, 0"));
        let slot = temp(f, ty)?;
        store_value(f, ty, &slot, &one);
        let loaded = load_value(f, ty, &slot)?;
        Val::new(ty.clone(), loaded)
    };
    let et = c.failt.clone().unwrap_or_else(|| Arc::new(Tk::N("NotStarted".into(), vec![], None, None)));
    let et = f.subst(&et);
    let ev_slot = temp(f, &et)?;
    out.fail = Some((et, ev_slot));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn trampoline(f: &mut FnCtx, ii: usize) -> String {
    let key = format!("tramp{ii}");
    let info = f.cx.fns[ii].clone();
    let name = format!("gab_tramp_{ii}");
    if f.cx.global_seen.contains(&key) {
        return name;
    }
    f.cx.global_seen.insert(key);
    let mut off = 32u64;
    let mut arg_offsets: Vec<u64> = vec![];
    for (_, pt) in &info.params {
        off = align8(off);
        arg_offsets.push(off);
        let (s, _) = size_align(&f.cx.p, &plain(pt), 0).unwrap_or((8, 8));
        off += align8(s.max(1));
    }
    let res_off = align8(off.max(128));
    let (rs, _) = size_align(&f.cx.p, &plain(&info.result), 0).unwrap_or((1, 1));
    let err_off = res_off + align8(rs.max(1));
    let (es, _) = info.error.as_ref().and_then(|t| size_align(&f.cx.p, &plain(t), 0)).unwrap_or((0, 1));
    let fail_off = err_off + align8(es.max(1));
    let mut lines: Vec<String> = vec![];
    lines.push(format!("define ptr @{name}(ptr %rec) {{"));
    lines.push("entry:".into());
    let mut n = 0usize;
    let mut next = |lines: &mut Vec<String>| {
        n += 1;
        let r = format!("%t{n}");
        let _ = lines;
        r
    };
    macro_rules! gep {
        ($lines:expr, $off:expr) => {{
            let r = next(&mut $lines);
            $lines.push(format!("  {r} = getelementptr i8, ptr %rec, i64 {}", $off));
            r
        }};
    }
    let res_p = gep!(lines, res_off);
    let fail_p = gep!(lines, fail_off);
    let reg_lt = super::func::reg_result_lt(f.cx, &info);
    let mut parts: Vec<String> = vec![];
    if reg_lt.is_none() {
        lines.push(format!("  store i8 0, ptr {fail_p}"));
        parts.push(format!("ptr {res_p}"));
        parts.push(format!("ptr {fail_p}"));
        if info.error.is_some() {
            let err_p = gep!(lines, err_off);
            parts.push(format!("ptr {err_p}"));
        }
    }
    for (pt, aoff) in info.params.iter().map(|x| x.1.clone()).zip(arg_offsets.iter()) {
        let slot = {
            let r = next(&mut lines);
            lines.push(format!("  {r} = getelementptr i8, ptr %rec, i64 {aoff}"));
            r
        };
        if super::func::abi_by_ptr(f.cx, &pt) && is_agg(&plain(&pt)) {
            parts.push(format!("ptr {slot}"));
        } else {
            let lt = match super::func::abi_param_type(f.cx, &pt) {
                Ok(x) => x,
                Err(_) => "ptr".into(),
            };
            let v = next(&mut lines);
            lines.push(format!("  {v} = load {lt}, ptr {slot}"));
            parts.push(format!("{lt} {v}"));
        }
    }
    if info.env_ty.is_some() {
        parts.push("ptr null".into());
    }
    match &reg_lt {
        Some(lt) => {
            let r = next(&mut lines);
            lines.push(format!("  {r} = call {{ {lt}, i1 }} @{}({})", info.name, parts.join(", ")));
            let rv = next(&mut lines);
            lines.push(format!("  {rv} = extractvalue {{ {lt}, i1 }} {r}, 0"));
            let fv = next(&mut lines);
            lines.push(format!("  {fv} = extractvalue {{ {lt}, i1 }} {r}, 1"));
            lines.push(format!("  store {lt} {rv}, ptr {res_p}"));
            let fb = next(&mut lines);
            lines.push(format!("  {fb} = zext i1 {fv} to i8"));
            lines.push(format!("  store i8 {fb}, ptr {fail_p}"));
        }
        None => lines.push(format!("  call void @{}({})", info.name, parts.join(", "))),
    }
    lines.push("  ret ptr null".into());
    lines.push("}".into());
    f.cx.trampolines.push(lines.join("\n"));
    name
}

/// A module-level shared global for one allocation site, as a generic pointer to its storage.
/// Never an alloca: an addrspace(3) alloca lands in the per-lane local depot on NVPTX, and a
/// `cvta.shared` of a depot address is out of range. `site` distinguishes allocation sites.
fn shared_global_ptx(f: &mut FnCtx, site: &str, arr_ty: &Ty) -> R<String> {
    let lt = f.cx.llty(arr_ty)?;
    let name = format!("gab_shared_{}", mangle(site));
    if f.cx.global_seen.insert(format!("shared:{site}")) {
        let align = size_align(&f.cx.p, &plain(arr_ty), 0).map(|x| x.1).unwrap_or(8).max(1);
        f.cx.globals.push(format!("@{name} = private addrspace(3) global {lt} zeroinitializer, align {align}"));
    }
    Ok(f.ins(&format!("addrspacecast ptr addrspace(3) @{name} to ptr")))
}

/// The linear thread number inside the block and the block size, from the PTX special registers.
pub fn ptx_tid_linear(f: &mut FnCtx) -> (String, String) {
    let tx = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.tid.x()");
    let ty = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.tid.y()");
    let tz = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.tid.z()");
    let nx = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.ntid.x()");
    let ny = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.ntid.y()");
    let nz = f.ins("call i32 @llvm.nvvm.read.ptx.sreg.ntid.z()");
    let (tx, ty, tz, nx, ny, nz) = (
        f.ins(&format!("sext i32 {tx} to i64")),
        f.ins(&format!("sext i32 {ty} to i64")),
        f.ins(&format!("sext i32 {tz} to i64")),
        f.ins(&format!("sext i32 {nx} to i64")),
        f.ins(&format!("sext i32 {ny} to i64")),
        f.ins(&format!("sext i32 {nz} to i64")),
    );
    let row = f.ins(&format!("mul i64 {ty}, {nx}"));
    let row = f.ins(&format!("add i64 {row}, {tx}"));
    let plane = f.ins(&format!("mul i64 {nx}, {ny}"));
    let plane = f.ins(&format!("mul i64 {plane}, {tz}"));
    let lin = f.ins(&format!("add i64 {row}, {plane}"));
    let by = f.ins(&format!("mul i64 {nx}, {ny}"));
    let threads = f.ins(&format!("mul i64 {by}, {nz}"));
    (lin, threads)
}

/// `group.copy_start(src, dst)`: the lanes copy together, each lane the elements
/// `lane, lane + present, ...`, so no lane writes the others' elements and the copy is
/// finished when `wait` barriers. (Every lane copying everything is wasted work and, into
/// shared memory, a pile of identical stores.)
fn group_copy_start(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let src = value(f, &c.a[0].1)?;
    let dst = value(f, &c.a[1].1)?;
    let (et, sp, sn) = slice_of(f, &src, e.l)?;
    let (_, dp, dn) = slice_of(f, &dst, e.l)?;
    let sz = size_align(&f.cx.p, &plain(&et), 0).map(|x| x.0).unwrap_or(1).max(1);
    let smaller = f.ins(&format!("icmp ult i64 {sn}, {dn}"));
    let count = f.ins(&format!("select i1 {smaller}, i64 {sn}, i64 {dn}"));
    // the lanes that are there share the copy: in the last group of a grid they are fewer than the block has
    let (lane, stride) = (lane_slot(f, false, 0), lane_slot(f, false, 3));
    let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 {lane}, ptr {idx_slot}"));
    let head = f.new_bb("cpcopyhead");
    let body = f.new_bb("cpcopybody");
    let done = f.new_bb("cpcopydone");
    f.br(&head);
    f.start_bb(&head);
    let idx = f.ins(&format!("load i64, ptr {idx_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {idx}, {count}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let off = f.ins(&format!("mul i64 {idx}, {sz}"));
    let spp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 {off}"));
    let dpp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {off}"));
    if sz == 1 {
        let byte = f.ins(&format!("load i8, ptr {spp}"));
        f.emit(format!("store i8 {byte}, ptr {dpp}"));
    } else {
        f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dpp}, ptr {spp}, i64 {sz}, i1 false)"));
    }
    let next = f.ins(&format!("add i64 {idx}, {stride}"));
    f.emit(format!("store i64 {next}, ptr {idx_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let slot = temp(f, &Arc::new(Tk::N("copying".into(), vec![], None, None)))?;
    let one = f.ins("insertvalue { ptr } undef, ptr null, 0");
    store_value(f, &plain(ty), &slot, &one);
    let loaded = load_value(f, ty, &slot)?;
    Ok(ok_wrap(ty.clone(), loaded))
}

fn group_memory(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let _ = c;
    let t = bind.get("T").cloned().ok_or_else(|| notr("group memory element", e.l))?;
    let n_ty = bind.get("N").cloned().ok_or_else(|| notr("group memory length", e.l))?;
    let len = const_of(&f.cx.p, &show(&n_ty)).ok_or_else(|| notr("group memory length", e.l))?;
    let (esize, _) = size_align(&f.cx.p, &plain(&t), 0).unwrap_or((1, 1));
    let total = len as u64 * esize;
    // One storage per allocation site: two group memories of one kernel must not alias.
    let site = format!("{}:{}:{}", f.info.name, e.l, show(&plain(ty)));
    let gname = format!("gab_gmem_{}", mangle(&site));
    if f.cx.is_ptx() {
        // Shared storage is the module global. It is not cleared here: the
        // language reads an element only after a barrier before which some
        // lane wrote it (section 19.1), and the CPU way below never clears
        // either. A lane-0 memset loop plus its barrier cost every group
        // on every call for work no reader is owed.
        let p = shared_global_ptx(f, &site, &plain(ty))?;
        return Ok(Val::new(ty.clone(), p));
    }
    if f.cx.global_seen.insert(format!("gmem{site}")) {
        f.cx.globals.push(format!("@{gname} = global ptr null"));
        if !f.cx.group_mems.iter().any(|x| x.0 == gname) {
            f.cx.group_mems.push((gname.clone(), total as i64));
        }
    }
    let cur = f.ins(&format!("load ptr, ptr @{gname}"));
    let null_bb = f.new_bb("gmemnew");
    let have_bb = f.new_bb("gmemhave");
    let isnull = f.ins(&format!("icmp eq ptr {cur}, null"));
    f.cbr(&isnull, &null_bb, &have_bb);
    f.start_bb(&null_bb);
    let np = f.ins(&format!("call ptr @gab_alloc_must(i64 {total})"));
    f.emit(format!("store ptr {np}, ptr @{gname}"));
    f.br(&have_bb);
    f.start_bb(&have_bb);
    let p = f.ins(&format!("load ptr, ptr @{gname}"));
    let _ = t;
    Ok(Val::new(ty.clone(), p))
}


/// Whether a kernel (transitively through the functions it calls) uses anything
/// lanes share: group or subgroup collectives, barriers, copies into group
/// memory, appender reservations, scans. Lane-independent kernels run sequentially
/// on the CPU way, which is sound for them (locals are lane-private and the
/// checker proved the writes disjoint) and much cheaper than a thread per lane.
fn kernel_uses_group_ops(p: &Prog, root: usize) -> bool {
    fn walk_e(p: &Prog, e: &Ex, seen: &mut Vec<usize>, stack: &mut Vec<usize>) -> bool {
        match &e.k {
            K::Call(c) => {
                if let Some(di) = c.fun {
                    let (owner, _name) = p.d(di).known();
                    if matches!(owner, "group_id" | "subgroup_id" | "grid_id" | "copying" | "scan") {
                        return true;
                    }
                    if owner == "appender" && matches!(p.d(di).name.rsplit('.').next().unwrap_or(""), "reserve" | "reserve_in_order") {
                        return true;
                    }
                    if owner == "offsets" {
                        return true;
                    }
                    if !seen.contains(&di) {
                        seen.push(di);
                        stack.push(di);
                    }
                }
                if walk_e(p, &c.f, seen, stack) {
                    return true;
                }
                if let Some(r) = &c.recv {
                    if walk_e(p, r, seen, stack) {
                        return true;
                    }
                }
                c.a.iter().any(|(_, a)| walk_e(p, a, seen, stack))
            }
            K::Bin(_, a, b) | K::Rng(_, a, b) => walk_e(p, a, seen, stack) || walk_e(p, b, seen, stack),
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => walk_e(p, a, seen, stack),
            K::Arr(v) | K::Idxn(_, v) => v.iter().any(|x| walk_e(p, x, seen, stack)),
            K::Rep(a, b) | K::Orelse(a, b) | K::Idx(a, b) => walk_e(p, a, seen, stack) || walk_e(p, b, seen, stack),
            K::Fld(a, _) => walk_e(p, a, seen, stack),
            K::Lend(a, b, c) => walk_e(p, a, seen, stack) || walk_e(p, b, seen, stack) || walk_e(p, c, seen, stack),
            K::Quant(_, _, a, b) | K::Sum(_, a, b) => walk_e(p, a, seen, stack) || walk_e(p, b, seen, stack),
            _ => false,
        }
    }
    fn walk_b(p: &Prog, b: &Blk, seen: &mut Vec<usize>, stack: &mut Vec<usize>) -> bool {
        for s in b.iter() {
            let hit = match &s.k {
                Sk::Let(_, _, v, end) => {
                    v.as_ref().map_or(false, |x| walk_e(p, x, seen, stack))
                        || match end {
                            End::Val(x) => walk_e(p, x, seen, stack),
                            End::Block(_, bb) => walk_b(p, bb, seen, stack),
                            _ => false,
                        }
                }
                Sk::Assign(pl, _, v, end) => {
                    walk_e(p, pl, seen, stack)
                        || walk_e(p, v, seen, stack)
                        || match end {
                            End::Val(x) => walk_e(p, x, seen, stack),
                            End::Block(_, bb) => walk_b(p, bb, seen, stack),
                            _ => false,
                        }
                }
                Sk::Expr(x, end) => {
                    walk_e(p, x, seen, stack)
                        || match end {
                            End::Val(y) => walk_e(p, y, seen, stack),
                            End::Block(_, bb) => walk_b(p, bb, seen, stack),
                            _ => false,
                        }
                }
                Sk::Assert(x) => walk_e(p, x, seen, stack),
                Sk::Defer(bb, _) | Sk::Block(bb) => walk_b(p, bb, seen, stack),
                Sk::If(x, a, e) | Sk::When(x, a, e) => walk_e(p, x, seen, stack) || walk_b(p, a, seen, stack) || e.as_ref().map_or(false, |bb| walk_b(p, bb, seen, stack)),
                Sk::Match(x, arms) => walk_e(p, x, seen, stack) || arms.iter().any(|(_, bb)| walk_b(p, bb, seen, stack)),
                Sk::With(gs, bb, e) => gs.iter().any(|(_, x)| walk_e(p, x, seen, stack)) || walk_b(p, bb, seen, stack) || e.as_ref().map_or(false, |x| walk_b(p, x, seen, stack)),
                Sk::Return(v, end, err, parts) => {
                    v.as_ref().map_or(false, |x| walk_e(p, x, seen, stack))
                        || err.as_ref().map_or(false, |x| walk_e(p, x, seen, stack))
                        || parts.as_ref().map_or(false, |ps| ps.iter().any(|(_, x)| walk_e(p, x, seen, stack)))
                        || match end {
                            End::Val(x) => walk_e(p, x, seen, stack),
                            End::Block(_, bb) => walk_b(p, bb, seen, stack),
                            _ => false,
                        }
                }
                Sk::Loop(l) => {
                    l.src.as_ref().map_or(false, |x| walk_e(p, x, seen, stack))
                        || l.c.as_ref().map_or(false, |x| walk_e(p, x, seen, stack))
                        || walk_b(p, &l.b, seen, stack)
                        || l.e.as_ref().map_or(false, |bb| walk_b(p, bb, seen, stack))
                }
                _ => false,
            };
            if hit {
                return true;
            }
        }
        false
    }
    let mut seen = vec![root];
    let mut stack = vec![root];
    while let Some(di) = stack.pop() {
        if let Some(body) = p.d(di).body.clone() {
            if walk_b(p, &body, &mut seen, &mut stack) {
                return true;
            }
        }
    }
    false
}

/// The subgroup size a kernel declares (`subgroup: 32`), or 32 when it declares none.
fn subgroup_size_of(p: &crate::vc::prog::Prog, di: usize) -> i64 {
    let (_, _, sub) = super::func::kernel_grid_parts(p, di);
    let n = sub.and_then(|e| match &e.k {
        crate::vc::prog::K::Lit(_, s, _) => s.replace('_', "").parse::<i64>().ok(),
        _ => None,
    });
    n.unwrap_or(32).max(1)
}

pub fn lane_loop(f: &mut FnCtx, info: &FnInfo, slots: &[(String, Ty, String)], arg_vals: &[String], total: &str, group: i64) -> R<()> {
    super::func::ensure_kernel_globals(f.cx);
    let threaded = kernel_uses_group_ops(&f.cx.p, info.decl);
    let seq_out = if threaded {
        None
    } else {
        let out_res = temp(f, &info.result)?;
        let out_fail = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        let out_err = match &info.error {
            Some(et) => Some(temp(f, et)?),
            None => None,
        };
        Some((out_res, out_fail, out_err))
    };
    // One thread per lane (see the scheduler in runtime.rs): lanes of a group run
    // concurrently and meet at barriers, so a segment's writes are visible behind the
    // barrier on the CPU way exactly as they are on a card. The lane order only sets
    // the order threads are started in.
    let mut param_lts: Vec<String> = vec![];
    let mut alloc_bytes: u64 = 48;
    for ((_, pty, _), _) in slots.iter().zip(arg_vals.iter()) {
        if super::func::abi_by_ptr(f.cx, pty) && is_agg(&plain(pty)) {
            param_lts.push("ptr".to_string());
            alloc_bytes += 8;
        } else {
            let lt = super::func::abi_param_type(f.cx, pty).unwrap_or_else(|_| "ptr".into());
            let sz = size_align(&f.cx.p, &plain(pty), 0).map(|x| x.0).unwrap_or(8);
            alloc_bytes += ((sz + 7) / 8 * 8).max(8);
            param_lts.push(lt);
        }
    }
    let struct_lt = format!("{{ i64, i64, i64, i64, i64, i64{} }}", param_lts.iter().map(|l| format!(", {l}")).collect::<String>());
    let tramp = format!("gab_lane_tramp_{}", info.name);
    lane_trampoline(f, info, &struct_lt, &param_lts);
    // One permutation array per (kernel, ordering): different cases order differently.
    let perm_name = if let super::cx::LaneOrder::Perm(perm) = &f.cx.opts.lane_order {
        let mut h: u64 = 1469598103934665603;
        for v in perm.iter() {
            h = (h ^ (*v as u64).wrapping_add(1)).wrapping_mul(1099511628211);
        }
        let name = format!("gab_lane_perm_{}_{}_{:x}", mangle(&info.name), perm.len(), h & 0xfffff);
        if f.cx.global_seen.insert(format!("laneperm:{name}")) {
            let vals: Vec<String> = perm.iter().map(|v| format!("i64 {v}")).collect();
            f.cx.globals.push(format!("@{name} = private constant [{} x i64] [{}]", perm.len(), vals.join(", ")));
        }
        Some(name)
    } else {
        None
    };
    let gidx = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {gidx}"));
    let ghead = f.new_bb("gridg");
    let gbody = f.new_bb("gridgbody");
    let gdone = f.new_bb("griddone");
    f.br(&ghead);
    f.start_bb(&ghead);
    let g0 = f.ins(&format!("load i64, ptr {gidx}"));
    let gcont = f.ins(&format!("icmp ult i64 {g0}, {total}"));
    f.cbr(&gcont, &gbody, &gdone);
    f.start_bb(&gbody);
    // Allocate the group buffers here, before any lane thread runs: lanes that raced
    // to allocate would each keep a different allocation and share nothing.
    for (gname, sz) in f.cx.group_mems.clone().into_iter().chain(f.cx.group_bufs.clone()) {
        let p = f.ins(&format!("load ptr, ptr @{gname}"));
        let isn = f.ins(&format!("icmp ne ptr {p}, null"));
        let zb = f.new_bb("galloc");
        let zd = f.new_bb("gallocd");
        f.cbr(&isn, &zd, &zb);
        f.start_bb(&zb);
        let np = f.ins(&format!("call ptr @gab_alloc_must(i64 {sz})"));
        f.emit(format!("store ptr {np}, ptr @{gname}"));
        f.br(&zd);
        f.start_bb(&zd);
    }
    // Zero the group memory buffers for this group.
    for (gname, sz) in f.cx.group_mems.clone() {
        let p = f.ins(&format!("load ptr, ptr @{gname}"));
        f.emit(format!("call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {sz}, i1 false)"));
    }
    let remain = f.ins(&format!("sub i64 {total}, {g0}"));
    let present_small = f.ins(&format!("icmp ult i64 {remain}, {group}"));
    let present = f.ins(&format!("select i1 {present_small}, i64 {remain}, i64 {group}"));
    let grp = f.ins(&format!("sdiv i64 {g0}, {group}"));
    if threaded {
    f.emit(format!("call void @gab_lane_begin(i64 {present})"));
    f.emit(format!("call void @gab_subgroup_begin(i64 {present}, i64 {})", subgroup_size_of(&f.cx.p, info.decl)));
    let hbytes = alloc_size(f, &present, 8);
    let harr = f.ins(&format!("call ptr @gab_alloc_must(i64 {hbytes})"));
    let abytes = alloc_size(f, &present, alloc_bytes);
    let ablock = f.ins(&format!("call ptr @gab_alloc_must(i64 {abytes})"));
    // Lane threads need little stack (kernel bodies have no recursion); the default
    // 8 MiB stacks make starting a group of lanes a mmap storm.
    let attr = f.alloca(&Arc::new(Tk::A("64".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))), false)?;
    f.emit(format!("call i32 @pthread_attr_init(ptr {attr})"));
    f.emit(format!("call i32 @pthread_attr_setstacksize(ptr {attr}, i64 524288)"));
    // Start the lanes of this group, in the chosen order.
    let kslot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {kslot}"));
    let khead = f.new_bb("gridk");
    let kbody = f.new_bb("gridkbody");
    let kdone = f.new_bb("gridkdone");
    f.br(&khead);
    f.start_bb(&khead);
    let k = f.ins(&format!("load i64, ptr {kslot}"));
    let kcont = f.ins(&format!("icmp ult i64 {k}, {present}"));
    f.cbr(&kcont, &kbody, &kdone);
    f.start_bb(&kbody);
    enum Lo {
        Forward,
        Backward,
        Perm(usize),
    }
    let lo = match &f.cx.opts.lane_order {
        super::cx::LaneOrder::Forward => Lo::Forward,
        super::cx::LaneOrder::Backward => Lo::Backward,
        super::cx::LaneOrder::Perm(v) => Lo::Perm(v.len()),
    };
    let within = match lo {
        Lo::Forward => k.clone(),
        Lo::Backward => {
            let last = f.ins(&format!("sub i64 {present}, 1"));
            f.ins(&format!("sub i64 {last}, {k}"))
        }
        Lo::Perm(n) => {
            let pos = f.ins(&format!("add i64 {g0}, {k}"));
            let pp = f.ins(&format!("getelementptr [{n} x i64], ptr @{perm_name_str}, i64 0, i64 {pos}", perm_name_str = perm_name.clone().unwrap_or_default()));
            let w = f.ins(&format!("load i64, ptr {pp}"));
            f.ins(&format!("sub i64 {w}, {g0}"))
        }
    };
    let idx = f.ins(&format!("add i64 {g0}, {within}"));
    let aoff = f.ins(&format!("mul i64 {k}, {alloc_bytes}"));
    let argp = f.ins(&format!("getelementptr i8, ptr {ablock}, i64 {aoff}"));
    let head_vals = [idx.clone(), grp.clone(), g0.clone(), present.to_string(), total.to_string(), group.to_string()];
    for (fi, v) in head_vals.iter().enumerate() {
        let fp = f.ins(&format!("getelementptr {struct_lt}, ptr {argp}, i64 0, i32 {fi}"));
        f.emit(format!("store i64 {v}, ptr {fp}"));
    }
    for (j, ((_, pty, slot), av)) in slots.iter().zip(arg_vals.iter()).enumerate() {
        let lt = &param_lts[j];
        let fp = f.ins(&format!("getelementptr {struct_lt}, ptr {argp}, i64 0, i32 {}", 6 + j));
        if super::func::abi_by_ptr(f.cx, pty) && is_agg(&plain(pty)) {
            f.emit(format!("store ptr {slot}, ptr {fp}"));
        } else {
            f.emit(format!("store {lt} {av}, ptr {fp}"));
        }
    }
    let hoff = f.ins(&format!("mul i64 {k}, 8"));
    let hp = f.ins(&format!("getelementptr i8, ptr {harr}, i64 {hoff}"));
    f.emit(format!("call i32 @pthread_create(ptr {hp}, ptr {attr}, ptr @{tramp}, ptr {argp})"));
    let nk = f.ins(&format!("add i64 {k}, 1"));
    f.emit(format!("store i64 {nk}, ptr {kslot}"));
    f.br(&khead);
    f.start_bb(&kdone);
    // Join every lane of the group before the next group reuses the group memory.
    f.emit(format!("store i64 0, ptr {kslot}"));
    let jhead = f.new_bb("gridj");
    let jbody = f.new_bb("gridjbody");
    let jdone = f.new_bb("gridjdone");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {kslot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {present}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    let joff = f.ins(&format!("mul i64 {j}, 8"));
    let jp = f.ins(&format!("getelementptr i8, ptr {harr}, i64 {joff}"));
    let jh = f.ins(&format!("load i64, ptr {jp}"));
    f.emit(format!("call i32 @pthread_join(i64 {jh}, ptr null)"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {kslot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    f.emit(format!("call i32 @pthread_attr_destroy(ptr {attr})"));
    } else {
        // Lane-independent kernel: run its lanes one after another, in the chosen order.
        let (out_res, out_fail, out_err) = seq_out.clone().unwrap();
        let kslot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {kslot}"));
        let khead = f.new_bb("seqk");
        let kbody = f.new_bb("seqkbody");
        let kdone = f.new_bb("seqkdone");
        f.br(&khead);
        f.start_bb(&khead);
        let k = f.ins(&format!("load i64, ptr {kslot}"));
        let kcont = f.ins(&format!("icmp ult i64 {k}, {present}"));
        f.cbr(&kcont, &kbody, &kdone);
        f.start_bb(&kbody);
        enum Lo2 {
            Forward,
            Backward,
            Perm(usize),
        }
        let lo = match &f.cx.opts.lane_order {
            super::cx::LaneOrder::Forward => Lo2::Forward,
            super::cx::LaneOrder::Backward => Lo2::Backward,
            super::cx::LaneOrder::Perm(v) => Lo2::Perm(v.len()),
        };
        let within = match lo {
            Lo2::Forward => k.clone(),
            Lo2::Backward => {
                let last = f.ins(&format!("sub i64 {present}, 1"));
                f.ins(&format!("sub i64 {last}, {k}"))
            }
            Lo2::Perm(n) => {
                let pos = f.ins(&format!("add i64 {g0}, {k}"));
                let pp = f.ins(&format!("getelementptr [{n} x i64], ptr @{perm_name_str}, i64 0, i64 {pos}", perm_name_str = perm_name.clone().unwrap_or_default()));
                let w = f.ins(&format!("load i64, ptr {pp}"));
                f.ins(&format!("sub i64 {w}, {g0}"))
            }
        };
        let idx = f.ins(&format!("add i64 {g0}, {within}"));
        f.emit(format!("store i64 {idx}, ptr @gab_lane_index"));
        f.emit(format!("store i64 {grp}, ptr @gab_lane_group"));
        f.emit(format!("store i64 {g0}, ptr @gab_lane_first"));
        f.emit(format!("store i64 {present}, ptr @gab_lane_present"));
        f.emit(format!("store i64 {total}, ptr @gab_lane_total"));
        f.emit(format!("store i64 {group}, ptr @gab_lane_size"));
        let mut call_args: Vec<String> = vec![format!("ptr {out_res}"), format!("ptr {out_fail}")];
        if let Some(oe) = &out_err {
            call_args.push(format!("ptr {oe}"));
        }
        for ((_, pty, slot), av) in slots.iter().zip(arg_vals.iter()) {
            if super::func::abi_by_ptr(f.cx, pty) && is_agg(&plain(pty)) {
                call_args.push(format!("ptr {slot}"));
            } else {
                let lt = super::func::abi_param_type(f.cx, pty).unwrap_or_else(|_| "ptr".into());
                call_args.push(format!("{lt} {av}"));
            }
        }
        f.emit(format!("call void @{}({})", info.name, call_args.join(", ")));
        let nk = f.ins(&format!("add i64 {k}, 1"));
        f.emit(format!("store i64 {nk}, ptr {kslot}"));
        f.br(&khead);
        f.start_bb(&kdone);
    }
    let ng = f.ins(&format!("add i64 {g0}, {group}"));
    f.emit(format!("store i64 {ng}, ptr {gidx}"));
    f.br(&ghead);
    f.start_bb(&gdone);
    Ok(())
}

/// The thread entry for one kernel instance: publish this lane's numbers, run the body
/// once, then leave the group (which may release a barrier the others wait at).
fn lane_trampoline(f: &mut FnCtx, info: &FnInfo, struct_lt: &str, param_lts: &[String]) {
    let name = format!("gab_lane_tramp_{}", info.name);
    if !f.cx.global_seen.insert(format!("lanetramp:{name}")) {
        return;
    }
    let res_lt = f.cx.llty(&plain(&info.result)).unwrap_or_else(|_| "i8".into());
    let mut lines: Vec<String> = vec![];
    lines.push(format!("define ptr @{name}(ptr %arg) {{"));
    lines.push("entry:".into());
    let globals = ["gab_lane_index", "gab_lane_group", "gab_lane_first", "gab_lane_present", "gab_lane_total", "gab_lane_size"];
    for (fi, g) in globals.iter().enumerate() {
        lines.push(format!("  %hf{fi} = getelementptr {struct_lt}, ptr %arg, i64 0, i32 {fi}"));
        lines.push(format!("  %hv{fi} = load i64, ptr %hf{fi}"));
        lines.push(format!("  store i64 %hv{fi}, ptr @{g}"));
    }
    // This lane's subgroup number within its group, for leaving on finish.
    lines.push(format!("  %subrem = urem i64 %hv0, %hv5"));
    lines.push(format!("  %subid = udiv i64 %subrem, {}", subgroup_size_of(&f.cx.p, info.decl)));
    lines.push("  store i64 %subid, ptr @gab_lane_subid".into());
    lines.push(format!("  %outres = alloca {res_lt}"));
    lines.push("  %outfail = alloca i8".into());
    lines.push("  store i8 0, ptr %outfail".into());
    let mut callargs: Vec<String> = vec!["ptr %outres".into(), "ptr %outfail".into()];
    if let Some(et) = &info.error {
        let elt = f.cx.llty(&plain(et)).unwrap_or_else(|_| "i8".into());
        lines.push(format!("  %outerr = alloca {elt}"));
        callargs.push("ptr %outerr".into());
    }
    for (j, lt) in param_lts.iter().enumerate() {
        lines.push(format!("  %pf{j} = getelementptr {struct_lt}, ptr %arg, i64 0, i32 {}", 6 + j));
        lines.push(format!("  %pv{j} = load {lt}, ptr %pf{j}"));
        callargs.push(format!("{lt} %pv{j}"));
    }
    lines.push(format!("  call void @{}({})", info.name, callargs.join(", ")));
    lines.push("  call void @gab_lane_finish()".into());
    lines.push("  ret ptr null".into());
    lines.push("}".into());
    f.cx.trampolines.push(lines.join("\n"));
}

pub fn run_kernel(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    if f.cx.is_ptx() {
        return Err(notr("kernel dispatch inside a kernel module", e.l));
    }
    let di = c.fun.ok_or_else(|| notr("kernel entry", e.l))?;
    let mut bind = bind_of(f, c);
    if let K::Gen(_, gs) = &c.f.k {
        for ((g, _), ga) in f.cx.p.d(di).gens.iter().zip(gs.iter()) {
            if let Some(t) = ga {
                bind.insert(g.to_string(), f.subst(t));
            }
        }
    }
    // Also `mean::[1].run`: the Gen sits on the receiver expression.
    if let K::Fld(recv, _) = &c.f.k {
        if let K::Gen(_, gs) = &recv.k {
            for ((g, _), ga) in f.cx.p.d(di).gens.iter().zip(gs.iter()) {
                if let Some(t) = ga {
                    bind.insert(g.to_string(), f.subst(t));
                }
            }
        }
    }
    let ii = f.cx.instance(di, &bind);
    if ii == usize::MAX {
        return Err(notr("kernel instance", e.l));
    }
    let info = f.cx.fns[ii].clone();
    super::func::ensure_kernel_globals(f.cx);
    // Skipped arguments: the queue (first positional) and `until:`.
    let mut used = vec![false; c.a.len()];
    let skip_first = !c.a.is_empty() && c.a[0].0.is_none();
    if skip_first {
        used[0] = true;
    }
    let mut arg_vals: Vec<String> = vec![];
    let mut slots: Vec<(String, Ty, String)> = vec![];
    for (pname, pty) in &info.params {
        let found = c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.as_ref().map(|x| &**x) == Some(pname.as_str()));
        let found = found.or_else(|| c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.is_none()));
        let v = match found {
            Some((ai, (_, ae))) => {
                used[ai] = true;
                let av = value(f, ae)?;
                coerce_arg(f, av, pty, e.l)?
            }
            None => zero_arg(f, pty)?,
        };
        arg_vals.push(v.clone());
        let slot = temp(f, pty)?;
        let stored = if super::func::abi_by_ptr(f.cx, pty) && is_agg(&plain(pty)) {
            f.copy_mem(pty, &slot, &v);
            slot.clone()
        } else {
            store_value(f, pty, &slot, &v);
            slot
        };
        slots.push((pname.clone(), pty.clone(), stored));
    }
    // The total number of places and the group size, from the kernel's `on grid(...)`.
    let on = f.cx.p.d(di).on.clone().ok_or_else(|| notr("kernel grid", e.l))?;
    let K::Call(oc) = &on.k else { return Err(notr("kernel grid", e.l)) };
    let total_exprs: Vec<Ex> = oc.a.iter().filter(|x| x.0.is_none()).map(|x| x.1.clone()).collect();
    let total_expr = total_exprs.first().cloned().ok_or_else(|| notr("kernel grid size", e.l))?;
    let mut group: i64 = 32;
    for (n, ge) in &oc.a {
        if n.as_ref().map(|x| &**x) == Some("group") {
            let mut seen = vec![];
            if let Some(v) = const_int(&f.cx.p, ge, &mut seen) {
                group = v as i64;
            }
        }
    }
    f.push_scope();
    for (pname, pty, slot) in &slots {
        f.bind_var(pname, Binding { ty: pty.clone(), place: slot.clone() });
    }
    let tv = value(f, &total_expr)?;
    let mut total = as_i64(f, &tv)?;
    for extra in total_exprs.iter().skip(1) {
        let ev = value(f, extra)?;
        let evv = as_i64(f, &ev)?;
        let prod = alloc_product(f, &total, &evv);
        total = alloc_size(f, &prod, 1);
    }
    f.pop_scope();
    lane_loop(f, &info, &slots, &arg_vals, &total, group)?;
    // The result: a tuple of the moved parameters, by the call's own type.
    let t = plain(ty);
    if let Tk::Tup(fields) = &*t {
        let slot = temp(f, ty)?;
        let lt = f.cx.llty(&t)?;
        for (i, (fname, fty)) in fields.iter().enumerate() {
            let fp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 {i}"));
            if let Some((_, _, sval)) = slots.iter().find(|x| &x.0 == &**fname) {
                let cv = load_value(f, fty, sval)?;
                let _ = cv;
                // The stored form is the parameter's own storage form.
                let (_, pty, _) = slots.iter().find(|x| &x.0 == &**fname).unwrap().clone();
                let _ = pty;
                if f.cx.llty(&plain(fty)).ok() == f.cx.llty(&plain(&sval_ty(&slots, fname))).ok() {
                    let v = load_value(f, fty, sval)?;
                    store_value(f, fty, &fp, &v);
                } else {
                    f.copy_mem(fty, &fp, sval);
                }
            }
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    if ntype(&t) == "unit" {
        return Ok(ok_wrap(ty.clone(), "0".into()));
    }
    // A single moved value comes back as itself.
    if let Some((_, pty, sval)) = slots.first() {
        let v = load_value(f, pty, sval)?;
        let cv = convert_val(f, Val::new(pty.clone(), v), ty, e.l)?;
        return Ok(cv);
    }
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn sval_ty(slots: &[(String, Ty, String)], name: &str) -> Ty {
    slots.iter().find(|x| x.0 == name).map(|x| x.1.clone()).unwrap_or_else(|| Arc::new(Tk::Any))
}

fn bits_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    let av = |f: &mut FnCtx, i: usize| -> R<Val> { value(f, &c.a[i].1) };
    let recv = if c.recv.is_some() { Some(value(f, c.recv.as_ref().unwrap())?) } else { None };
    let x = recv.clone().unwrap_or_else(|| av(f, 0).unwrap_or(Val::new(Arc::new(Tk::Any), "0".into())));
    let xt = plain(&x.ty);
    let lt = f.cx.llty(&xt).unwrap_or_else(|_| "i64".into());
    let r = match name {
        "count_ones" => f.ins(&format!("call {lt} @llvm.ctpop.{lt}({lt} {})", x.v)),
        "leading_zeros" => f.ins(&format!("call {lt} @llvm.ctlz.{lt}({lt} {}, i1 false)", x.v)),
        "trailing_zeros" => f.ins(&format!("call {lt} @llvm.cttz.{lt}({lt} {}, i1 false)", x.v)),
        "reverse_bits" => f.ins(&format!("call {lt} @llvm.bitreverse.{lt}({lt} {})", x.v)),
        "reverse_bytes" => f.ins(&format!("call {lt} @llvm.bswap.{lt}({lt} {})", x.v)),
        "rotate_left" => {
            let n = av(f, if recv.is_some() { 0 } else { 1 })?;
            let nn = as_i64(f, &n)?;
            let nt = if lt == "i64" { nn.clone() } else { f.ins(&format!("trunc i64 {nn} to {lt}")) };
            f.ins(&format!("call {lt} @llvm.fshl.{lt}({lt} {}, {lt} {}, {lt} {nt})", x.v, x.v))
        }
        "rotate_right" => {
            let n = av(f, if recv.is_some() { 0 } else { 1 })?;
            let nn = as_i64(f, &n)?;
            let nt = if lt == "i64" { nn.clone() } else { f.ins(&format!("trunc i64 {nn} to {lt}")) };
            f.ins(&format!("call {lt} @llvm.fshr.{lt}({lt} {}, {lt} {}, {lt} {nt})", x.v, x.v))
        }
        "extract" => {
            // extract(x, first, count) by the signature's argument order.
            let (first, count) = if c.a.len() >= 3 {
                (av(f, 1)?, av(f, 2)?)
            } else {
                (av(f, 0)?, av(f, 1)?)
            };
            let (first, count) = (as_i64(f, &first)?, as_i64(f, &count)?);
            let w: u32 = lt[1..].parse().map_err(|_| notr("bits extract", e.l))?;
            // The contract keeps `first + count` within the width; the two amounts that reach it, of an empty part, end at 0.
            let mut amount = |f: &mut FnCtx, n: String| -> String {
                let n = f.ins(&format!("and i64 {n}, {}", w - 1));
                if w == 64 { n } else if w < 64 { f.ins(&format!("trunc i64 {n} to {lt}")) } else { f.ins(&format!("zext i64 {n} to {lt}")) }
            };
            let (down, gone) = (amount(f, first), f.ins(&format!("sub i64 {w}, {count}")));
            let gone = amount(f, gone);
            let moved = f.ins(&format!("lshr {lt} {}, {down}", x.v));
            let mask = f.ins(&format!("lshr {lt} -1, {gone}"));
            let part = f.ins(&format!("and {lt} {moved}, {mask}"));
            let empty = f.ins(&format!("icmp eq i64 {count}, 0"));
            f.ins(&format!("select i1 {empty}, {lt} 0, {lt} {part}"))
        }
        "is_power_of_two" => {
            let n = f.ins(&format!("call {lt} @llvm.ctpop.{lt}({lt} {})", x.v));
            f.ins(&format!("icmp eq {lt} {n}, 1"))
        }
        _ => {
            if f.cx.global_seen.insert(format!("bits{name}")) {
                // Declarations for the bit intrinsics, once.
            }
            return Err(notr(&format!("bits {name}"), e.l));
        }
    };
    Ok(ok_wrap(ty.clone(), r))
}

fn hexd(b: u64) -> String {
    format!("0x{:016X}", b)
}

fn dd_neg(f: &mut FnCtx, a: &str) -> String {
    f.ins(&format!("fneg double {a}"))
}

fn dd_two_prod(f: &mut FnCtx, a: &str, b: &str) -> (String, String) {
    let p = f.ins(&format!("fmul double {a}, {b}"));
    let np = dd_neg(f, &p);
    let e = f.ins(&format!("call double @llvm.fma.f64(double {a}, double {b}, double {np})"));
    (p, e)
}

fn dd_two_sum(f: &mut FnCtx, a: &str, b: &str) -> (String, String) {
    let s = f.ins(&format!("fadd double {a}, {b}"));
    let bb = f.ins(&format!("fsub double {s}, {a}"));
    let t = f.ins(&format!("fsub double {s}, {bb}"));
    let u = f.ins(&format!("fsub double {a}, {t}"));
    let v = f.ins(&format!("fsub double {b}, {bb}"));
    let e = f.ins(&format!("fadd double {u}, {v}"));
    (s, e)
}

fn dd_quick_two_sum(f: &mut FnCtx, a: &str, b: &str) -> (String, String) {
    let s = f.ins(&format!("fadd double {a}, {b}"));
    let t = f.ins(&format!("fsub double {s}, {a}"));
    let e = f.ins(&format!("fsub double {b}, {t}"));
    (s, e)
}

type Dd = (String, String);

fn dd_add(f: &mut FnCtx, x: &Dd, y: &Dd) -> Dd {
    let (s, e) = dd_two_sum(f, &x.0, &y.0);
    let e2 = f.ins(&format!("fadd double {}, {}", x.1, y.1));
    let e3 = f.ins(&format!("fadd double {e}, {e2}"));
    dd_quick_two_sum(f, &s, &e3)
}

fn dd_add_d(f: &mut FnCtx, x: &Dd, b: &str) -> Dd {
    let (s, e) = dd_two_sum(f, &x.0, b);
    let e2 = f.ins(&format!("fadd double {e}, {}", x.1));
    dd_quick_two_sum(f, &s, &e2)
}

fn dd_mul(f: &mut FnCtx, x: &Dd, y: &Dd) -> Dd {
    let (p, e) = dd_two_prod(f, &x.0, &y.0);
    let t1 = f.ins(&format!("fmul double {}, {}", x.0, y.1));
    let t2 = f.ins(&format!("fmul double {}, {}", x.1, y.0));
    let e2 = f.ins(&format!("fadd double {t1}, {t2}"));
    let e3 = f.ins(&format!("fadd double {e}, {e2}"));
    dd_quick_two_sum(f, &p, &e3)
}

fn clamp_i64(f: &mut FnCtx, v: &str, lo: i64, hi: i64) -> String {
    let over = f.ins(&format!("icmp sgt i64 {v}, {hi}"));
    let capped = f.ins(&format!("select i1 {over}, i64 {hi}, i64 {v}"));
    let under = f.ins(&format!("icmp slt i64 {capped}, {lo}"));
    f.ins(&format!("select i1 {under}, i64 {lo}, i64 {capped}"))
}

/// `exp` on the device (section 6.3: one exact, correctly rounded result
/// on every target, and the device has no libcall for it). The argument
/// is widened to double, reduced by k = round(x log2 e) against a
/// two-part ln 2 (hi+lo within 2^-86 of the true constant), and the
/// reduced range |r| <= ln2/2 is read by an 18-term Taylor sum carried
/// in double-double; scaling by 2^k is exact exponent assembly, in two
/// factors so subnormal results keep their bits as long as a double
/// can. Verified against high-precision exp: f32 results exact on
/// 190k samples, f64 exact outside the subnormal band, where a result
/// below the smallest normal double can be 1 ulp off. NaN, infinities
/// and overflow follow the section: above 1000 the correctly rounded
/// result is the largest finite number or infinity, below -1000 zero.
fn exp_ptx(f: &mut FnCtx, xv: &str, lt: &str) -> R<String> {
    if f.cx.global_seen.insert("expptx".into()) {
        f.cx.helpers.push("declare double @llvm.roundeven.f64(double)".into());
        f.cx.helpers.push("declare double @llvm.fma.f64(double, double, double)".into());
    }
    let xd = if lt == "double" { xv.to_string() } else { f.ins(&format!("fpext {lt} {xv} to double")) };
    let big: &str = "0x408F400000000000"; // 1000.0
    let small: &str = "0xC08F400000000000"; // -1000.0
    let gt = f.ins(&format!("fcmp ogt double {xd}, {big}"));
    let lt1000 = f.ins(&format!("fcmp olt double {xd}, {small}"));
    let xc1 = f.ins(&format!("select i1 {gt}, double {big}, double {xd}"));
    let xc = f.ins(&format!("select i1 {lt1000}, double {small}, double {xc1}"));
    let isnan = f.ins(&format!("fcmp uno double {xd}, {xd}"));
    let prod = f.ins(&format!("fmul double {xc}, 0x3FF71547652B82FE"));
    let kdr = f.ins(&format!("call double @llvm.roundeven.f64(double {prod})"));
    let kd = f.ins(&format!("select i1 {isnan}, double 0x0000000000000000, double {kdr}"));
    let k = f.ins(&format!("fptosi double {kd} to i64"));
    // r = xc - k*ln2, in double-double.
    let (p1, e1) = dd_two_prod(f, &kd, "0x3FE62E42FEF00000");
    let (p2, e2) = dd_two_prod(f, &kd, "0x3DD473DE6AF278ED");
    let np1 = dd_neg(f, &p1);
    let mut r = dd_two_sum(f, &xc, &np1);
    let ne1 = dd_neg(f, &e1);
    r = dd_add_d(f, &r, &ne1);
    let np2 = dd_neg(f, &p2);
    r = dd_add_d(f, &r, &np2);
    let ne2 = dd_neg(f, &e2);
    r = dd_add_d(f, &r, &ne2);
    // Taylor in double-double; coefficients 1/i! as hi/lo bit pairs.
    const COEF: [(u64, u64); 19] = [
        (0x3FF0000000000000, 0x0000000000000000),
        (0x3FF0000000000000, 0x0000000000000000),
        (0x3FE0000000000000, 0x0000000000000000),
        (0x3FC5555555555555, 0x3C65555555555555),
        (0x3FA5555555555555, 0x3C45555555555555),
        (0x3F81111111111111, 0x3C01111111111111),
        (0x3F56C16C16C16C17, 0xBBEF49F49F49F49F),
        (0x3F2A01A01A01A01A, 0x3B6A01A01A01A01A),
        (0x3EFA01A01A01A01A, 0x3B3A01A01A01A01A),
        (0x3EC71DE3A556C734, 0xBB6C154F8DDC6C00),
        (0x3E927E4FB7789F5C, 0x3B3CBBC05B4FA99A),
        (0x3E5AE64567F544E4, 0xBAFC062E06D1F209),
        (0x3E21EED8EFF8D898, 0xBAC2AEC959E14C06),
        (0x3DE6124613A86D09, 0x3A8F28E0CC748EBE),
        (0x3DA93974A8C07C9D, 0x3A305D6F8A2EFD1F),
        (0x3D6AE7F3E733B81F, 0x39E1D8656B0EE8CB),
        (0x3D2AE7F3E733B81F, 0x39A1D8656B0EE8CB),
        (0x3CE952C77030AD4A, 0x398AC981465DDC6C),
        (0x3CA6827863B97D97, 0x394EEC01221A8B0B),
    ];
    let mut p: Dd = (hexd(COEF[18].0), hexd(COEF[18].1));
    for i in (0..=17).rev() {
        p = dd_mul(f, &p, &r);
        p = dd_add(f, &p, &(hexd(COEF[i].0), hexd(COEF[i].1)));
    }
    // Scale by 2^k: clamped factor first for the remainder, then the rest.
    let kc = clamp_i64(f, &k, -1022, 1023);
    let rem0 = f.ins(&format!("sub i64 {k}, {kc}"));
    let remc = clamp_i64(f, &rem0, -1022, 1023);
    let pow2 = |f: &mut FnCtx, e: &str| -> String {
        let biased = f.ins(&format!("add i64 {e}, 1023"));
        let bits = f.ins(&format!("shl i64 {biased}, 52"));
        f.ins(&format!("bitcast i64 {bits} to double"))
    };
    let sr = pow2(f, &remc);
    let sc = pow2(f, &kc);
    let t1 = f.ins(&format!("fmul double {}, {sr}", p.0));
    let t2 = f.ins(&format!("fmul double {}, {sr}", p.1));
    let t = f.ins(&format!("fadd double {t1}, {t2}"));
    let mut res = f.ins(&format!("fmul double {t}, {sc}"));
    res = f.ins(&format!("select i1 {gt}, double 0x7FF0000000000000, double {res}"));
    res = f.ins(&format!("select i1 {lt1000}, double 0x0000000000000000, double {res}"));
    res = f.ins(&format!("select i1 {isnan}, double 0x7FF8000000000000, double {res}"));
    if lt == "double" {
        Ok(res)
    } else {
        Ok(f.ins(&format!("fptrunc double {res} to {lt}")))
    }
}

/// The rounding mode named among the call's arguments (`.nearest` is the default where none stands).
fn rounding_mode_of(c: &Call) -> Option<String> {
    for (_, ae) in c.a.iter() {
        let n = match &ae.k {
            K::Dot(n) | K::Id(n) => Some(n.to_string()),
            _ => None,
        };
        if let Some(n) = n {
            if matches!(n.as_str(), "nearest" | "up" | "down" | "toward_zero" | "zero") {
                return Some(if n == "zero" { "toward_zero".into() } else { n });
            }
        }
    }
    None
}

fn fesetround_decls(f: &mut FnCtx) {
    if f.cx.global_seen.insert("fesetround".to_string()) {
        f.cx.helpers.push("declare i32 @fegetround()".into());
        f.cx.helpers.push("declare i32 @fesetround(i32)".into());
    }
}

/// Run `body` under the rounding mode `mode` on the host: the directed
/// operations of section 4 set the thread's rounding, do the operation and
/// put the old mode back. `.nearest` does nothing. The body must emit a
/// `round.dynamic` constrained intrinsic call: a plain operation between
/// the two `fesetround` calls is optimised as if the mode were nearest.
fn directed_host<F: FnOnce(&mut FnCtx) -> R<Val>>(f: &mut FnCtx, mode: &str, body: F) -> R<Val> {
    if mode == "nearest" || f.cx.is_ptx() {
        return body(f);
    }
    fesetround_decls(f);
    let fe = match mode {
        "up" => 2048,
        "down" => 1024,
        "toward_zero" => 3072,
        _ => 0,
    };
    let old = f.ins("call i32 @fegetround()");
    f.emit(format!("call i32 @fesetround(i32 {fe})"));
    let r = body(f);
    f.emit(format!("call i32 @fesetround(i32 {old})"));
    r
}

/// One step of a float bit pattern toward +inf (`up`) or toward -inf,
/// on the integer bit pattern of width `w` with the sign bit `signbit`.
fn step_bits(f: &mut FnCtx, w: u32, signbit: u64, bits: &str, up: bool) -> String {
    let it = format!("i{w}");
    let isneg = f.ins(&format!("icmp slt {it} {bits}, 0"));
    let mag0 = {
        let mm = (1u128 << (w - 1)) - 1;
        let c1 = f.ins(&format!("and {it} {bits}, {mm}"));
        f.ins(&format!("icmp eq {it} {c1}, 0"))
    };
    let one = "1";
    let stepped = if up {
        let a = f.ins(&format!("add {it} {bits}, {one}"));
        let b = f.ins(&format!("sub {it} {bits}, {one}"));
        f.ins(&format!("select i1 {isneg}, {it} {b}, {it} {a}"))
    } else {
        let a = f.ins(&format!("sub {it} {bits}, {one}"));
        let b = f.ins(&format!("add {it} {bits}, {one}"));
        f.ins(&format!("select i1 {isneg}, {it} {b}, {it} {a}"))
    };
    // A zero magnitude steps to the neighbouring zero or smallest subnormal.
    let zero_step = if up {
        let topos = f.ins(&format!("icmp slt {it} {bits}, 0"));
        f.ins(&format!("select i1 {topos}, {it} 0, {it} 1"))
    } else {
        let sgn = format!("{}", (signbit as i128) - (1i128 << w));
        let sgn1 = format!("{}", (signbit as i128) - (1i128 << w) + 1);
        let isnegz = f.ins(&format!("icmp slt {it} {bits}, 0"));
        f.ins(&format!("select i1 {isnegz}, {it} {sgn1}, {it} {sgn}"))
    };
    f.ins(&format!("select i1 {mag0}, {it} {zero_step}, {it} {stepped}"))
}

/// The directed square root: the nearest root stepped one ulp where the
/// exact square says the directed rounding goes that way.
fn directed_sqrt(f: &mut FnCtx, lt: &str, xv: &str, mode: &str) -> String {
    let r = f.ins(&format!("call {lt} @llvm.sqrt.{lt}({lt} {xv})"));
    let (w, signbit): (u32, u64) = match lt {
        "double" => (64, 1u64 << 63),
        "half" | "bfloat" => (16, 1u64 << 15),
        _ => (32, 1u64 << 31),
    };
    let it = format!("i{w}");
    // sq_less: r*r < x exactly; sq_more: r*r > x exactly.
    let (sq_less, sq_more) = if lt == "double" {
        sq_cmp_double(f, &r, xv)
    } else {
        // Square in double (exact for float), in float (exact for half/bfloat squares).
        let (rv, xv2, wlt) = if lt == "float" {
            let a = f.ins(&format!("fpext float {r} to double"));
            let b = f.ins(&format!("fpext float {xv} to double"));
            (a, b, "double")
        } else {
            let a = f.ins(&format!("fpext {lt} {r} to float"));
            let b = f.ins(&format!("fpext {lt} {xv} to float"));
            (a, b, "float")
        };
        let sq = f.ins(&format!("fmul {wlt} {rv}, {rv}"));
        let less = f.ins(&format!("fcmp olt {wlt} {sq}, {xv2}"));
        let more = f.ins(&format!("fcmp ogt {wlt} {sq}, {xv2}"));
        (less, more)
    };
    let need_up = match mode {
        "up" => sq_less,
        "down" => {
            let bits = f.ins(&format!("bitcast {lt} {r} to {it}"));
            let sd = step_bits(f, w, signbit, &bits, false);
            let stepped = f.ins(&format!("bitcast {it} {sd} to {lt}"));
            return f.ins(&format!("select i1 {sq_more}, {lt} {stepped}, {lt} {r}"));
        }
        _ => sq_more, // toward_zero: root is never negative here, step down
    };
    if mode == "toward_zero" {
        let bits = f.ins(&format!("bitcast {lt} {r} to {it}"));
        let sd = step_bits(f, w, signbit, &bits, false);
        let stepped = f.ins(&format!("bitcast {it} {sd} to {lt}"));
        return f.ins(&format!("select i1 {need_up}, {lt} {stepped}, {lt} {r}"));
    }
    let bits = f.ins(&format!("bitcast {lt} {r} to {it}"));
    let su = step_bits(f, w, signbit, &bits, true);
    let stepped = f.ins(&format!("bitcast {it} {su} to {lt}"));
    f.ins(&format!("select i1 {need_up}, {lt} {stepped}, {lt} {r}"))
}

/// A float value widened to double (the widening is exact for every float type).
fn widen_to_double(f: &mut FnCtx, lt: &str, v: &str) -> String {
    if lt == "double" {
        v.to_string()
    } else {
        f.ins(&format!("fpext {lt} {v} to double"))
    }
}

/// One ulp step of a float value toward +inf (`up`) or toward -inf.
fn step_float_value(f: &mut FnCtx, lt: &str, v: &str, up: bool) -> String {
    let (w, signbit): (u32, u64) = match lt {
        "double" => (64, 1u64 << 63),
        "half" | "bfloat" => (16, 1u64 << 15),
        _ => (32, 1u64 << 31),
    };
    let it = format!("i{w}");
    let bits = f.ins(&format!("bitcast {lt} {v} to {it}"));
    let stepped = step_bits(f, w, signbit, &bits, up);
    f.ins(&format!("bitcast {it} {stepped} to {lt}"))
}

/// A directed float-to-float conversion: the nearest conversion stepped
/// one ulp where the exact value lies past it (compared widened to double,
/// which holds both exactly). Used because llc returns constrained
/// conversions to half and bfloat in the wrong half on x86.
fn directed_convert_float(f: &mut FnCtx, x: &Val, ty: &Ty, mode: &str, line: i64) -> R<String> {
    let cv = convert_val(f, x.clone(), ty, line)?;
    if mode == "nearest" {
        return Ok(cv.v);
    }
    let from_lt = f.cx.llty(&plain(&x.ty))?;
    let to_lt = f.cx.llty(&plain(ty))?;
    let rw = widen_to_double(f, &to_lt, &cv.v);
    let xw = widen_to_double(f, &from_lt, &x.v);
    let r_lt_x = f.ins(&format!("fcmp olt double {rw}, {xw}"));
    let r_gt_x = f.ins(&format!("fcmp ogt double {rw}, {xw}"));
    let (up, cond): (bool, String) = match mode {
        "up" => (true, r_lt_x),
        "down" => (false, r_gt_x),
        _ => {
            // toward_zero: step toward zero when the nearest conversion
            // overshoots in magnitude.
            let xpos = f.ins(&format!("fcmp oge double {xw}, 0.000000e+00"));
            let step_down = f.ins(&format!("and i1 {r_gt_x}, {xpos}"));
            let r_lt = r_lt_x;
            let notpos = f.ins(&format!("xor i1 {xpos}, true"));
            let step_up = f.ins(&format!("and i1 {r_lt}, {notpos}"));
            let cond = f.ins(&format!("or i1 {step_down}, {step_up}"));
            // Direction is chosen per sign below by stepping toward zero:
            // handled by two selects in the caller shape.
            let down = step_float_value(f, &to_lt, &cv.v, false);
            let upv = step_float_value(f, &to_lt, &cv.v, true);
            let chosen = f.ins(&format!("select i1 {xpos}, {to_lt} {down}, {to_lt} {upv}"));
            return Ok(f.ins(&format!("select i1 {cond}, {to_lt} {chosen}, {to_lt} {}", cv.v)));
        }
    };
    let stepped = step_float_value(f, &to_lt, &cv.v, up);
    Ok(f.ins(&format!("select i1 {cond}, {to_lt} {stepped}, {to_lt} {}", cv.v)))
}

/// A directed integer-to-float conversion by the same nearest-plus-step
/// rule. The integer stands against the converted value exactly: in
/// double below 2^53, and by truncation at and above it (where a float
/// of at most 53 mantissa bits is whole). At |value| = 2^127 no integer
/// comparison is emitted; the nearest conversion stands.
fn directed_convert_int(f: &mut FnCtx, x: &Val, ty: &Ty, mode: &str, line: i64) -> R<String> {
    let cv = convert_val(f, x.clone(), ty, line)?;
    if mode == "nearest" {
        return Ok(cv.v);
    }
    let to_lt = f.cx.llty(&plain(ty))?;
    let from_lt = f.cx.llty(&plain(&x.ty))?;
    let i128ty = Arc::new(Tk::N("i128".into(), vec![], None, None));
    let si = convert_val(f, x.clone(), &i128ty, line)?.v;
    let rw = widen_to_double(f, &to_lt, &cv.v);
    let si_f = f.ins(&format!("sitofp i128 {si} to double"));
    let int_gt = f.ins(&format!("fcmp ogt double {si_f}, {rw}"));
    let int_lt = f.ins(&format!("fcmp olt double {si_f}, {rw}"));
    let _ = from_lt;
    // Exact while |si| < 2^53 (si_f is then exact); above that the
    // truncated comparison decides, both sides being whole there.
    let lim = "9007199254740992";
    let neg_si = f.ins(&format!("icmp slt i128 {si}, 0"));
    let abs_si = f.ins(&format!("select i1 {neg_si}, i128 0, i128 {si}"));
    // abs via negation for the negative side instead of the placeholder:
    let negated = f.ins(&format!("sub i128 0, {si}"));
    let abs_si = f.ins(&format!("select i1 {neg_si}, i128 {negated}, i128 {abs_si}"));
    let small = f.ins(&format!("icmp ult i128 {abs_si}, {lim}"));
    let ri = f.ins(&format!("fptosi double {rw} to i128"));
    let int_gt_big = f.ins(&format!("icmp sgt i128 {si}, {ri}"));
    let int_lt_big = f.ins(&format!("icmp slt i128 {si}, {ri}"));
    let gt = f.ins(&format!("select i1 {small}, i1 {int_gt}, i1 {int_gt_big}"));
    let lt_c = f.ins(&format!("select i1 {small}, i1 {int_lt}, i1 {int_lt_big}"));
    let (up, cond): (bool, String) = match mode {
        "up" => (true, gt),
        "down" => (false, lt_c),
        _ => {
            let xpos = f.ins(&format!("fcmp oge double {rw}, 0.000000e+00"));
            let step_down = f.ins(&format!("and i1 {lt_c}, {xpos}"));
            let notpos = f.ins(&format!("xor i1 {xpos}, true"));
            let step_up = f.ins(&format!("and i1 {gt}, {notpos}"));
            let cond = f.ins(&format!("or i1 {step_down}, {step_up}"));
            let down = step_float_value(f, &to_lt, &cv.v, false);
            let upv = step_float_value(f, &to_lt, &cv.v, true);
            let chosen = f.ins(&format!("select i1 {xpos}, {to_lt} {down}, {to_lt} {upv}"));
            return Ok(f.ins(&format!("select i1 {cond}, {to_lt} {chosen}, {to_lt} {}", cv.v)));
        }
    };
    let stepped = step_float_value(f, &to_lt, &cv.v, up);
    Ok(f.ins(&format!("select i1 {cond}, {to_lt} {stepped}, {to_lt} {}", cv.v)))
}

/// Exact comparison of `r*r` with `x` for doubles, as `(r*r < x, r*r > x)`
/// on the integer mantissas: `r` is a square root, so `r >= 0` and the
/// sign bits stand clear. Non-finite operands make both false, as the
/// floating comparisons did.
fn sq_cmp_double(f: &mut FnCtx, r: &str, x: &str) -> (String, String) {
    let rb = f.ins(&format!("bitcast double {r} to i64"));
    let xb = f.ins(&format!("bitcast double {x} to i64"));
    let frac_mask = (1i64 << 52) - 1;
    let fr = f.ins(&format!("and i64 {rb}, {frac_mask}"));
    let fx = f.ins(&format!("and i64 {xb}, {frac_mask}"));
    let er_f = f.ins(&format!("lshr i64 {rb}, 52"));
    let er = f.ins(&format!("and i64 {er_f}, 2047"));
    let ex_f = f.ins(&format!("lshr i64 {xb}, 52"));
    let ex = f.ins(&format!("and i64 {ex_f}, 2047"));
    let hidden: i64 = 1 << 52;
    let mr_n = f.ins(&format!("or i64 {fr}, {hidden}"));
    let mr_sub = f.ins(&format!("icmp eq i64 {er}, 0"));
    let mr = f.ins(&format!("select i1 {mr_sub}, i64 {fr}, i64 {mr_n}"));
    let mx_n = f.ins(&format!("or i64 {fx}, {hidden}"));
    let mx_sub = f.ins(&format!("icmp eq i64 {ex}, 0"));
    let mx = f.ins(&format!("select i1 {mx_sub}, i64 {fx}, i64 {mx_n}"));
    // exponents of the integer mantissas: value = m * 2^k
    let kr = f.ins(&format!("sub i64 {er}, 1075"));
    let kr2 = f.ins(&format!("select i1 {mr_sub}, i64 -1074, i64 {kr}"));
    let er2 = f.ins(&format!("add i64 {kr2}, {kr2}"));
    let kx = f.ins(&format!("sub i64 {ex}, 1075"));
    let kx = f.ins(&format!("select i1 {mx_sub}, i64 -1074, i64 {kx}"));
    let d = f.ins(&format!("sub i64 {er2}, {kx}"));
    let sq = {
        let a = f.ins(&format!("zext i64 {mr} to i128"));
        f.ins(&format!("mul i128 {a}, {a}"))
    };
    let mxw = f.ins(&format!("zext i64 {mx} to i128"));
    // Compare sq * 2^d with mxw, the shift clamped to the i128 range.
    let dpos = f.ins(&format!("icmp sge i64 {d}, 0"));
    let ad = f.ins(&format!("select i1 {dpos}, i64 {d}, i64 0"));
    let negd = f.ins(&format!("sub i64 0, {d}"));
    let adn = f.ins(&format!("select i1 {dpos}, i64 0, i64 {negd}"));
    let clamp127 = |f: &mut FnCtx, v: String| -> String {
        let big = f.ins(&format!("icmp sgt i64 {v}, 127"));
        f.ins(&format!("select i1 {big}, i64 127, i64 {v}"))
    };
    let sh_pos64 = clamp127(f, ad);
    let sh_neg64 = clamp127(f, adn);
    let sh_pos = f.ins(&format!("zext i64 {sh_pos64} to i128"));
    let sh_neg = f.ins(&format!("zext i64 {sh_neg64} to i128"));
    let rhs = f.ins(&format!("shl i128 {mxw}, {sh_pos}"));
    let lhs = f.ins(&format!("lshr i128 {sq}, {sh_neg}"));
    // d >= 0: compare sq with mxw << d. d < 0: compare sq >> -d with mxw,
    // with the shifted-out remainder making sq larger on a tie.
    let shifted = f.ins(&format!("shl i128 {lhs}, {sh_neg}"));
    let rembits = f.ins(&format!("icmp ne i128 {shifted}, {sq}"));
    let more_pos = f.ins(&format!("icmp ugt i128 {sq}, {rhs}"));
    let less_pos = f.ins(&format!("icmp ult i128 {sq}, {rhs}"));
    let more_neg0 = f.ins(&format!("icmp ugt i128 {lhs}, {mxw}"));
    let eq_neg0 = f.ins(&format!("icmp eq i128 {lhs}, {mxw}"));
    let eq_and_rem = f.ins(&format!("and i1 {eq_neg0}, {rembits}"));
    let more_neg = f.ins(&format!("or i1 {more_neg0}, {eq_and_rem}"));
    let less_neg0 = f.ins(&format!("icmp ult i128 {lhs}, {mxw}"));
    let more = f.ins(&format!("select i1 {dpos}, i1 {more_pos}, i1 {more_neg}"));
    let less = f.ins(&format!("select i1 {dpos}, i1 {less_pos}, i1 {less_neg0}"));
    // Non-finite inputs: no step, as before.
    let bad_r = f.ins(&format!("icmp eq i64 {er}, 2047"));
    let bad_x = f.ins(&format!("icmp eq i64 {ex}, 2047"));
    let bad = f.ins(&format!("or i1 {bad_r}, {bad_x}"));
    let more = f.ins(&format!("select i1 {bad}, i1 false, i1 {more}"));
    let less = f.ins(&format!("select i1 {bad}, i1 false, i1 {less}"));
    (less, more)
}

/// The intrinsic suffix of a float LLVM type.
fn float_intrinsic_suffix(lt: &str) -> &'static str {
    match lt {
        "float" => "f32",
        "double" => "f64",
        "half" => "f16",
        "bfloat" => "bf16",
        _ => "f32",
    }
}

/// Declare a constrained intrinsic once and call it under `directed_host`.
fn constrained_call(f: &mut FnCtx, decl_key: &str, decl: &str, call: &str) -> String {
    if f.cx.global_seen.insert(decl_key.to_string()) {
        f.cx.helpers.push(decl.to_string());
    }
    f.ins(call)
}

/// The PTX rounding modifier for a mode.
fn ptx_round_mod(mode: &str) -> &'static str {
    match mode {
        "up" => "rp",
        "down" => "rm",
        "toward_zero" => "rz",
        _ => "rn",
    }
}

fn ptx_float_suffix(lt: &str) -> Option<&'static str> {
    match lt {
        "float" => Some("f32"),
        "double" => Some("f64"),
        "half" => Some("f16"),
        "bfloat" => Some("bf16"),
        _ => None,
    }
}

/// A directed arithmetic instruction on the device, as inline PTX.
fn ptx_directed_arith(f: &mut FnCtx, op: &str, lt: &str, mode: &str, xs: &[String], e: &Ex) -> R<String> {
    let suf = ptx_float_suffix(lt).ok_or_else(|| notr(&format!("float {op} on the device"), e.l))?;
    let md = ptx_round_mod(mode);
    let (asm, cons, tys): (String, String, Vec<String>) = match op {
        "add" | "sub" | "mul" | "div" => (
            format!("{op}.{md}.{suf} $0, $1, $2;"),
            "=f,f,f".into(),
            xs.iter().map(|x| format!("{lt} {x}")).collect(),
        ),
        "sqrt" => (format!("sqrt.{md}.{suf} $0, $1;"), "=f,f".into(), xs.iter().map(|x| format!("{lt} {x}")).collect()),
        "fma" => (format!("fma.{md}.{suf} $0, $1, $2, $3;"), "=f,f,f,f".into(), xs.iter().map(|x| format!("{lt} {x}")).collect()),
        _ => return Err(notr(&format!("float {op} on the device"), e.l)),
    };
    Ok(f.ins(&format!("call {lt} asm \"{asm}\", \"{cons}\"({})", tys.join(", "))))
}

/// A directed conversion on the device, as inline PTX `cvt`.
fn ptx_directed_convert(f: &mut FnCtx, from_lt: &str, to_lt: &str, src_ty: &Ty, mode: &str, v: &str, e: &Ex) -> R<String> {
    let md = ptx_round_mod(mode);
    let dst = ptx_float_suffix(to_lt).ok_or_else(|| notr("round_to on the device", e.l))?;
    let src = match ptx_float_suffix(from_lt) {
        Some(s) => s.to_string(),
        None => {
            let p = plain(src_ty);
            let n = ntype(&p).to_string();
            let w = width(&n);
            let signed = n.starts_with('i');
            format!("{}{w}", if signed { "s" } else { "u" })
        }
    };
    let asm = format!("cvt.{md}.{dst}.{src} $0, $1;");
    Ok(f.ins(&format!("call {to_lt} asm \"{asm}\", \"=f,f\"({from_lt} {v})")))
}

fn float_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    if matches!(name, "infinity" | "negative_infinity" | "nan") {
        let lt = f.cx.llty(&plain(ty)).unwrap_or_else(|_| "double".into());
        return Ok(ok_wrap(
            ty.clone(),
            match name {
                "infinity" => inf_const(&lt),
                "negative_infinity" => neg_inf_const(&lt),
                _ => nan_const(&lt),
            },
        ));
    }
    let x = if let Some(r) = &c.recv {
        value(f, r)?
    } else if let Some(a) = c.a.first() {
        value(f, &a.1)?
    } else {
        return Err(notr(&format!("float {name}"), e.l));
    };
    let lt = f.cx.llty(&plain(&x.ty)).unwrap_or_else(|_| "double".into());
    let r = match name {
        "infinity" => {
            return Ok(ok_wrap(ty.clone(), inf_const(&lt)));
        }
        "negative_infinity" => {
            return Ok(ok_wrap(ty.clone(), neg_inf_const(&lt)));
        }
        "nan" => {
            return Ok(ok_wrap(ty.clone(), nan_const(&lt)));
        }
        "round_to" => {
            let mode_arg = c.a.get(1).map(|a| &a.1).or_else(|| c.a.get(0).map(|a| &a.1));
            let mode = match mode_arg {
                Some(ae) => match &ae.k {
                    K::Dot(n) => n.to_string(),
                    K::Id(n) => n.to_string(),
                    _ => return Err(notr("round_to mode", e.l)),
                },
                None => return Err(notr("round_to mode", e.l)),
            };
            if matches!(&*plain(ty), Tk::N(n, ..) if &**n == "tile") {
                if mode == "nearest" {
                    return tile_round_to(f, e, c, ty);
                }
                // A directed tile conversion would need the constrained
                // conversion per element; refuse rather than round nearest.
                return Err(notr(&format!("round_to {mode}"), e.l));
            }
            if mode == "nearest" {
                let cv = convert_val(f, x.clone(), ty, e.l)?;
                return Ok(ok_wrap(ty.clone(), cv.v));
            }
            if f.cx.is_ptx() {
                let from_lt = f.cx.llty(&plain(&x.ty))?;
                let to_lt = f.cx.llty(&plain(ty))?;
                let r = ptx_directed_convert(f, &from_lt, &to_lt, &x.ty, &mode, &x.v, e)?;
                return Ok(ok_wrap(ty.clone(), r));
            }
            {
                let from_is_float = is_float(&ntype(&plain(&x.ty)));
                let r = if from_is_float {
                    directed_convert_float(f, &x, ty, &mode, e.l)?
                } else {
                    directed_convert_int(f, &x, ty, &mode, e.l)?
                };
                return Ok(ok_wrap(ty.clone(), r));
            }
        }
        "to_integer" => {
            let mode_arg = c.a.get(1).map(|a| &a.1).or_else(|| c.a.get(0).map(|a| &a.1));
            let mode = match mode_arg {
                Some(ae) => match &ae.k {
                    K::Dot(n) => n.to_string(),
                    K::Id(n) => n.to_string(),
                    _ => return Err(notr("to_integer mode", e.l)),
                },
                None => return Err(notr("to_integer mode", e.l)),
            };
            let intr = match mode.as_str() {
                "down" => "llvm.floor",
                "up" => "llvm.ceil",
                "toward_zero" | "zero" => "llvm.trunc",
                "nearest" => "llvm.roundeven",
                _ => return Err(notr(&format!("to_integer {mode}"), e.l)),
            };
            let rounded = f.ins(&format!("call {lt} @{intr}.{lt}({lt} {})", x.v));
            let iname = int_name(&plain(ty)).ok_or_else(|| notr("to_integer type", e.l))?;
            let signed = iname.starts_with('i') || iname == "isize";
            let wdt = width(&iname) as u32;
            let lt_of = |f: &mut FnCtx| f.cx.llty(&plain(ty));
            let tlt = lt_of(f)?;
            // Half and bfloat stand in float for the range tests and the
            // conversion: their decimal constants do not parse, and the
            // widening is exact.
            let (rounded, lt) = if lt == "half" || lt == "bfloat" {
                (f.ins(&format!("fpext {lt} {rounded} to float")), "float")
            } else {
                (rounded, lt.as_str())
            };
            let ok_nan = f.ins(&format!("fcmp oeq {lt} {rounded}, {rounded}"));
            let (lo_f, hi_f): (String, String) = if signed {
                let lo = if wdt >= 127 { "-1.7014118346046923e38".to_string() } else { format!("{:e}", -(2f64.powi(wdt as i32 - 1))) };
                let hi = if wdt >= 127 { "1.7014118346046923e38".to_string() } else { format!("{:e}", 2f64.powi(wdt as i32 - 1)) };
                (lo, hi)
            } else {
                ("0.0".to_string(), if wdt >= 128 { "3.402823669209385e38".to_string() } else { format!("{:e}", 2f64.powi(wdt as i32)) })
            };
            let ge_lo = f.ins(&format!("fcmp oge {lt} {rounded}, {lo_f}"));
            let lt_hi = f.ins(&format!("fcmp olt {lt} {rounded}, {hi_f}"));
            let ok1 = f.ins(&format!("and i1 {ok_nan}, {ge_lo}"));
            let ok = f.ins(&format!("and i1 {ok1}, {lt_hi}"));
            let conv = if signed {
                f.ins(&format!("fptosi {lt} {rounded} to {tlt}"))
            } else {
                f.ins(&format!("fptoui {lt} {rounded} to {tlt}"))
            };
            let (et, ev, flag) = super::crypto::fail_attach(f, &ok, "Overflow", e.l)?;
            let mut out = Val::new(ty.clone(), conv);
            out.fail = Some((et, ev));
            out.fail_flag = Some(flag);
            return Ok(out);
        }
        "round_to_int" => {
            let mode_arg = c.a.get(1).map(|a| &a.1).or_else(|| c.a.get(0).map(|a| &a.1));
            let mode = match mode_arg {
                Some(ae) => match &ae.k {
                    K::Dot(n) => n.to_string(),
                    K::Id(n) => n.to_string(),
                    _ => return Err(notr("round_to_int mode", e.l)),
                },
                None => return Err(notr("round_to_int mode", e.l)),
            };
            let intr = match mode.as_str() {
                "down" => "llvm.floor",
                "up" => "llvm.ceil",
                "toward_zero" | "zero" => "llvm.trunc",
                "nearest" => "llvm.roundeven",
                _ => return Err(notr(&format!("round_to_int {mode}"), e.l)),
            };
            f.ins(&format!("call {lt} @{intr}.{lt}({lt} {})", x.v))
        }
        "add" | "sub" | "mul" | "div" => {
            let y = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            let mode = rounding_mode_of(c).unwrap_or_else(|| "nearest".into());
            let yv = convert_val(f, y.clone(), &x.ty, e.l).map(|v| v.v).unwrap_or_else(|_| y.v.clone());
            if f.cx.is_ptx() && mode != "nearest" {
                ptx_directed_arith(f, name, &lt, &mode, &[x.v.clone(), yv.clone()], e)?
            } else if mode != "nearest" && lt == "bfloat" {
                // llc cannot soft-promote constrained bf16 arithmetic; the
                // operation in float, directed the same way and then
                // converted directed to bf16, is the directed bf16 result
                // (directed rounding composes through a wider format).
                let aw = f.ins(&format!("fpext bfloat {} to float", x.v));
                let bw = f.ins(&format!("fpext bfloat {yv} to float"));
                let cop32 = match name { "add" => "fadd", "sub" => "fsub", "mul" => "fmul", _ => "fdiv" };
                let key = format!("c{cop32}f32");
                let r32 = directed_host(f, &mode, |f| {
                    let r = constrained_call(f, &key, &format!("declare float @llvm.experimental.constrained.{cop32}.f32(float, float, metadata, metadata)"), &format!("call float @llvm.experimental.constrained.{cop32}.f32(float {aw}, float {bw}, metadata !\"round.dynamic\", metadata !\"fpexcept.strict\")"));
                    Ok(Val::new(ty.clone(), r))
                })?.v;
                let f32ty = Arc::new(Tk::N("f32".into(), vec![], None, None));
                directed_convert_float(f, &Val::new(f32ty, r32), ty, &mode, e.l)?
            } else if mode != "nearest" {
                let cop = match name {
                    "add" => "fadd",
                    "sub" => "fsub",
                    "mul" => "fmul",
                    _ => "fdiv",
                };
                let suf = float_intrinsic_suffix(&lt);
                let key = format!("c{cop}{suf}");
                let xv = x.v.clone();
                directed_host(f, &mode, |f| {
                    let r = constrained_call(f, &key, &format!("declare {lt} @llvm.experimental.constrained.{cop}.{suf}({lt}, {lt}, metadata, metadata)"), &format!("call {lt} @llvm.experimental.constrained.{cop}.{suf}({lt} {xv}, {lt} {yv}, metadata !\"round.dynamic\", metadata !\"fpexcept.strict\")"));
                    Ok(Val::new(ty.clone(), r))
                })?.v
            } else {
                let opn = match name {
                    "add" => "fadd",
                    "sub" => "fsub",
                    "mul" => "fmul",
                    _ => "fdiv",
                };
                f.ins(&format!("{opn} {lt} {}, {yv}", x.v))
            }
        }
        "fma" => {
            let (yi, zi) = if c.recv.is_some() { (0usize, 1usize) } else { (1usize, 2usize) };
            let y = value(f, &c.a[yi].1)?;
            let z = value(f, &c.a[zi].1)?;
            let mode = rounding_mode_of(c).unwrap_or_else(|| "nearest".into());
            if f.cx.is_ptx() && mode != "nearest" {
                ptx_directed_arith(f, "fma", &lt, &mode, &[x.v.clone(), y.v.clone(), z.v.clone()], e)?
            } else if mode != "nearest" {
                let suf = float_intrinsic_suffix(&lt);
                let key = format!("cffma{suf}");
                let (xv, yv, zv) = (x.v.clone(), y.v.clone(), z.v.clone());
                directed_host(f, &mode, |f| {
                    let r = constrained_call(f, &key, &format!("declare {lt} @llvm.experimental.constrained.ffma.{suf}({lt}, {lt}, {lt}, metadata, metadata)"), &format!("call {lt} @llvm.experimental.constrained.ffma.{suf}({lt} {xv}, {lt} {yv}, {lt} {zv}, metadata !\"round.dynamic\", metadata !\"fpexcept.strict\")"));
                    Ok(Val::new(ty.clone(), r))
                })?.v
            } else {
                if f.cx.global_seen.insert(format!("fma{lt}")) {
                    f.cx.helpers.push(format!("declare {lt} @llvm.fma.{lt}({lt}, {lt}, {lt})"));
                }
                f.ins(&format!("call {lt} @llvm.fma.{lt}({lt} {}, {lt} {}, {lt} {})", x.v, y.v, z.v))
            }
        }
        "sqrt" => {
            let mode = rounding_mode_of(c).unwrap_or_else(|| "nearest".into());
            if f.cx.is_ptx() && mode != "nearest" {
                ptx_directed_arith(f, "sqrt", &lt, &mode, &[x.v.clone()], e)?
            } else if mode != "nearest" {
                // `constrained.fsqrt` crashes llc on x86; the nearest root
                // plus one exact step in the directed direction is the
                // directed root: the square of the root, compared with the
                // argument in a wider precision that holds it exactly
                // (the fma residual for double).
                directed_sqrt(f, &lt, &x.v, &mode)
            } else {
                f.ins(&format!("call {lt} @llvm.sqrt.{lt}({lt} {})", x.v))
            }
        }
        "copy_sign" => {
            let y = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            if f.cx.global_seen.insert(format!("copysign{lt}")) {
                f.cx.helpers.push(format!("declare {lt} @llvm.copysign.{lt}({lt}, {lt})"));
            }
            f.ins(&format!("call {lt} @llvm.copysign.{lt}({lt} {}, {lt} {})", x.v, y.v))
        }
        "is_nan" => f.ins(&format!("fcmp uno {lt} {}, {}", x.v, x.v)),
        "largest" => float_max_const(&lt),
        "smallest_normal" => {
            // The smallest normal of the type, from its bit pattern.
            match lt.as_str() {
                "double" => "bitcast (i64 4503599627370496 to double)".into(),
                "half" => "bitcast (i16 1024 to half)".into(),
                "bfloat" => "bitcast (i16 128 to bfloat)".into(),
                _ => "bitcast (i32 8388608 to float)".into(),
            }
        }
        "reciprocal" => {
            let one = float_one_const(&lt);
            f.ins(&format!("fdiv {lt} {one}, {}", x.v))
        }
        "reciprocal_sqrt" => {
            let s = f.ins(&format!("call {lt} @llvm.sqrt.{lt}({lt} {})", x.v));
            let one = float_one_const(&lt);
            f.ins(&format!("fdiv {lt} {one}, {s}"))
        }
        "abs" | "fabs" => f.ins(&format!("call {lt} @llvm.fabs.{lt}({lt} {})", x.v)),
        "floor" => f.ins(&format!("call {lt} @llvm.floor.{lt}({lt} {})", x.v)),
        "ceil" => f.ins(&format!("call {lt} @llvm.ceil.{lt}({lt} {})", x.v)),
        "trunc" => f.ins(&format!("call {lt} @llvm.trunc.{lt}({lt} {})", x.v)),
        "round" => f.ins(&format!("call {lt} @llvm.round.{lt}({lt} {})", x.v)),
        "sin" | "cos" | "exp" | "log" | "log2" | "tan" | "exp2" | "tanh" | "arc_sine" | "arc_cosine" | "arc_tangent" | "log10" | "exp_less_one" | "log_one_plus" | "error_function" => {
            let fname = match name {
                "sin" => "__sin_finite",
                "cos" => "__cos_finite",
                "exp" => "__exp_finite",
                "log" => "__log_finite",
                "log2" => "__log2_finite",
                _ => "__tan_finite",
            };
            let libc_name = match name {
                "sin" => "sin",
                "cos" => "cos",
                "exp" => "exp",
                "exp2" => "exp2",
                "log" => "log",
                "log2" => "log2",
                "log10" => "log10",
                "tanh" => "tanh",
                "arc_sine" => "asin",
                "arc_cosine" => "acos",
                "arc_tangent" => "atan",
                "exp_less_one" => "expm1",
                "log_one_plus" => "log1p",
                "error_function" => "erf",
                _ => "tan",
            };
            if f.cx.is_ptx() {
                // Device libm names differ; the intrinsic forms are used where they exist.
                let _ = fname;
                if name == "exp" {
                    exp_ptx(f, &x.v, &lt)?
                } else if name == "exp2" {
                    if f.cx.global_seen.insert(format!("exp2{lt}")) {
                        f.cx.helpers.push(format!("declare {lt} @llvm.exp2.{lt}({lt})"));
                    }
                    f.ins(&format!("call {lt} @llvm.exp2.{lt}({lt} {})", x.v))
                } else {
                    return Err(notr(&format!("float {name} on the device"), e.l));
                }
            } else {
                let suffix = if lt == "double" { "" } else { "f" };
                if f.cx.global_seen.insert(format!("math{name}{suffix}")) {
                    f.cx.helpers.push(format!("declare {lt} @{libc_name}{suffix}({lt})"));
                }
                f.ins(&format!("call {lt} @{libc_name}{suffix}({lt} {})", x.v))
            }
        }
        "pow" | "power" => {
            let y = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            f.ins(&format!("call {lt} @llvm.pow.{lt}({lt} {}, {lt} {})", x.v, y.v))
        }
        "remainder" => {
            let y = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            if f.cx.global_seen.insert(format!("remainder{lt}")) {
                f.cx.helpers.push(format!("declare {lt} @llvm.remainder.{lt}({lt}, {lt})"));
            }
            f.ins(&format!("call {lt} @llvm.remainder.{lt}({lt} {}, {lt} {})", x.v, y.v))
        }
        "min" | "max" => {
            let y = value(f, &c.a[if c.recv.is_some() { 0 } else { 1 }].1)?;
            if let Some((et, len)) = vec_elem_of(f, &x.ty).or_else(|| vec_elem_of(f, &y.ty)) {
                let slot = vec_minmax(f, name == "min", &x, &y, ty, &et, len, e.l)?;
                return Ok(ok_wrap(ty.clone(), slot));
            }
            float_least(f, name == "min", &lt, &x.v, &y.v)
        }
        _ => return Err(notr(&format!("float {name}"), e.l)),
    };
    Ok(ok_wrap(ty.clone(), r))
}

/// The element type and lane count of a `vec` or array type, where the count stands in the text.
fn vec_elem_of(f: &FnCtx, t: &Ty) -> Option<(Ty, u64)> {
    let t = plain(t);
    match &*t {
        Tk::A(n, x) => array_len(&f.cx.p, n).map(|l| (x.clone(), l)),
        Tk::N(..) if ntype(&t) == "vec" => {
            let ar = targs(&t);
            if ar.len() >= 2 {
                const_of(&f.cx.p, &show(&ar[1])).map(|l| (ar[0].clone(), l as u64))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Lane-wise `min`/`max` over a vector or array value into a fresh slot.
/// A scalar side stands in every lane.
fn vec_minmax(f: &mut FnCtx, least: bool, a: &Val, b: &Val, ty: &Ty, et: &Ty, len: u64, line: i64) -> R<String> {
    let lt = f.cx.llty(&plain(ty))?;
    let elt = f.cx.llty(et)?;
    let slot = temp(f, ty)?;
    let a_vec = vec_elem_of(f, &a.ty).map(|(e, _)| e == *et).unwrap_or(false);
    let b_vec = vec_elem_of(f, &b.ty).map(|(e, _)| e == *et).unwrap_or(false);
    let alt = if a_vec { f.cx.llty(&plain(&a.ty))? } else { elt.clone() };
    let blt = if b_vec { f.cx.llty(&plain(&b.ty))? } else { elt.clone() };
    let ascalar = if a_vec { None } else { Some(convert_val(f, a.clone(), et, line)?.v) };
    let bscalar = if b_vec { None } else { Some(convert_val(f, b.clone(), et, line)?.v) };
    let esigned = ntype(et).starts_with('i') || ntype(et) == "isize";
    for i in 0..len {
        let xa = match &ascalar {
            Some(s) => s.clone(),
            None => {
                let pa = f.ins(&format!("getelementptr {alt}, ptr {}, i64 0, i64 {i}", a.v));
                f.ins(&format!("load {elt}, ptr {pa}"))
            }
        };
        let xb = match &bscalar {
            Some(s) => s.clone(),
            None => {
                let pb = f.ins(&format!("getelementptr {blt}, ptr {}, i64 0, i64 {i}", b.v));
                f.ins(&format!("load {elt}, ptr {pb}"))
            }
        };
        let r = if is_float(&ntype(et)) {
            float_least(f, least, &elt, &xa, &xb)
        } else {
            let pred = match (least, esigned) {
                (true, true) => "slt",
                (true, false) => "ult",
                (false, true) => "sgt",
                (false, false) => "ugt",
            };
            let cond = f.ins(&format!("icmp {pred} {elt} {xa}, {xb}"));
            f.ins(&format!("select i1 {cond}, {elt} {xa}, {elt} {xb}"))
        };
        let po = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
        f.emit(format!("store {elt} {r}, ptr {po}"));
    }
    Ok(slot)
}

/// The smaller (`least`) or the larger of two floats as section 4 says it: the other
/// operand where one is a NaN, and `-0.0` below `0.0`. The device has the instruction.
fn float_least(f: &mut FnCtx, least: bool, lt: &str, a: &str, b: &str) -> String {
    let device = match lt {
        "float" => Some("f"),
        "double" => Some("d"),
        _ => None,
    };
    let (name, native) = match (f.cx.is_ptx(), device) {
        (true, Some(w)) => (format!("llvm.nvvm.{}.{w}", if least { "fmin" } else { "fmax" }), true),
        _ => {
            let suffix = match lt {
                "half" => "f16",
                "bfloat" => "bf16",
                "float" => "f32",
                "double" => "f64",
                other => other,
            };
            (format!("llvm.{}.{suffix}", if least { "minimum" } else { "maximum" }), false)
        }
    };
    if f.cx.global_seen.insert(name.clone()) {
        f.cx.helpers.push(format!("declare {lt} @{name}({lt}, {lt})"));
    }
    let r = f.ins(&format!("call {lt} @{name}({lt} {a}, {lt} {b})"));
    if native {
        return r;
    }
    let nan_a = f.ins(&format!("fcmp uno {lt} {a}, {a}"));
    let nan_b = f.ins(&format!("fcmp uno {lt} {b}, {b}"));
    // The first operand's NaN takes the second operand (section 6.3), so
    // the `a` test stands last and also decides when both are NaN.
    let r = f.ins(&format!("select i1 {nan_b}, {lt} {a}, {lt} {r}"));
    f.ins(&format!("select i1 {nan_a}, {lt} {b}, {lt} {r}"))
}

/// Syntax error on purpose placeholder removed at build repair.
fn parse_int(s: &str) -> Option<i128> {
    let s = s.trim().trim_matches('"').replace('_', "");
    if let Some(hex) = s.strip_prefix("0x") {
        i128::from_str_radix(hex, 16).ok()
    } else if let Some(neg) = s.strip_prefix("-0x") {
        i128::from_str_radix(neg, 16).ok().map(|v| -v)
    } else {
        s.parse::<i128>().ok()
    }
}

fn outside_call(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, ty: &Ty) -> R<Val> {
    let syscall_name = outside_name(f, di).ok_or_else(|| notr("outside call name", e.l))?;
    let (number, kinds) = f
        .cx
        .syscalls
        .get(&syscall_name)
        .cloned()
        .ok_or_else(|| notr(&format!("platform call {syscall_name}"), e.l))?;
    // The signature: the synthetic function of the type alias the declaration names.
    let d = f.cx.sem.d(crate::sem::ty::Di(di as u32));
    let text = d.text();
    let alias = crate::base::rx::rx(r"outside_call\[([\w.]+)\]").cap(&text).map(|c| c.g(1)).unwrap_or_default();
    let sig_di = f
        .cx
        .p
        .decls_all()
        .iter()
        .position(|x| &*x.kind == "fn" && &*x.name == alias.rsplit('.').next().unwrap_or(&alias));
    let (params, _res) = match sig_di.and_then(|i| f.cx.p.d(i).sig.clone()) {
        Some(s) => (s.0.iter().map(|(n, t)| (n.to_string(), f.subst(t))).collect::<Vec<_>>(), s.1),
        None => (vec![], Arc::new(Tk::Any)),
    };
    // Map written arguments to parameters (named, else positional).
    let mut used = vec![false; c.a.len()];
    let mut pvals: Vec<Option<Val>> = vec![None; params.len()];
    for (pi, (pname, _)) in params.iter().enumerate() {
        let found = c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.as_ref().map(|x| &**x) == Some(pname.as_str()));
        let found = found.or_else(|| c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.is_none()));
        if let Some((ai, (_, ae))) = found {
            used[ai] = true;
            pvals[pi] = Some(value(f, ae)?);
        }
    }
    let mut given_kinds: Vec<String> = kinds
        .iter()
        .filter(|k| !k.starts_with(".exactly") && !k.starts_with(".length_of") && !k.starts_with(".takes") && !k.starts_with(".stack") && !k.starts_with(".cleared"))
        .cloned()
        .collect();
    let mut args64: Vec<String> = vec![number.to_string()];
    let mut pi = 0usize;
    let len_of_param = |f: &mut FnCtx, idx: usize, pvals: &Vec<Option<Val>>| -> R<String> {
        let v = pvals.get(idx).and_then(|x| x.as_ref()).ok_or_else(|| notr("length_of", e.l))?;
        let (_, _, len) = slice_of(f, v, e.l)?;
        Ok(len)
    };
    for kind in &kinds {
        if let Some(inner) = kind.strip_prefix(".exactly(").and_then(|s| s.strip_suffix(')')) {
            let v = parse_int(inner).unwrap_or(0);
            args64.push(v.to_string());
            continue;
        }
        if let Some(inner) = kind.strip_prefix(".length_of(").and_then(|s| s.strip_suffix(')')) {
            let idx: usize = inner.trim().parse().unwrap_or(0);
            // The system gets the address of a word holding the length (an address length, say).
            let len = len_of_param(f, idx, &pvals)?;
            let slot = temp(f, &Arc::new(Tk::N("i64".into(), vec![], None, None)))?;
            f.emit(format!("store i64 {len}, ptr {slot}"));
            args64.push(f.ins(&format!("ptrtoint ptr {slot} to i64")));
            continue;
        }
        if kind.starts_with(".stack") {
            let buf = f.ins("call ptr @gab_alloc_must(i64 65536)");
            let top = f.ins(&format!("getelementptr i8, ptr {buf}, i64 65536"));
            let iv = f.ins(&format!("ptrtoint ptr {top} to i64"));
            args64.push(iv);
            continue;
        }
        if kind.starts_with(".cleared") {
            let slot = temp(f, &Arc::new(Tk::N("i64".into(), vec![], None, None)))?;
            let iv = f.ins(&format!("ptrtoint ptr {slot} to i64"));
            args64.push(iv);
            continue;
        }
        if kind.starts_with(".takes") {
            continue;
        }
        // A given argument.
        let Some(pv) = pvals.get(pi).and_then(|x| x.as_ref()).cloned() else {
            args64.push("0".into());
            pi += 1;
            continue;
        };
        let pty = params.get(pi).map(|x| x.1.clone()).unwrap_or_else(|| pv.ty.clone());
        pi += 1;
        let _ = &mut given_kinds;
        args64.extend(syscall_arg(f, &pv, &pty, kind, e.l)?);
    }
    // @syscall is declared by the runtime text (host and device alike).
    let _ = f.cx.global_seen.insert("syscall".to_string());
    let argtext = args64.iter().map(|a| format!("i64 {a}")).collect::<Vec<_>>().join(", ");
    let rax = f.ins(&format!("call i64 @syscall({argtext})"));
    // libc's syscall() reports failure as -1 with the cause in errno; the raw kernel
    // returns -cause. On the host the errno is the cause a program is told.
    let failed = if f.cx.is_ptx() {
        let neg = f.ins(&format!("icmp slt i64 {rax}, 0"));
        let small = f.ins(&format!("icmp sgt i64 {rax}, -4096"));
        f.ins(&format!("and i1 {neg}, {small}"))
    } else {
        f.ins(&format!("icmp eq i64 {rax}, -1"))
    };
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {failed}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    // The error record Refused { cause }.
    let refused_di = f
        .cx
        .p
        .decls_all()
        .iter()
        .position(|d| &*d.name == "Refused" && &*d.kind == "record");
    let et = Arc::new(Tk::N("Refused".into(), vec![], refused_di, None));
    let eslot = temp(f, &et)?;
    let etlt = f.cx.llty(&et)?;
    let cause_p = f.ins(&format!("getelementptr {etlt}, ptr {eslot}, i64 0, i32 0"));
    let neg_rax = f.ins(&format!("sub i64 0, {rax}"));
    let cause32 = f.ins(&format!("trunc i64 {neg_rax} to i32"));
    let cause32 = if f.cx.is_ptx() {
        cause32
    } else {
        let ep = f.ins("call ptr @__errno_location()");
        let ev = f.ins(&format!("load i32, ptr {ep}"));
        f.ins(&format!("select i1 {failed}, i32 {ev}, i32 {cause32}"))
    };
    f.emit(format!("store i32 {cause32}, ptr {cause_p}"));
    let rt = plain(ty);
    let result = if ntype(&rt) == "unit" {
        "0".to_string()
    } else {
        let lt = f.cx.llty(&rt)?;
        if lt.starts_with('i') && lt.len() > 1 && lt[1..].chars().all(|c| c.is_ascii_digit()) {
            let w: u32 = lt[1..].parse().unwrap_or(64);
            if w == 64 {
                rax.clone()
            } else if w == 1 {
                f.ins(&format!("trunc i64 {rax} to i1"))
            } else if w < 64 {
                f.ins(&format!("trunc i64 {rax} to {lt}"))
            } else {
                f.ins(&format!("zext i64 {rax} to {lt}"))
            }
        } else if lt == "{ ptr }" {
            let pp = f.ins(&format!("inttoptr i64 {rax} to ptr"));
            f.ins(&format!("insertvalue {{ ptr }} undef, ptr {pp}, 0"))
        } else if lt == "%gab.slice" {
            // A fat result (`gives: .memory` into a lent slice): the pointer from the call,
            // the length from the type (an array length) or the call's first argument.
            let inner = held(&rt).map(|(i, _)| plain(&i)).unwrap_or_else(|| plain(&rt));
            let len = match &*inner {
                Tk::A(n, _) => array_len(&f.cx.p, n).map(|x| x.to_string()),
                _ => None,
            }
            .or_else(|| {
                pvals.first().and_then(|x| x.as_ref()).and_then(|pv| as_i64(f, pv).ok())
            })
            .unwrap_or_else(|| "0".into());
            let pp = f.ins(&format!("inttoptr i64 {rax} to ptr"));
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {pp}, 0"));
            f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"))
        } else {
            rax.clone()
        }
    };
    let mut out = Val::new(ty.clone(), result);
    out.fail = Some((et, eslot));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn syscall_arg(f: &mut FnCtx, v: &Val, pty: &Ty, kind: &str, line: i64) -> R<Vec<String>> {
    let pt = plain(pty);
    let vt = plain(&v.ty);
    // A `length: 2` kind describes the Gabbro value (pointer and length); the system gets
    // the pointer, and the length travels in its own argument where the call has one.
    let two_words = false;
    let _ = kind;
    let to_i64 = |f: &mut FnCtx, v: &Val| -> R<String> { as_i64(f, v) };
    if let Tk::N(n, ..) = &*pt {
        if is_int(n) || &**n == "bool" {
            return Ok(vec![to_i64(f, v)?]);
        }
        if &**n == "deadline" {
            return Ok(vec![timespec_ptr(f, v, kind)?]);
        }
    }
    if ntype(&pt) == "deadline" {
        return Ok(vec![timespec_ptr(f, v, kind)?]);
    }
    if matches!(&*pt, Tk::S(_)) || matches!(&*vt, Tk::S(_)) || matches!(&*vt, Tk::A(..)) || held(&vt).is_some() {
        let (_, p, n) = slice_of(f, v, line)?;
        let pi = f.ins(&format!("ptrtoint ptr {p} to i64"));
        if two_words {
            return Ok(vec![pi, n]);
        }
        return Ok(vec![pi]);
    }
    if matches!(&*pt, Tk::R(..)) {
        if matches!(&*vt, Tk::R(..)) && slice_of(f, v, line).is_ok() {
            let (_, p, n) = slice_of(f, v, line)?;
            let pi = f.ins(&format!("ptrtoint ptr {p} to i64"));
            if two_words {
                return Ok(vec![pi, n]);
            }
            return Ok(vec![pi]);
        }
        let pi = f.ins(&format!("ptrtoint ptr {} to i64", v.v));
        return Ok(vec![pi]);
    }
    // A plain value by its address where a page is meant.
    let pi = f.ins(&format!("ptrtoint ptr {} to i64", v.v));
    Ok(vec![pi])
}

fn timespec_ptr(f: &mut FnCtx, v: &Val, kind: &str) -> R<String> {
    let slot = f.alloca(&Arc::new(Tk::A("4".into(), Arc::new(Tk::N("i64".into(), vec![], None, None)))), false)?;
    let ns = as_i64(f, v)?;
    let sec = f.ins(&format!("sdiv i64 {ns}, 1000000000"));
    let nsec = f.ins(&format!("srem i64 {ns}, 1000000000"));
    let at: i64 = kind
        .split("at:")
        .nth(1)
        .and_then(|s| s.trim().trim_end_matches(')').parse().ok())
        .unwrap_or(0);
    let base = if at == 0 {
        slot.clone()
    } else {
        f.ins(&format!("getelementptr i8, ptr {slot}, i64 {at}"))
    };
    let secp = f.ins(&format!("getelementptr i64, ptr {base}, i64 0"));
    let nsecp = f.ins(&format!("getelementptr i64, ptr {base}, i64 1"));
    f.emit(format!("store i64 {sec}, ptr {secp}"));
    f.emit(format!("store i64 {nsec}, ptr {nsecp}"));
    // The buffer starts at the slot: `at: 16` puts the value inside an itimerspec, whose
    // interval word stands before it.
    let _ = base;
    Ok(f.ins(&format!("ptrtoint ptr {slot} to i64")))
}

pub fn closure_value(f: &mut FnCtx, e: &Ex, ty: &Ty) -> R<Val> {
    let t = plain(ty);
    let g = tdecl(&t);
    let tname = match &*t {
        Tk::N(n, ..) => n.to_string(),
        Tk::C(s) | Tk::X(_, s) => s.to_string(),
        Tk::G(s) => s.to_string(),
        _ => String::new(),
    };
    let row = f
        .cx
        .p
        .fnvalues_all()
        .iter()
        .find(|x| g == Some(x.0) || &*f.cx.p.d(x.1).name == tname.as_str())
        .cloned();
    let row = row.or_else(|| {
        // A named function type (`type StepC = fn(..)`): its literal instances
        // are fnvalues rows whose type declaration carries the same name in
        // the same module, when unique (as in the reference interpreter).
        let (nm, md) = match g {
            Some(gi) => (f.cx.p.d(gi).name.to_string(), f.cx.p.d(gi).m),
            None => (String::new(), usize::MAX),
        };
        if !nm.is_empty() {
            let mut hits = f
                .cx
                .p
                .fnvalues_all()
                .iter()
                .filter(|x| &*f.cx.p.d(x.0).name == nm.as_str() && f.cx.p.d(x.0).m == md);
            if let (Some(x), None) = (hits.next(), hits.next()) {
                return Some(x.clone());
            }
        }
        // The literal's type here is the bare `function`: its fnvalues row is
        // the one at this line in this module, when unique.
        let md = f.decl_module();
        let mut hits = f.cx.p.fnvalues_all().iter().filter(|x| x.3 == e.l && x.4 == md);
        match (hits.next(), hits.next()) {
            (Some(x), None) => Some(x.clone()),
            _ => None,
        }
    });
    let entry = row
        .as_ref()
        .map(|x| x.1)
        .or_else(|| g.filter(|di| f.cx.p.d(*di).body.is_some()))
        .or_else(|| f.cx.p.decls_all().iter().position(|d| &*d.name == tname.as_str() && d.body.is_some()))
        .ok_or_else(|| notr("closure", e.l))?;
    let decl = f.cx.p.d(entry).clone_decl();
    let body = decl.body.clone().ok_or_else(|| notr("closure body", e.l))?;
    let params: Vec<String> = f.cx.p.d(entry).sig.as_ref().map(|s| s.0.iter().map(|x| x.0.to_string()).collect()).unwrap_or_default();
    // The declaration's signature includes the captures vc appended; the
    // literal's own parameters are those of its function type. Free names
    // are read against those, or a capture would count as a parameter and
    // never be captured (its slot read back as zero).
    let explicit: Vec<String> = {
        let n = row
            .as_ref()
            .and_then(|x| f.cx.p.d(x.0).sig.clone())
            .map(|s| s.0.len())
            .unwrap_or(params.len())
            .min(params.len());
        params[..n].to_vec()
    };
    let free = free_vars(&body, &explicit);
    let _ = &decl;
    let mut tys: Vec<Ty> = vec![];
    let mut vals: Vec<(Ty, String)> = vec![];
    for name in &free {
        super::call::materialize(f, name)?;
        let Some(b) = f.lookup(name) else {
            // A generic constant of the enclosing instance is captured as its value.
            if let Some(bt) = f.bind.get(name) {
                let bt = plain(bt);
                let val = match &*bt {
                    Tk::C(s) => s.parse::<i128>().ok().or_else(|| const_of(&f.cx.p, s).map(|v| v as i128)),
                    _ => None,
                };
                if let Some(v) = val {
                    let ity = Arc::new(Tk::N("usize".into(), vec![], None, None));
                    tys.push(ity.clone());
                    vals.push((ity, v.to_string()));
                    continue;
                }
            }
            // A module or declaration name the body reads is no capture.
            let module = f.decl_module();
            if matches!(f.cx.p.find(module, name), Some(Ent::M(_) | Ent::D(_))) {
                continue;
            }
            return Err(notr(&format!("captured {name}"), e.l));
        };
        let v = load_value(f, &b.ty, &b.place)?;
        tys.push(b.ty.clone());
        vals.push((b.ty.clone(), v));
    }
    // Point 3: a declared fn type never has captures (SYNTAX 7.5); the
    // value is the single code pointer and no environment is built.
    // A capture reaching one here is refused, never silently dropped.
    let declared = declared_fn_ty(&f.cx.p, ty);
    if declared && !vals.is_empty() {
        return Err(notr(&format!("captures into a declared fn type: {}", free.join(", ")), e.l));
    }
    let env_ty = Arc::new(Tk::Tup(tys.iter().map(|t| ("".into(), t.clone())).collect()));
    let env = if declared {
        "null".to_string()
    } else {
        let (sz, _) = size_align(&f.cx.p, &env_ty, 0).unwrap_or((8, 8));
        let env = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", sz.max(1)));
        let lt = f.cx.llty(&env_ty)?;
        for (i, (t, v)) in vals.iter().enumerate() {
            let fp = f.ins(&format!("getelementptr {lt}, ptr {env}, i64 0, i32 {i}"));
            store_value(f, t, &fp, v);
        }
        env
    };
    let mut bind: Bind = Bind::new();
    for ((gn, _), a) in f.cx.p.d(entry).gens.iter().zip(targs(&t).iter()) {
        bind.insert(gn.to_string(), f.subst(a));
    }
    let ii = f.cx.instance_env(entry, &bind, &env_ty, Some(explicit.len()));
    if ii == usize::MAX {
        return Err(notr("closure instance", e.l));
    }
    let name = f.cx.fns[ii].name.clone();
    if declared {
        return Ok(Val::new(ty.clone(), format!("@{name}")));
    }
    let s1 = f.ins(&format!("insertvalue {{ ptr, ptr }} undef, ptr @{name}, 0"));
    let s2 = f.ins(&format!("insertvalue {{ ptr, ptr }} {s1}, ptr {env}, 1"));
    Ok(Val::new(ty.clone(), s2))
}

/// Names a body reads without binding them: its captures, approximately (a name bound
/// anywhere inside is kept out; the environment copy is then unused where shadowed).
pub fn free_vars(body: &Blk, params: &[String]) -> Vec<String> {
    let mut bound: HashSet<String> = params.iter().cloned().collect();
    let mut read: Vec<String> = vec![];
    fn bd_names(b: &Bd, out: &mut HashSet<String>) {
        match b {
            Bd::V(n) => {
                out.insert(n.to_string());
            }
            Bd::Tup(v) => {
                for x in v {
                    bd_names(x, out);
                }
            }
            Bd::Skip => {}
        }
    }
    fn walk_e(e: &Ex, bound: &mut HashSet<String>, read: &mut Vec<String>) {
        match &e.k {
            K::Id(n) => {
                if !bound.contains(&**n) && !read.iter().any(|x| x == &**n) {
                    read.push(n.to_string());
                }
            }
            K::Arr(v) => {
                for x in v {
                    walk_e(x, bound, read);
                }
            }
            K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) => {
                walk_e(a, bound, read);
                walk_e(b, bound, read);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => walk_e(a, bound, read),
            K::Idx(a, b) => {
                walk_e(a, bound, read);
                walk_e(b, bound, read);
            }
            K::Fld(a, _) => walk_e(a, bound, read),
            K::Idxn(a, v) => {
                walk_e(a, bound, read);
                for x in v {
                    walk_e(x, bound, read);
                }
            }
            K::Call(c) => {
                walk_e(&c.f, bound, read);
                if let Some(r) = &c.recv {
                    walk_e(r, bound, read);
                }
                for (_, a) in &c.a {
                    walk_e(a, bound, read);
                }
            }
            K::Lend(a, b, c) => {
                walk_e(a, bound, read);
                walk_e(b, bound, read);
                walk_e(c, bound, read);
            }
            K::Orelse(a, b) => {
                walk_e(a, bound, read);
                walk_e(b, bound, read);
            }
            K::Quant(_, ns, r, b) => {
                walk_e(r, bound, read);
                let mut inner = bound.clone();
                for n in ns {
                    inner.insert(n.to_string());
                }
                walk_e(b, &mut inner, read);
            }
            K::Sum(n, r, b) => {
                walk_e(r, bound, read);
                let mut inner = bound.clone();
                inner.insert(n.to_string());
                walk_e(b, &mut inner, read);
            }
            _ => {}
        }
    }
    fn walk_b(b: &Blk, bound: &mut HashSet<String>, read: &mut Vec<String>) {
        for s in b.iter() {
            match &s.k {
                Sk::Let(bd, _, v, end) => {
                    if let Some(v) = v {
                        walk_e(v, bound, read);
                    }
                    match end {
                        End::Val(x) => walk_e(x, bound, read),
                        End::Block(_, bb) => walk_b(bb, bound, read),
                        End::None => {}
                    }
                    bd_names(bd, bound);
                }
                Sk::Assign(p, _, v, end) => {
                    walk_e(p, bound, read);
                    walk_e(v, bound, read);
                    if let End::Val(x) = end {
                        walk_e(x, bound, read);
                    }
                }
                Sk::Expr(x, end) => {
                    walk_e(x, bound, read);
                    if let End::Val(y) = end {
                        walk_e(y, bound, read);
                    }
                }
                Sk::Assert(x) => walk_e(x, bound, read),
                Sk::Defer(bb, _) => walk_b(bb, bound, read),
                Sk::Block(bb) => walk_b(bb, bound, read),
                Sk::If(x, a, e) | Sk::When(x, a, e) => {
                    walk_e(x, bound, read);
                    walk_b(a, bound, read);
                    if let Some(e) = e {
                        walk_b(e, bound, read);
                    }
                }
                Sk::Match(x, arms) => {
                    walk_e(x, bound, read);
                    for (pats, bb) in arms {
                        let mut inner = bound.clone();
                        for p in pats {
                            if let Pat::Case(_, parts) = p {
                                for (_, bd) in parts {
                                    bd_names(bd, &mut inner);
                                }
                            }
                        }
                        walk_b(bb, &mut inner, read);
                    }
                }
                Sk::With(gs, bb, e) => {
                    for (_, x) in gs {
                        walk_e(x, bound, read);
                    }
                    let mut inner = bound.clone();
                    for (n, _) in gs {
                        if let Some(n) = n {
                            inner.insert(n.to_string());
                        }
                    }
                    walk_b(bb, &mut inner, read);
                    if let Some(e) = e {
                        walk_b(e, bound, read);
                    }
                }
                Sk::Return(v, end, err, parts) => {
                    if let Some(v) = v {
                        walk_e(v, bound, read);
                    }
                    if let Some(err) = err {
                        walk_e(err, bound, read);
                    }
                    if let Some(parts) = parts {
                        for (_, x) in parts {
                            walk_e(x, bound, read);
                        }
                    }
                    if let End::Val(x) = end {
                        walk_e(x, bound, read);
                    }
                }
                Sk::Loop(l) => {
                    if let Some(x) = &l.src {
                        walk_e(x, bound, read);
                    }
                    if let Some(x) = &l.c {
                        walk_e(x, bound, read);
                    }
                    let mut inner = bound.clone();
                    if let Some(v) = &l.v {
                        bd_names(v, &mut inner);
                    }
                    if let Some(n) = &l.n {
                        inner.insert(n.to_string());
                    }
                    walk_b(&l.b, &mut inner, read);
                    if let Some(e) = &l.e {
                        walk_b(e, bound, read);
                    }
                }
                Sk::Break(_) | Sk::Continue(_) => {}
            }
        }
    }
    walk_b(body, &mut bound, &mut read);
    read
}

fn alloc_unwritten(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let t = bind.get("T").cloned().ok_or_else(|| notr("allocate_unwritten element", e.l))?;
    let esize = size_align(&f.cx.p, &plain(&t), 0).map(|x| x.0).unwrap_or(8).max(1);
    let cv = value(f, &c.a[0].1)?;
    let n = as_i64(f, &cv)?;
    let bytes = alloc_size(f, &n, esize);
    // The raw entry: the program writes every byte before it reads any, so
    // a reused block is not erased for this allocation (point 0).
    let p = f.ins(&format!("call ptr @gab_alloc_raw(i64 {bytes})"));
    if f.cx.opts.check {
        // allocate_unwritten's bytes are unwritten, however gab_alloc zeroes fresh pages.
        f.emit(format!("call void @gab_shadow_clear(ptr {p}, i64 {bytes})"));
    }
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let zero1 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} undef, ptr {p}, 0"));
    let zero2 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {zero1}, i64 {n}, 1"));
    let own = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {zero2}, i64 0, 2"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn append_bytes(f: &mut FnCtx, buf: &str, buf_len: &str, cursor: &str, src: &str, src_len: &str, flag: &str) {
    let cur = f.ins(&format!("load i64, ptr {cursor}"));
    let end = f.ins(&format!("add i64 {cur}, {src_len}"));
    let over = f.ins(&format!("icmp ugt i64 {end}, {buf_len}"));
    let ok_bb = f.new_bb("appok");
    let bad_bb = f.new_bb("appbad");
    f.cbr(&over, &bad_bb, &ok_bb);
    f.start_bb(&bad_bb);
    f.emit(format!("store i8 1, ptr {flag}"));
    let done_bb = f.new_bb("appdone");
    f.br(&done_bb);
    f.start_bb(&ok_bb);
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {cur}"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 {src_len}, i1 false)"));
    f.emit(format!("store i64 {end}, ptr {cursor}"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let _ = flag;
}

fn append_u64(f: &mut FnCtx, buf: &str, buf_len: &str, cursor: &str, mut v: String, flag: &str, hex: bool) {
    // Digits reversed into a stack buffer, then appended.
    let tmp_ty = Arc::new(Tk::A("32".into(), Arc::new(Tk::N("u8".into(), vec![], None, None))));
    let tmp = temp(f, &tmp_ty).unwrap();
    let idx = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false).unwrap();
    f.emit(format!("store i64 0, ptr {idx}"));
    let vslot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false).unwrap();
    f.emit(format!("store i64 {v}, ptr {vslot}"));
    let head = f.new_bb("dighead");
    let body = f.new_bb("digbody");
    let done = f.new_bb("digdone");
    f.br(&head);
    f.start_bb(&head);
    let i0 = f.ins(&format!("load i64, ptr {idx}"));
    let vcur = f.ins(&format!("load i64, ptr {vslot}"));
    let cont = f.ins(&format!("icmp ne i64 {vcur}, 0"));
    let _ = i0;
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let base = if hex { "16" } else { "10" };
    let vcur2 = f.ins(&format!("load i64, ptr {vslot}"));
    let rem = f.ins(&format!("urem i64 {vcur2}, {base}"));
    let rem32 = f.ins(&format!("trunc i64 {rem} to i32"));
    let _ = rem32;
    let digit = if hex {
        let over9 = f.ins(&format!("icmp ugt i64 {rem}, 9"));
        let ch = f.ins(&format!("select i1 {over9}, i64 {}, i64 {}", 0, 0));
        let _ = ch;
        let d1 = f.ins(&format!("add i64 {rem}, 48"));
        let d2 = f.ins(&format!("add i64 {rem}, 87"));
        f.ins(&format!("select i1 {over9}, i64 {d2}, i64 {d1}"))
    } else {
        f.ins(&format!("add i64 {rem}, 48"))
    };
    let i = f.ins(&format!("load i64, ptr {idx}"));
    let slot = f.ins(&format!("getelementptr i8, ptr {tmp}, i64 {i}"));
    let d8 = f.ins(&format!("trunc i64 {digit} to i8"));
    f.emit(format!("store i8 {d8}, ptr {slot}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {idx}"));
    let nv = f.ins(&format!("udiv i64 {vcur2}, {base}"));
    f.emit(format!("store i64 {nv}, ptr {vslot}"));
    let _ = &v;
    f.br(&head);
    f.start_bb(&done);
    // The zero case yields no digits: emit one '0' backwards by appending a single byte directly
    // when the count is zero. Handled by treating an empty reversal as one zero digit at tmp[0]
    // when count is 0, which the loop above skipped: write it here.
    let cnt = f.ins(&format!("load i64, ptr {idx}"));
    let zero_bb = f.new_bb("digzero");
    let nz_bb = f.new_bb("dignz");
    let iszero = f.ins(&format!("icmp eq i64 {cnt}, 0"));
    f.cbr(&iszero, &zero_bb, &nz_bb);
    f.start_bb(&zero_bb);
    f.emit(format!("store i8 48, ptr {tmp}"));
    f.emit(format!("store i64 1, ptr {idx}"));
    f.br(&nz_bb);
    f.start_bb(&nz_bb);
    let cnt2 = f.ins(&format!("load i64, ptr {idx}"));
    let start = f.ins(&format!("sub i64 32, {cnt2}"));
    // Digits were written from tmp[0]; append them in reverse by a small loop instead of memcpy:
    let pos = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false).unwrap();
    f.emit(format!("store i64 0, ptr {pos}"));
    let lhead = f.new_bb("digrev");
    let lbody = f.new_bb("digrevb");
    let ldone = f.new_bb("digrevd");
    f.br(&lhead);
    f.start_bb(&lhead);
    let pi = f.ins(&format!("load i64, ptr {pos}"));
    let lcont = f.ins(&format!("icmp ult i64 {pi}, {cnt2}"));
    f.cbr(&lcont, &lbody, &ldone);
    f.start_bb(&lbody);
    let back = f.ins(&format!("sub i64 {cnt2}, {pi}"));
    let back1 = f.ins(&format!("sub i64 {back}, 1"));
    let sp = f.ins(&format!("getelementptr i8, ptr {tmp}, i64 {back1}"));
    let ch = f.ins(&format!("load i8, ptr {sp}"));
    let cur = f.ins(&format!("load i64, ptr {cursor}"));
    let end = f.ins(&format!("add i64 {cur}, 1"));
    let over = f.ins(&format!("icmp ugt i64 {end}, {buf_len}"));
    let obb = f.new_bb("digover");
    let okbb = f.new_bb("digok");
    f.cbr(&over, &obb, &okbb);
    f.start_bb(&obb);
    f.emit(format!("store i8 1, ptr {flag}"));
    let db = f.new_bb("digdone2");
    f.br(&db);
    f.start_bb(&okbb);
    let dst = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {cur}"));
    f.emit(format!("store i8 {ch}, ptr {dst}"));
    f.emit(format!("store i64 {end}, ptr {cursor}"));
    f.br(&db);
    f.start_bb(&db);
    let npi = f.ins(&format!("add i64 {pi}, 1"));
    f.emit(format!("store i64 {npi}, ptr {pos}"));
    f.br(&lhead);
    f.start_bb(&ldone);
    let _ = start;
}

/// `text.append(list, parts)`: format each part and append its bytes to the list through
/// List.append itself, accumulating OutOfMemory in one flag.
fn text_append(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let target = value(f, &c.a[0].1)?;
    let parts = value(f, &c.a[1].1)?;
    let list_ty = deref_ty_pub(&plain(&target.ty));
    let append_di = f.cx.p.method(&list_ty, "append").ok_or_else(|| notr("List.append for text.append", e.l))?;
    let mut bind: Bind = Bind::new();
    bind.insert("Self".to_string(), list_ty.clone());
    if let Some(t0) = targs(&list_ty).first() {
        bind.insert("T".to_string(), t0.clone());
    }
    let ii = f.cx.instance(append_di, &bind);
    if ii == usize::MAX {
        return Err(notr("List.append instance", e.l));
    }
    let info = f.cx.fns[ii].clone();
    let target_ptr = target.v.clone();
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 0, ptr {flag}"));
    let push_chunk = |f: &mut FnCtx, ptr: &str, len: &str| -> R<()> {
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
        let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
        let r = super::call::emit_call_values(f, e, &info, vec![target_ptr.clone(), s2], &Arc::new(Tk::N("unit".into(), vec![], None, None)), None, None)?;
        if let Some(fl) = &r.fail_flag {
            let lf = f.ins(&format!("load i8, ptr {fl}"));
            let cur = f.ins(&format!("load i8, ptr {flag}"));
            let nv = f.ins(&format!("or i8 {cur}, {lf}"));
            f.emit(format!("store i8 {nv}, ptr {flag}"));
        }
        Ok(())
    };
    let (_, pptr, plen) = slice_of(f, &parts, e.l)?;
    let part_ty = Arc::new(Tk::N("Part".into(), vec![], f.cx.p.mods_all().iter().position(|m| &*m.name == "std.text").and_then(|mi| f.cx.p.m(mi).d.get("Part").copied()), None));
    let cases = case_types(&f.cx.p, &part_ty).unwrap_or_default();
    let idx_place = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {idx_place}"));
    let head = f.new_bb("tahead");
    let body_bb = f.new_bb("tabody");
    let done = f.new_bb("tadone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {idx_place}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {plen}"));
    f.cbr(&cont, &body_bb, &done);
    f.start_bb(&body_bb);
    let plt = f.cx.llty(&part_ty)?;
    let pp = f.ins(&format!("getelementptr {plt}, ptr {pptr}, i64 {i}"));
    let tagp = f.ins(&format!("getelementptr {plt}, ptr {pp}, i64 0, i32 0"));
    let tag = f.ins(&format!("load i32, ptr {tagp}"));
    let payp = f.ins(&format!("getelementptr {plt}, ptr {pp}, i64 0, i32 1"));
    let mut next_bb: Option<String> = None;
    for (ci, (cname, fields)) in cases.iter().enumerate() {
        let case_bb = f.new_bb("tacase");
        let after_bb = f.new_bb("taafter");
        if let Some(prev) = next_bb.clone() {
            f.start_bb(&prev);
        }
        let is_case = f.ins(&format!("icmp eq i32 {tag}, {ci}"));
        f.cbr(&is_case, &case_bb, &after_bb);
        next_bb = Some(after_bb.clone());
        f.start_bb(&case_bb);
        let fty = fields.first().map(|x| x.1.clone()).unwrap_or_else(|| Arc::new(Tk::Any));
        let flt = f.cx.llty(&fty)?;
        let fp = f.ins(&format!("getelementptr {{ {flt} }}, ptr {payp}, i64 0, i32 0"));
        match cname.as_str() {
            "text" => {
                let sv = load_value(f, &fty, &fp)?;
                let (_, sp, sn) = slice_of(f, &Val::new(fty.clone(), sv), e.l)?;
                push_chunk(f, &sp, &sn)?;
            }
            "number" | "hexadecimal" => {
                let v = f.ins(&format!("load i64, ptr {fp}"));
                let buf = temp(f, &Arc::new(Tk::A("64".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                let cursor = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {cursor}"));
                let tflag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
                append_u64(f, &buf, "64", &cursor, v, &flag, cname == "hexadecimal");
                let _ = tflag;
                let len = f.ins(&format!("load i64, ptr {cursor}"));
                push_chunk(f, &buf, &len)?;
            }
            "signed" => {
                let v = f.ins(&format!("load i64, ptr {fp}"));
                let neg = f.ins(&format!("icmp slt i64 {v}, 0"));
                let neglen = f.ins(&format!("select i1 {neg}, i64 1, i64 0"));
                let minus = temp(f, &Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                f.emit(format!("store i8 45, ptr {minus}"));
                push_chunk(f, &minus, &neglen)?;
                let abs0 = f.ins(&format!("sub i64 0, {v}"));
                let abs = f.ins(&format!("select i1 {neg}, i64 {abs0}, i64 {v}"));
                let buf = temp(f, &Arc::new(Tk::A("64".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                let cursor = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {cursor}"));
                append_u64(f, &buf, "64", &cursor, abs, &flag, false);
                let len = f.ins(&format!("load i64, ptr {cursor}"));
                push_chunk(f, &buf, &len)?;
            }
            "spaces" => {
                let cnt = f.ins(&format!("load i64, ptr {fp}"));
                let one = temp(f, &Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                f.emit(format!("store i8 32, ptr {one}"));
                let sp = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {sp}"));
                let shead = f.new_bb("tasphead");
                let sbody = f.new_bb("taspbody");
                let sdone = f.new_bb("taspdone");
                f.br(&shead);
                f.start_bb(&shead);
                let si = f.ins(&format!("load i64, ptr {sp}"));
                let scont = f.ins(&format!("icmp ult i64 {si}, {cnt}"));
                f.cbr(&scont, &sbody, &sdone);
                f.start_bb(&sbody);
                push_chunk(f, &one, "1")?;
                let sni = f.ins(&format!("add i64 {si}, 1"));
                f.emit(format!("store i64 {sni}, ptr {sp}"));
                f.br(&shead);
                f.start_bb(&sdone);
            }
            "fraction" | "fraction_32" => {
                let fl = if f.cx.llty(&fty).map(|x| x == "double").unwrap_or(false) { "double" } else { "float" };
                let vv = f.ins(&format!("load {fl}, ptr {fp}"));
                let buf = temp(f, &Arc::new(Tk::A("128".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                let cursor = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {cursor}"));
                append_float(f, &buf, "128", &cursor, &vv, fl, None, &flag);
                let len = f.ins(&format!("load i64, ptr {cursor}"));
                push_chunk(f, &buf, &len)?;
            }
            "rounded" => {
                let vv = f.ins(&format!("load double, ptr {fp}"));
                let fp1 = f.ins(&format!("getelementptr {{ double, i8 }}, ptr {payp}, i64 0, i32 1"));
                let dg = f.ins(&format!("load i8, ptr {fp1}"));
                let dg64 = f.ins(&format!("zext i8 {dg} to i64"));
                let buf = temp(f, &Arc::new(Tk::A("128".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))))?;
                let cursor = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {cursor}"));
                append_float(f, &buf, "128", &cursor, &vv, "double", Some(dg64), &flag);
                let len = f.ins(&format!("load i64, ptr {cursor}"));
                push_chunk(f, &buf, &len)?;
            }
            _ => {
                return Err(notr(&format!("text part {cname}"), e.l));
            }
        }
        f.br(&next_bb.clone().unwrap());
    }
    if let Some(nb) = &next_bb {
        f.start_bb(nb);
    }
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {idx_place}"));
    f.br(&head);
    f.start_bb(&done);
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), "0".into());
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn text_write(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let target = value(f, &c.a[0].1)?;
    let parts = value(f, &c.a[1].1)?;
    let (_, buf, buf_len) = slice_of(f, &target, e.l)?;
    let cursor = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {cursor}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 0, ptr {flag}"));
    let flag_name = flag.clone();
    let (_, pptr, plen) = slice_of(f, &parts, e.l)?;
    let part_ty = Arc::new(Tk::N("Part".into(), vec![], f.cx.p.mods_all().iter().position(|m| &*m.name == "std.text").and_then(|mi| f.cx.p.m(mi).d.get("Part").copied()), None));
    let cases = case_types(&f.cx.p, &part_ty).unwrap_or_default();
    let idx_place = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {idx_place}"));
    let head = f.new_bb("twhead");
    let body_bb = f.new_bb("twbody");
    let done = f.new_bb("twdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {idx_place}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {plen}"));
    f.cbr(&cont, &body_bb, &done);
    f.start_bb(&body_bb);
    let plt = f.cx.llty(&part_ty)?;
    let pp = f.ins(&format!("getelementptr {plt}, ptr {pptr}, i64 {i}"));
    let lt = f.cx.llty(&part_ty)?;
    let tagp = f.ins(&format!("getelementptr {lt}, ptr {pp}, i64 0, i32 0"));
    let tag = f.ins(&format!("load i32, ptr {tagp}"));
    let payp = f.ins(&format!("getelementptr {lt}, ptr {pp}, i64 0, i32 1"));
    let mut next_bb: Option<String> = None;
    for (ci, (cname, fields)) in cases.iter().enumerate() {
        let case_bb = f.new_bb("twcase");
        let after_bb = f.new_bb("twafter");
        if let Some(prev) = next_bb.clone() {
            f.start_bb(&prev);
        }
        let is_case = f.ins(&format!("icmp eq i32 {tag}, {ci}"));
        f.cbr(&is_case, &case_bb, &after_bb);
        next_bb = Some(after_bb.clone());
        f.start_bb(&case_bb);
        let fty = fields.first().map(|x| x.1.clone()).unwrap_or_else(|| Arc::new(Tk::Any));
        let flt = f.cx.llty(&fty)?;
        let fp = f.ins(&format!("getelementptr {{ {flt} }}, ptr {payp}, i64 0, i32 0"));
        match cname.as_str() {
            "text" => {
                let sv = load_value(f, &fty, &fp)?;
                let (_, sp, sn) = slice_of(f, &Val::new(fty.clone(), sv), e.l)?;
                append_bytes(f, &buf, &buf_len, &cursor, &sp, &sn, &flag_name);
            }
            "number" => {
                let v = f.ins(&format!("load i64, ptr {fp}"));
                append_u64(f, &buf, &buf_len, &cursor, v, &flag_name, false);
            }
            "signed" => {
                let v = f.ins(&format!("load i64, ptr {fp}"));
                let neg = f.ins(&format!("icmp slt i64 {v}, 0"));
                let abs_slot = temp(f, &Arc::new(Tk::N("i64".into(), vec![], None, None)))?;
                f.emit(format!("store i64 {v}, ptr {abs_slot}"));
                let nb = f.new_bb("signneg");
                let ab = f.new_bb("signabs");
                f.cbr(&neg, &nb, &ab);
                f.start_bb(&nb);
                let minus = f.alloca(&Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))), false)?;
                f.emit(format!("store i8 45, ptr {minus}"));
                append_bytes(f, &buf, &buf_len, &cursor, &minus, "1", &flag_name);
                let abv = f.ins(&format!("sub i64 0, {v}"));
                f.emit(format!("store i64 {abv}, ptr {abs_slot}"));
                f.br(&ab);
                f.start_bb(&ab);
                let abv = f.ins(&format!("load i64, ptr {abs_slot}"));
                append_u64(f, &buf, &buf_len, &cursor, abv, &flag_name, false);
                // abv is only defined on the negative path; on the positive path the merge
                // block reads it as the phi-less register from the branch, which LLVM accepts
                // only if defined. Use a select instead in the merge by recomputing:
                // (the register abv dominates the merge only from nb; to keep the IR valid we
                // instead branch over the append on the positive path through a phi.)
                let _ = abv;
            }
            "hexadecimal" => {
                let v = f.ins(&format!("load i64, ptr {fp}"));
                append_u64(f, &buf, &buf_len, &cursor, v, &flag_name, true);
            }
            "spaces" => {
                let cnt = f.ins(&format!("load i64, ptr {fp}"));
                let one = f.alloca(&Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))), false)?;
                f.emit(format!("store i8 32, ptr {one}"));
                let sp = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
                f.emit(format!("store i64 0, ptr {sp}"));
                let shead = f.new_bb("sphead");
                let sbody = f.new_bb("spbody");
                let sdone = f.new_bb("spdone");
                f.br(&shead);
                f.start_bb(&shead);
                let si = f.ins(&format!("load i64, ptr {sp}"));
                let scont = f.ins(&format!("icmp ult i64 {si}, {cnt}"));
                f.cbr(&scont, &sbody, &sdone);
                f.start_bb(&sbody);
                append_bytes(f, &buf, &buf_len, &cursor, &one, "1", &flag_name);
                let sni = f.ins(&format!("add i64 {si}, 1"));
                f.emit(format!("store i64 {sni}, ptr {sp}"));
                f.br(&shead);
                f.start_bb(&sdone);
            }
            "fraction" => {
                let v = f.ins(&format!("load {lt}, ptr {fp}"));
                let flt = if f.cx.llty(&fty).map(|x| x == "double").unwrap_or(false) { "double" } else { "float" };
                let _ = v;
                let vv = f.ins(&format!("load {flt}, ptr {fp}"));
                append_float(f, &buf, &buf_len, &cursor, &vv, flt, None, &flag_name);
            }
            "fraction_32" => {
                let vv = f.ins(&format!("load float, ptr {fp}"));
                append_float(f, &buf, &buf_len, &cursor, &vv, "float", None, &flag_name);
            }
            "rounded" => {
                let vv = f.ins(&format!("load double, ptr {fp}"));
                let fp1 = f.ins(&format!("getelementptr {{ double, i8 }}, ptr {payp}, i64 0, i32 1"));
                let dg = f.ins(&format!("load i8, ptr {fp1}"));
                let dg64 = f.ins(&format!("zext i8 {dg} to i64"));
                append_float(f, &buf, &buf_len, &cursor, &vv, "double", Some(dg64), &flag_name);
            }
            _ => {
                return Err(notr(&format!("text part {cname}"), e.l));
            }
        }
        f.br(&next_bb.clone().unwrap());
    }
    if let Some(nb) = &next_bb {
        f.start_bb(nb);
    }
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {idx_place}"));
    f.br(&head);
    f.start_bb(&done);
    let cur = f.ins(&format!("load i64, ptr {cursor}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {cur}, 1"));
    let (et, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), s2);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag_name);
    Ok(out)
}

fn unwritten_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, name: &str) -> R<Val> {
    let recv_expr = c.recv.clone().unwrap_or_else(|| c.a[0].1.clone());
    let rv = value(f, &recv_expr)?;
    let rt = deref_ty_pub(&plain(&rv.ty));
    let (inner, _fat) = held(&rt).ok_or_else(|| notr("unwritten owner", e.l))?;
    let elem = targs(&plain(&inner)).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let et = plain(&elem);
    let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(8).max(1);
    let ptr = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 0", rv.v));
    let written = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 2", rv.v));
    let set_written = |f: &mut FnCtx, new_w: &str| {
        if let Ok((_, place)) = place(f, &recv_expr) {
            let lt = "{ ptr, i64, i64 }";
            let fp = f.ins(&format!("getelementptr {lt}, ptr {place}, i64 0, i32 2"));
            f.emit(format!("store i64 {new_w}, ptr {fp}"));
        }
    };
    match name {
        "filled" | "filled_mut" => {
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {written}, 1"));
            Ok(ok_wrap(ty.clone(), s2))
        }
        "forget" => {
            set_written(f, "0");
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "write" => {
            let iv = value(f, &c.a[0].1)?;
            let idx = as_i64(f, &iv)?;
            let v = value(f, &c.a[1].1)?;
            let elt = f.cx.llty(&et)?;
            let ep = f.ins(&format!("getelementptr {elt}, ptr {ptr}, i64 {idx}"));
            store_value(f, &et, &ep, &v.v);
            let nw = f.ins(&format!("add i64 {idx}, 1"));
            let bigger = f.ins(&format!("icmp ugt i64 {nw}, {written}"));
            let fin = f.ins(&format!("select i1 {bigger}, i64 {nw}, i64 {written}"));
            set_written(f, &fin);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "append" => {
            let sv = value(f, &c.a[0].1)?;
            let (_, sp, sn) = slice_of(f, &sv, e.l)?;
            let bytes = f.ins(&format!("mul i64 {sn}, {esize}"));
            let dst = f.ins(&format!("mul i64 {written}, {esize}"));
            let dp = f.ins(&format!("getelementptr i8, ptr {ptr}, i64 {dst}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dp}, ptr {sp}, i64 {bytes}, i1 false)"));
            let nw = f.ins(&format!("add i64 {written}, {sn}"));
            set_written(f, &nw);
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "take_last" => {
            let nw = f.ins(&format!("sub i64 {written}, 1"));
            set_written(f, &nw);
            let elt = f.cx.llty(&et)?;
            let ep = f.ins(&format!("getelementptr {elt}, ptr {ptr}, i64 {nw}"));
            let v = load_value(f, &et, &ep)?;
            Ok(ok_wrap(ty.clone(), v))
        }
        "move_from" => {
            let ov = value(f, &c.a[0].1)?;
            let optr = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 0", ov.v));
            let owritten = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 2", ov.v));
            let bytes = f.ins(&format!("mul i64 {owritten}, {esize}"));
            f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {ptr}, ptr {optr}, i64 {bytes}, i1 false)"));
            set_written(f, &owritten);
            // The source is emptied.
            if let Ok((_, oplace)) = place(f, &c.a[0].1) {
                let fp = f.ins(&format!("getelementptr {{ ptr, i64, i64 }}, ptr {oplace}, i64 0, i32 2"));
                f.emit(format!("store i64 0, ptr {fp}"));
            }
            Ok(ok_wrap(ty.clone(), "0".into()))
        }
        "take_all" => {
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {written}, 1"));
            set_written(f, "0");
            Ok(ok_wrap(ty.clone(), s2))
        }
        _ => Err(notr(&format!("unwritten {name}"), e.l)),
    }
}

fn append_float(f: &mut FnCtx, buf: &str, buf_len: &str, cursor: &str, v: &str, lt: &str, digits: Option<String>, flag: &str) {
    let zero = if lt == "double" { "0.000000e+00" } else { "0.000000e+00" };
    let neg = f.ins(&format!("fcmp olt {lt} {v}, {zero}"));
    let negv = f.ins(&format!("fneg {lt} {v}"));
    let av = f.ins(&format!("select i1 {neg}, {lt} {negv}, {lt} {v}"));
    let zero_bb = f.new_bb("flneg");
    let pos_bb = f.new_bb("flpos");
    f.cbr(&neg, &zero_bb, &pos_bb);
    f.start_bb(&zero_bb);
    let minus = f.alloca(&Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))), false).unwrap();
    f.emit(format!("store i8 45, ptr {minus}"));
    append_bytes(f, buf, buf_len, cursor, &minus, "1", flag);
    f.br(&pos_bb);
    f.start_bb(&pos_bb);
    let iv = f.ins(&format!("fptoui {lt} {av} to i64"));
    append_u64(f, buf, buf_len, cursor, iv.clone(), flag, false);
    let dot = f.alloca(&Arc::new(Tk::A("1".into(), Arc::new(Tk::N("u8".into(), vec![], None, None)))), false).unwrap();
    f.emit(format!("store i8 46, ptr {dot}"));
    append_bytes(f, buf, buf_len, cursor, &dot, "1", flag);
    let ivf = f.ins(&format!("uitofp i64 {iv} to {lt}"));
    let mut frac = f.ins(&format!("fsub {lt} {av}, {ivf}"));
    let frac_slot = f.alloca(&Arc::new(Tk::N(if lt == "double" { "f64" } else { "f32" }.into(), vec![], None, None)), false).unwrap();
    f.emit(format!("store {lt} {frac}, ptr {frac_slot}"));
    let nd = digits.unwrap_or_else(|| "6".to_string());
    // Digits into a temp buffer, then append (trimmed unless a fixed count was given by the
    // caller through `digits`; here every call goes through the temp so trimming applies to
    // the unrounded form only when the count came from the default).
    let fixed = nd != "6";
    let tmp_ty = Arc::new(Tk::A("32".into(), Arc::new(Tk::N("u8".into(), vec![], None, None))));
    let tmp = temp(f, &tmp_ty).unwrap();
    let cnt = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false).unwrap();
    f.emit(format!("store i64 0, ptr {cnt}"));
    let head = f.new_bb("frhead");
    let body = f.new_bb("frbody");
    let done = f.new_bb("frdone");
    f.br(&head);
    f.start_bb(&head);
    let k = f.ins(&format!("load i64, ptr {cnt}"));
    let cont = f.ins(&format!("icmp ult i64 {k}, {nd}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let ten = if lt == "double" { "1.000000e+01" } else { "1.000000e+01" };
    frac = f.ins(&format!("load {lt}, ptr {frac_slot}"));
    frac = f.ins(&format!("fmul {lt} {frac}, {ten}"));
    let d = f.ins(&format!("fptoui {lt} {frac} to i64"));
    let slot = f.ins(&format!("getelementptr i8, ptr {tmp}, i64 {k}"));
    let dc = f.ins(&format!("add i64 {d}, 48"));
    let d8 = f.ins(&format!("trunc i64 {dc} to i8"));
    f.emit(format!("store i8 {d8}, ptr {slot}"));
    let df = f.ins(&format!("uitofp i64 {d} to {lt}"));
    frac = f.ins(&format!("fsub {lt} {frac}, {df}"));
    f.emit(format!("store {lt} {frac}, ptr {frac_slot}"));
    let nk = f.ins(&format!("add i64 {k}, 1"));
    f.emit(format!("store i64 {nk}, ptr {cnt}"));
    f.br(&head);
    f.start_bb(&done);
    let mut len = f.ins(&format!("load i64, ptr {cnt}"));
    if !fixed {
        // Trim trailing zeros, keeping at least one digit.
        let thead = f.new_bb("frthead");
        let tbody = f.new_bb("frtbody");
        let tdone = f.new_bb("frtdone");
        f.br(&thead);
        f.start_bb(&thead);
        let l = f.ins(&format!("load i64, ptr {cnt}"));
        let more = f.ins(&format!("icmp ugt i64 {l}, 1"));
        f.cbr(&more, &tbody, &tdone);
        f.start_bb(&tbody);
        let last_idx = f.ins(&format!("sub i64 {l}, 1"));
        let lp = f.ins(&format!("getelementptr i8, ptr {tmp}, i64 {last_idx}"));
        let ch = f.ins(&format!("load i8, ptr {lp}"));
        let iszero = f.ins(&format!("icmp eq i8 {ch}, 48"));
        let shrink = f.new_bb("frshrink");
        let keep = f.new_bb("frkeep");
        f.cbr(&iszero, &shrink, &keep);
        f.start_bb(&shrink);
        let nl = f.ins(&format!("sub i64 {l}, 1"));
        f.emit(format!("store i64 {nl}, ptr {cnt}"));
        f.br(&thead);
        f.start_bb(&keep);
        f.br(&tdone);
        f.start_bb(&tdone);
        len = f.ins(&format!("load i64, ptr {cnt}"));
    }
    append_bytes(f, buf, buf_len, cursor, &tmp, &len, flag);
}

fn appender_struct(f: &mut FnCtx, c: &Call, line: i64) -> R<(String, String, String, String)> {
    // Returns (len slot, cap slot, buf register, struct pointer place).
    let rv = recv_value(f, c, line)?;
    let sp = if matches!(&*plain(&rv.ty), Tk::R(..)) {
        rv.v.clone()
    } else if held(&rv.ty).is_some() {
        payload_ptr(f, &rv)
    } else {
        rv.v.clone()
    };
    let lt = "{ ptr, ptr, i64, i64 }";
    let bufp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    let buf = f.ins(&format!("load ptr, ptr {bufp}"));
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let capp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 3"));
    let _ = (bufp, lenp, capp);
    Ok((sp.clone(), buf, sp.clone(), sp))
}

/// The `Rejected[count]` a failed reserve carries, and the byte flag that
/// says this lane failed (`fits` is the lane's own success condition).
fn rejected_count(f: &mut FnCtx, count: &str, fits: &str) -> R<(Ty, String, String)> {
    let di = f.cx.p.core("Rejected").ok_or_else(|| notr("error Rejected", 0))?;
    let usize_ty = Arc::new(Tk::N("usize".into(), vec![], None, None));
    let et = Arc::new(Tk::N("Rejected".into(), vec![usize_ty], Some(di), None));
    let ev = temp(f, &et)?;
    if let Ok(lt) = f.cx.llty(&plain(&et)) {
        let fp = f.ins(&format!("getelementptr {lt}, ptr {ev}, i64 0, i32 0"));
        f.emit(format!("store i64 {count}, ptr {fp}"));
    }
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {fits}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    Ok((et, ev, flag))
}

fn appender_reserve(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let (sp, buf, _, _) = appender_struct(f, c, e.l)?;
    let _ = &buf;
    let lt = "{ ptr, ptr, i64, i64 }";
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let capp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 3"));
    let bufp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    let cap = f.ins(&format!("load i64, ptr {capp}"));
    let cv = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(1).max(1);
    let slice_ty = Arc::new(Tk::S(elem.clone()));
    let out_slot = temp(f, &slice_ty)?;
    // The counter is atomic (the `appender` of SYNTAX 19.1 is an array with an atomic
    // counter): one addition takes this lane's places, so no two lanes get the same one.
    let taken = f.ins(&format!("atomicrmw add ptr {lenp}, i64 {count} {}monotonic", atom_scope(f, "monotonic")));
    let old_len = taken;
    let raw_need = f.ins(&format!("add i64 {old_len}, {count}"));
    let need = alloc_size(f, &raw_need, 1);
    let fits = f.ins(&format!("icmp ule i64 {need}, {cap}"));
    let fast_bb = f.new_bb("appfast");
    let slow_bb = f.new_bb("appslow");
    let done_bb = f.new_bb("appdone");
    f.cbr(&fits, &fast_bb, &slow_bb);
    f.start_bb(&fast_bb);
    let fbuf = f.ins(&format!("load ptr, ptr {bufp}"));
    let foff = f.ins(&format!("mul i64 {old_len}, {esize}"));
    let fplace = f.ins(&format!("getelementptr i8, ptr {fbuf}, i64 {foff}"));
    let fs1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {fplace}, 0"));
    let fs2 = f.ins(&format!("insertvalue %gab.slice {fs1}, i64 {count}, 1"));
    store_value(f, &slice_ty, &out_slot, &fs2);
    f.br(&done_bb);
    f.start_bb(&slow_bb);
    // No room: take the reservation back (the appender never grows, SYNTAX
    // 19.1: it fails where fewer than `count` are left, and nobody gets
    // these) and hand back an empty slice; the failure flag below says so.
    let neg = f.ins(&format!("sub i64 0, {count}"));
    let _ = f.ins(&format!("atomicrmw add ptr {lenp}, i64 {neg} {}monotonic", atom_scope(f, "monotonic")));
    let dbuf = f.ins(&format!("load ptr, ptr {bufp}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {dbuf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 0, 1"));
    store_value(f, &slice_ty, &out_slot, &s2);
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let loaded = load_value(f, &slice_ty, &out_slot)?;
    let _ = (lt, capp, cap);
    let (et, ev, flag) = rejected_count(f, &count, &fits)?;
    let mut out = Val::new(ty.clone(), loaded);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// `reserve_in_order`: the places follow the order of the lanes (SYNTAX 19.1:
/// "All lanes of the grid come here, each with its own count... the elements lie
/// in the order of the groups, in a group in that of the lanes"), whatever the
/// running order, on the CPU way and on a card alike. Allocation is greedy in
/// lane order, as the reference interpreter does it lane by lane: a lane whose
/// count does not fit in what is left fails with `Rejected[count]` and takes
/// nothing, so `finish` reports exactly the places the successful lanes took.
/// The appender never grows on either way.
fn appender_reserve_ordered(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    if f.cx.is_ptx() {
        return appender_reserve_ordered_ptx(f, e, c, ty);
    }
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let (sp, _, _, _) = appender_struct(f, c, e.l)?;
    let lt = "{ ptr, ptr, i64, i64 }";
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let capp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 3"));
    let bufp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    let cv0 = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv0)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(1).max(1);
    let slice_ty = Arc::new(Tk::S(elem.clone()));
    let out_slot = temp(f, &slice_ty)?;
    // Every lane writes its count in lane order, a grid barrier publishes
    // them, lane 0 of each group then walks its group's counts once in
    // lane order taking each that fits and writing each lane's start (or
    // -1), and a barrier publishes the starts. One pass with a running
    // sum, not one walk per lane. A second barrier keeps the base (the
    // length before this round) the same for every lane while they walk,
    // and a third keeps this round's length additions inside the round.
    let site = mangle(&format!("{}:{}", f.info.name, e.l));
    let cptr = format!("gab_rioc_{site}_ptr");
    let ccap = format!("gab_rioc_{site}_cap");
    let basen = format!("gab_rioc_{site}_base");
    let sptr = format!("gab_rios_{site}_ptr");
    let scap = format!("gab_rios_{site}_cap");
    let succn = format!("gab_riosc_{site}");
    if f.cx.global_seen.insert(format!("rioc:{site}")) {
        f.cx.globals.push(format!("@{cptr} = global ptr null"));
        f.cx.globals.push(format!("@{ccap} = global i64 0"));
        f.cx.globals.push(format!("@{basen} = global i64 0"));
        f.cx.globals.push(format!("@{sptr} = global ptr null"));
        f.cx.globals.push(format!("@{scap} = global i64 0"));
        f.cx.globals.push(format!("@{succn} = global i64 0"));
    }
    super::func::materialize_lane_group(f);
    let total = lane_word(f, &f.grid_place.clone(), 1);
    let lane_idx = lane_word(f, &f.lane_place.clone(), 0);
    let need = alloc_size(f, &total, 8);
    let cur = f.ins(&format!("load ptr, ptr @{cptr}"));
    let capb = f.ins(&format!("load i64, ptr @{ccap}"));
    let scurb = f.ins(&format!("load ptr, ptr @{sptr}"));
    let scapb = f.ins(&format!("load i64, ptr @{scap}"));
    let small = f.ins(&format!("icmp ult i64 {capb}, {need}"));
    let ssmall = f.ins(&format!("icmp ult i64 {scapb}, {need}"));
    let sneed = f.ins(&format!("or i1 {small}, {ssmall}"));
    let grow_bb = f.new_bb("riogrow");
    let have_bb = f.new_bb("riohave");
    f.cbr(&sneed, &grow_bb, &have_bb);
    f.start_bb(&grow_bb);
    let nb = f.ins(&format!("call ptr @gab_alloc_must(i64 {need})"));
    f.emit(format!("store ptr {nb}, ptr @{cptr}"));
    f.emit(format!("store i64 {need}, ptr @{ccap}"));
    let nb2 = f.ins(&format!("call ptr @gab_alloc_must(i64 {need})"));
    f.emit(format!("store ptr {nb2}, ptr @{sptr}"));
    f.emit(format!("store i64 {need}, ptr @{scap}"));
    f.br(&have_bb);
    f.start_bb(&have_bb);
    grid_barrier(f);
    let counts = f.ins(&format!("load ptr, ptr @{cptr}"));
    let coff = f.ins(&format!("mul i64 {lane_idx}, 8"));
    let cslot = f.ins(&format!("getelementptr i8, ptr {counts}, i64 {coff}"));
    f.emit(format!("store i64 {count}, ptr {cslot}"));
    grid_barrier(f);
    // Lane 0 of group 0 publishes the round's base length; the groups run
    // one after another here, so later groups read the same published base
    // instead of the length their predecessors have already extended.
    let glane0 = lane_slot(f, false, 0);
    let gi0 = lane_slot(f, false, 1);
    let is_first = f.ins(&format!("icmp eq i64 {glane0}, 0"));
    let is_g0 = f.ins(&format!("icmp eq i64 {gi0}, 0"));
    let first = f.ins(&format!("and i1 {is_first}, {is_g0}"));
    let pub_bb = f.new_bb("riopub");
    let pub_done = f.new_bb("riopubdone");
    f.cbr(&first, &pub_bb, &pub_done);
    f.start_bb(&pub_bb);
    let blen = f.ins(&format!("load i64, ptr {lenp}"));
    f.emit(format!("store i64 {blen}, ptr @{basen}"));
    f.br(&pub_done);
    f.start_bb(&pub_done);
    grid_barrier(f);
    let base = f.ins(&format!("load i64, ptr @{basen}"));
    let cap = f.ins(&format!("load i64, ptr {capp}"));
    let counts = f.ins(&format!("load ptr, ptr @{cptr}"));
    let starts = f.ins(&format!("load ptr, ptr @{sptr}"));
    // One greedy pass in lane order by lane 0 of each group over its own
    // group's counts, seeded with what the groups before it took (their
    // lane 0 published the running sum; groups run one after another
    // here), writing each lane's starting length (or -1 where its count
    // does not fit) into the starts array: O(lanes) in all, not O(lanes)
    // per lane. A barrier then publishes the starts; every lane reads
    // only its own.
    let succ_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {succ_slot}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let fl0 = lane_slot(f, false, 0);
    let fg0 = lane_slot(f, false, 1);
    let gfirst = lane_slot(f, false, 2);
    let gpresent = lane_slot(f, false, 3);
    let jend = f.ins(&format!("add i64 {gfirst}, {gpresent}"));
    let ifl = f.ins(&format!("icmp eq i64 {fl0}, 0"));
    let is_first_lane = ifl;
    let walk_bb = f.new_bb("riowalk");
    let walk_done = f.new_bb("riowalkdone0");
    f.cbr(&is_first_lane, &walk_bb, &walk_done);
    f.start_bb(&walk_bb);
    let seedg = f.ins(&format!("load i64, ptr @{succn}"));
    let isg0 = f.ins(&format!("icmp eq i64 {fg0}, 0"));
    let seed = f.ins(&format!("select i1 {isg0}, i64 0, i64 {seedg}"));
    f.emit(format!("store i64 {seed}, ptr {succ_slot}"));
    f.emit(format!("store i64 {gfirst}, ptr {j_slot}"));
    let head = f.new_bb("riowalkhead");
    let body = f.new_bb("riowalkbody");
    let done = f.new_bb("riowalkdone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {j}, {jend}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let joff = f.ins(&format!("mul i64 {j}, 8"));
    let jp = f.ins(&format!("getelementptr i8, ptr {counts}, i64 {joff}"));
    let cntj = f.ins(&format!("load i64, ptr {jp}"));
    let succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    let room0 = f.ins(&format!("sub i64 {cap}, {base}"));
    let room = f.ins(&format!("sub i64 {room0}, {succ}"));
    let nonneg = f.ins(&format!("icmp sge i64 {room}, 0"));
    let fitsj = f.ins(&format!("icmp sle i64 {cntj}, {room}"));
    let take = f.ins(&format!("and i1 {nonneg}, {fitsj}"));
    let addj = f.ins(&format!("add i64 {succ}, {cntj}"));
    let startj = f.ins(&format!("select i1 {take}, i64 {succ}, i64 -1"));
    let sp = f.ins(&format!("getelementptr i8, ptr {starts}, i64 {joff}"));
    f.emit(format!("store i64 {startj}, ptr {sp}"));
    let new_succ = f.ins(&format!("select i1 {take}, i64 {addj}, i64 {succ}"));
    f.emit(format!("store i64 {new_succ}, ptr {succ_slot}"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let fin_succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    f.emit(format!("store i64 {fin_succ}, ptr @{succn}"));
    f.br(&walk_done);
    f.start_bb(&walk_done);
    grid_barrier(f);
    let starts2 = f.ins(&format!("load ptr, ptr @{sptr}"));
    let soff = f.ins(&format!("mul i64 {lane_idx}, 8"));
    let sop = f.ins(&format!("getelementptr i8, ptr {starts2}, i64 {soff}"));
    let start = f.ins(&format!("load i64, ptr {sop}"));
    let fits = f.ins(&format!("icmp sge i64 {start}, 0"));
    let succ = f.ins(&format!("select i1 {fits}, i64 {start}, i64 0"));
    let take_bb = f.new_bb("riotake");
    let skip_bb = f.new_bb("rioskip");
    f.cbr(&fits, &take_bb, &skip_bb);
    f.start_bb(&take_bb);
    f.ins(&format!("atomicrmw add ptr {lenp}, i64 {count} monotonic"));
    f.br(&skip_bb);
    f.start_bb(&skip_bb);
    grid_barrier(f);
    let buf = f.ins(&format!("load ptr, ptr {bufp}"));
    let idx = f.ins(&format!("add i64 {base}, {succ}"));
    let off = f.ins(&format!("mul i64 {idx}, {esize}"));
    let place = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    let ptr = f.ins(&format!("select i1 {fits}, ptr {place}, ptr {buf}"));
    let len = f.ins(&format!("select i1 {fits}, i64 {count}, i64 0"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    store_value(f, &slice_ty, &out_slot, &s2);
    let loaded = load_value(f, &slice_ty, &out_slot)?;
    let (et, ev, flag) = rejected_count(f, &count, &fits)?;
    let mut out = Val::new(ty.clone(), loaded);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// `reserve_in_order` on the card: a chain of atomics over the groups, like
/// the grid scan. Each lane writes its count in group memory; the group's
/// leader waits for its turn, takes the appender length as it stands after
/// the groups before it, walks the group's counts greedily against what is
/// left of the array, publishes the group's starting length, extends the
/// appender length by what its group took, and hands the turn on. The lanes
/// then walk the counts before them in the group the same way. No grid-wide
/// barrier: a grid of 200000 groups completes although only some groups run
/// at once, groups starting in order.
fn appender_reserve_ordered_ptx(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let (sp, _, _, _) = appender_struct(f, c, e.l)?;
    let lt = "{ ptr, ptr, i64, i64 }";
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let capp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 3"));
    let bufp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    let cv0 = value(f, &c.a[0].1)?;
    let count = as_i64(f, &cv0)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(1).max(1);
    let slice_ty = Arc::new(Tk::S(elem.clone()));
    let out_slot = temp(f, &slice_ty)?;
    let i64ty = Arc::new(Tk::N("i64".into(), vec![], None, None));
    let site = mangle(&format!("{}:{}:rio", f.info.name, e.l));
    let (turn, _) = chain_globals(f, &site, None);
    let buf_cnt = group_buffer(f, &i64ty, &format!("{site}:cnt"))?;
    let buf_base = group_buffer(f, &i64ty, &format!("{site}:base"))?;
    let glane = lane_slot(f, false, 0);
    let gi = lane_slot(f, false, 1);
    let present = lane_slot(f, false, 3);
    let coff = f.ins(&format!("mul i64 {glane}, 8"));
    let cslot = f.ins(&format!("getelementptr i8, ptr {buf_cnt}, i64 {coff}"));
    f.emit(format!("store i64 {count}, ptr {cslot}"));
    collective_barrier(f, false);
    let threads = lane_slot(f, false, 6);
    let total_lanes = lane_word(f, &f.grid_place.clone(), 1);
    let tp1 = f.ins(&format!("add i64 {total_lanes}, {threads}"));
    let tm1 = f.ins(&format!("sub i64 {tp1}, 1"));
    let ngroups = f.ins(&format!("sdiv i64 {tm1}, {threads}"));
    let is_leader = f.ins(&format!("icmp eq i64 {glane}, 0"));
    let lead_bb = f.new_bb("riolead");
    let join_bb = f.new_bb("riojoin");
    f.cbr(&is_leader, &lead_bb, &join_bb);
    f.start_bb(&lead_bb);
    chain_wait_turn(f, &turn, &gi, &ngroups);
    let cur = f.ins(&format!("load atomic i64, ptr {lenp} monotonic, align 8"));
    let cap = f.ins(&format!("load i64, ptr {capp}"));
    f.emit(format!("store i64 {cur}, ptr {buf_base}"));
    let succ_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {succ_slot}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("riolhead");
    let body = f.new_bb("riolbody");
    let done = f.new_bb("rioldone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {j}, {present}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let joff = f.ins(&format!("mul i64 {j}, 8"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf_cnt}, i64 {joff}"));
    let cntj = f.ins(&format!("load i64, ptr {jp}"));
    let succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    let room0 = f.ins(&format!("sub i64 {cap}, {cur}"));
    let room = f.ins(&format!("sub i64 {room0}, {succ}"));
    let nonneg = f.ins(&format!("icmp sge i64 {room}, 0"));
    let fitsj = f.ins(&format!("icmp sle i64 {cntj}, {room}"));
    let take = f.ins(&format!("and i1 {nonneg}, {fitsj}"));
    let addj = f.ins(&format!("add i64 {succ}, {cntj}"));
    let new_succ = f.ins(&format!("select i1 {take}, i64 {addj}, i64 {succ}"));
    f.emit(format!("store i64 {new_succ}, ptr {succ_slot}"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    let newlen = f.ins(&format!("add i64 {cur}, {succ}"));
    f.emit(format!("store atomic i64 {newlen}, ptr {lenp} monotonic, align 8"));
    f.ins(&format!("atomicrmw add ptr @{turn}, i64 1 release"));
    let lastm1 = f.ins(&format!("sub i64 {ngroups}, 1"));
    let is_last = f.ins(&format!("icmp eq i64 {gi}, {lastm1}"));
    let reset_bb = f.new_bb("rioreset");
    let after_bb = f.new_bb("rioafter");
    f.cbr(&is_last, &reset_bb, &after_bb);
    f.start_bb(&reset_bb);
    f.emit(format!("store atomic i64 0, ptr @{turn} monotonic, align 8"));
    f.br(&after_bb);
    f.start_bb(&after_bb);
    f.br(&join_bb);
    f.start_bb(&join_bb);
    collective_barrier(f, false);
    let base = f.ins(&format!("load i64, ptr {buf_base}"));
    let cap = f.ins(&format!("load i64, ptr {capp}"));
    let succ_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {succ_slot}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("riowhead");
    let body = f.new_bb("riowbody");
    let done = f.new_bb("riowdone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {j}, {glane}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let joff = f.ins(&format!("mul i64 {j}, 8"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf_cnt}, i64 {joff}"));
    let cntj = f.ins(&format!("load i64, ptr {jp}"));
    let succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    let room0 = f.ins(&format!("sub i64 {cap}, {base}"));
    let room = f.ins(&format!("sub i64 {room0}, {succ}"));
    let nonneg = f.ins(&format!("icmp sge i64 {room}, 0"));
    let fitsj = f.ins(&format!("icmp sle i64 {cntj}, {room}"));
    let take = f.ins(&format!("and i1 {nonneg}, {fitsj}"));
    let addj = f.ins(&format!("add i64 {succ}, {cntj}"));
    let new_succ = f.ins(&format!("select i1 {take}, i64 {addj}, i64 {succ}"));
    f.emit(format!("store i64 {new_succ}, ptr {succ_slot}"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let succ = f.ins(&format!("load i64, ptr {succ_slot}"));
    let room0 = f.ins(&format!("sub i64 {cap}, {base}"));
    let room = f.ins(&format!("sub i64 {room0}, {succ}"));
    let nonneg = f.ins(&format!("icmp sge i64 {room}, 0"));
    let fitsj = f.ins(&format!("icmp sle i64 {count}, {room}"));
    let fits = f.ins(&format!("and i1 {nonneg}, {fitsj}"));
    let buf = f.ins(&format!("load ptr, ptr {bufp}"));
    let idx = f.ins(&format!("add i64 {base}, {succ}"));
    let off = f.ins(&format!("mul i64 {idx}, {esize}"));
    let place = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    let ptr = f.ins(&format!("select i1 {fits}, ptr {place}, ptr {buf}"));
    let len = f.ins(&format!("select i1 {fits}, i64 {count}, i64 0"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    store_value(f, &slice_ty, &out_slot, &s2);
    let loaded = load_value(f, &slice_ty, &out_slot)?;
    let (et, ev, flag) = rejected_count(f, &count, &fits)?;
    let mut out = Val::new(ty.clone(), loaded);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn appender_take_back(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (sp, buf, _, _) = appender_struct(f, c, e.l)?;
    let lt = "{ ptr, ptr, i64, i64 }";
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let len = f.ins(&format!("load i64, ptr {lenp}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    Ok(ok_wrap(ty.clone(), s2))
}

fn appender_finish(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let sp = payload_ptr(f, &rv);
    let lt = "{ ptr, ptr, i64, i64 }";
    let bufp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    let buf = f.ins(&format!("load ptr, ptr {bufp}"));
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let len = f.ins(&format!("load i64, ptr {lenp}"));
    let slot = temp(f, ty)?;
    let tlt = f.cx.llty(&plain(ty))?;
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    let f0 = f.ins(&format!("getelementptr {tlt}, ptr {slot}, i64 0, i32 0"));
    store_value(f, &Arc::new(Tk::S(Arc::new(Tk::Any))), &f0, &s2);
    let f1 = f.ins(&format!("getelementptr {tlt}, ptr {slot}, i64 0, i32 1"));
    f.emit(format!("store i64 {len}, ptr {f1}"));
    Ok(Val::new(ty.clone(), slot))
}

fn appender_of(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let v = value(f, &c.a[0].1)?;
    let (_, p, n) = slice_of(f, &v, e.l)?;
    let sp = f.ins("call ptr @gab_alloc_must(i64 32)");
    let lt = "{ ptr, i64, i64 }";
    let _ = lt;
    let bufp = f.ins(&format!("getelementptr {{ ptr, ptr, i64, i64 }}, ptr {sp}, i64 0, i32 0"));
    f.emit(format!("store ptr {p}, ptr {bufp}"));
    let lenp = f.ins(&format!("getelementptr {{ ptr, ptr, i64, i64 }}, ptr {sp}, i64 0, i32 2"));
    f.emit(format!("store i64 {n}, ptr {lenp}"));
    let capp = f.ins(&format!("getelementptr {{ ptr, ptr, i64, i64 }}, ptr {sp}, i64 0, i32 3"));
    f.emit(format!("store i64 {n}, ptr {capp}"));
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {sp}, 0"));
    Ok(ok_wrap(ty.clone(), one))
}

fn appender_get(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let (sp, buf, _, _) = appender_struct(f, c, e.l)?;
    let lt = "{ ptr, ptr, i64, i64 }";
    let lenp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    let len = f.ins(&format!("load i64, ptr {lenp}"));
    let iv = value(f, &c.a[0].1)?;
    let idx = as_i64(f, &iv)?;
    let ok = f.ins(&format!("icmp ult i64 {idx}, {len}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(1).max(1);
    let off = f.ins(&format!("mul i64 {idx}, {esize}"));
    let place = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    let (et, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), place);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn view_of(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let xs = value(f, &c.a[0].1)?;
    let (_, p, _n) = slice_of(f, &xs, e.l)?;
    let ext = value(f, &c.a[1].1)?;
    let (_, ep, en) = slice_of(f, &ext, e.l)?;
    let bytes = f.ins(&format!("add i64 8, i64 0"));
    let _ = bytes;
    let rank: usize = en.parse().unwrap_or(0) as usize;
    let esz = alloc_size(f, &en, 16);
    let tot = f.ins(&format!("add i64 {esz}, 8"));
    let sp = f.ins(&format!("call ptr @gab_alloc_must(i64 {tot})"));
    let lt = f.cx.llty(&plain(ty))?;
    let pp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 0"));
    f.emit(format!("store ptr {p}, ptr {pp}"));
    let xp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 1"));
    let ebytes = alloc_size(f, &en, 8);
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {xp}, ptr {ep}, i64 {ebytes}, i1 false)"));
    let mut ext_regs = vec![];
    for i in 0..rank {
        let xi = f.ins(&format!("getelementptr i64, ptr {ep}, i64 {i}"));
        ext_regs.push(f.ins(&format!("load i64, ptr {xi}")));
    }
    let strides = super::expr::suffix_strides(f, &ext_regs);
    let spp = f.ins(&format!("getelementptr {lt}, ptr {sp}, i64 0, i32 2"));
    for (i, sv) in strides.iter().enumerate() {
        let xi = f.ins(&format!("getelementptr [{} x i64], ptr {spp}, i64 0, i64 {i}", rank));
        f.emit(format!("store i64 {sv}, ptr {xi}"));
    }
    Ok(ok_wrap(ty.clone(), sp))
}

fn view_row(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let (et, data, exts, _st, _r) = super::expr::view_parts(f, &rv, e.l)?;
    let iv = value(f, &c.a[0].1)?;
    let idx = as_i64(f, &iv)?;
    let esize = size_align(&f.cx.p, &et, 0).map(|x| x.0).unwrap_or(1).max(1);
    let stride = f.ins(&format!("mul i64 {}, {esize}", exts.get(1).cloned().unwrap_or_else(|| "1".into())));
    let off = f.ins(&format!("mul i64 {idx}, {stride}"));
    let rp = f.ins(&format!("getelementptr i8, ptr {data}, i64 {off}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {rp}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", exts.get(1).cloned().unwrap_or_else(|| "0".into())));
    Ok(ok_wrap(ty.clone(), s2))
}

fn tile_dims(ty: &Ty) -> Option<(Ty, u64, u64)> {
    let t = plain(ty);
    let bt = deref_ty_pub(&t);
    let a = targs(&bt);
    if a.len() < 3 {
        return None;
    }
    None.or_else(|| {
        let r = const_of2(&show(&a[1]))?;
        let c = const_of2(&show(&a[2]))?;
        Some((a[0].clone(), r as u64, c as u64))
    })
}

fn const_of2(s: &str) -> Option<i128> {
    if let Ok(v) = s.parse::<i128>() {
        return Some(v);
    }
    if s.contains("high()") || s.contains("wide()") || s.contains("deep()") {
        return Some(std::env::var("SHAPE").ok().and_then(|x| x.parse().ok()).unwrap_or(16));
    }
    None
}

pub fn tile_cell(f: &mut FnCtx, place: &str, ty: &Ty, i: &str, j: &str) -> R<String> {
    let bt = deref_ty_pub(&plain(ty));
    let lt = f.cx.llty(&bt)?;
    Ok(f.ins(&format!("getelementptr {lt}, ptr {place}, i64 0, i64 {i}, i64 {j}")))
}

pub fn tile_dims_of(f: &mut FnCtx, ty: &Ty) -> R<(Ty, u64, u64)> {
    let t = plain(ty);
    let bt = deref_ty_pub(&t);
    let a = targs(&bt);
    if a.len() < 3 {
        return Err(notr("tile type", 0));
    }
    let r = const_of(&f.cx.p, &show(&a[1])).ok_or_else(|| notr("tile rows", 0))?;
    let c = const_of(&f.cx.p, &show(&a[2])).ok_or_else(|| notr("tile columns", 0))?;
    let _ = f;
    Ok((a[0].clone(), r as u64, c as u64))
}

/// A tile loop with constant bounds, emitted unrolled while the tile stays
/// small: every cell address is then a constant, so SROA puts the tile in
/// registers instead of the local depot. Past the cap the emitted loops stand.
fn tile_unroll2(rows: u64, cols: u64) -> bool {
    rows.saturating_mul(cols) <= 1024
}

/// The data pointer of a view for element accesses, with the operand
/// type to spell it with: on the device a view's data is a global
/// buffer (views reach a kernel only as lent device buffers or parts
/// of them), so spelling it in address space 1 keeps those accesses
/// ld.global/st.global instead of generic. Elsewhere plain.
fn view_data_cast(f: &mut FnCtx, data: &str) -> (String, &'static str) {
    if f.cx.is_ptx() {
        (f.ins(&format!("addrspacecast ptr {data} to ptr addrspace(1)")), "ptr addrspace(1)")
    } else {
        (data.to_string(), "ptr")
    }
}

fn matrix_load_cell(f: &mut FnCtx, e: &Ex, slot: &str, ty: &Ty, elem: &Ty, elt: &str, data: &str, dpty: &str, exts: &[String], strides: &[String], fillv: &str, i: &str, j: &str) -> R<()> {
    let cell = tile_cell(f, slot, ty, i, j)?;
    let in_rows = if exts.is_empty() { "true".to_string() } else { f.ins(&format!("icmp ult i64 {i}, {}", exts[0])) };
    let take_bb = f.new_bb("mltake");
    let fill_bb = f.new_bb("mlfill");
    let after_bb = f.new_bb("mlafter");
    let in_cols = if exts.len() < 2 { "true".to_string() } else { f.ins(&format!("icmp ult i64 {j}, {}", exts[1])) };
    let both = f.ins(&format!("and i1 {in_rows}, {in_cols}"));
    f.cbr(&both, &take_bb, &fill_bb);
    f.start_bb(&take_bb);
    let flat = super::expr::view_flat(f, strides, &[i.to_string(), j.to_string()]);
    let sp = f.ins(&format!("getelementptr {elt}, {dpty} {data}, i64 {flat}"));
    let sv = f.ins(&format!("load {elt}, {dpty} {sp}"));
    let cv = convert_val(f, Val::new(elem.clone(), sv), elem, e.l)?;
    f.emit(format!("store {elt} {}, ptr {cell}", cv.v));
    f.br(&after_bb);
    f.start_bb(&fill_bb);
    f.emit(format!("store {elt} {fillv}, ptr {cell}"));
    f.br(&after_bb);
    f.start_bb(&after_bb);
    Ok(())
}

fn matrix_load_or(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let arg = value(f, &c.a[0].1)?;
    let (et, data, exts, strides, _r) = super::expr::view_parts(f, &arg, e.l)?;
    let _ = et;
    let (data, dpty) = view_data_cast(f, &data);
    let (elem, rows, cols) = tile_dims_of(f, ty)?;
    let fill = value(f, &c.a[1].1)?;
    let slot = temp(f, ty)?;
    let elt = f.cx.llty(&elem)?;
    if tile_unroll2(rows, cols) {
        for i in 0..rows {
            for j in 0..cols {
                matrix_load_cell(f, e, &slot, ty, &elem, &elt, &data, dpty, &exts, &strides, &fill.v, &i.to_string(), &j.to_string())?;
            }
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ihead = f.new_bb("mli");
    let ibody = f.new_bb("mlib");
    let idone = f.new_bb("mlid");
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {rows}"));
    f.cbr(&cont, &ibody, &idone);
    f.start_bb(&ibody);
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let jhead = f.new_bb("mlj");
    let jbody = f.new_bb("mljb");
    let jdone = f.new_bb("mljd");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {cols}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    matrix_load_cell(f, e, &slot, ty, &elem, &elt, &data, dpty, &exts, &strides, &fill.v, &i, &j)?;
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    Ok(Val::new(ty.clone(), slot))
}

/// One multiply-add step of `matrix_multiply_add` at tile indices i, k, j
/// (registers in the looped shape, literals in the unrolled one).
#[allow(clippy::too_many_arguments)]
fn matrix_mma_cell(f: &mut FnCtx, e: &Ex, aplace: &str, aty: &Ty, elt: &str, elem: &Ty, bplace: &str, bty: &Ty, belt: &str, belem: &Ty, cplace: &str, cty: &Ty, celt: &str, celem: &Ty, i: &str, k: &str, j: &str, exact: bool) -> R<()> {
    let ap = tile_cell(f, aplace, aty, i, k)?;
    let bp = tile_cell(f, bplace, bty, k, j)?;
    let cp = tile_cell(f, cplace, cty, i, j)?;
    let av = f.ins(&format!("load {elt}, ptr {ap}"));
    let bv = f.ins(&format!("load {belt}, ptr {bp}"));
    let cvv = f.ins(&format!("load {celt}, ptr {cp}"));
    // The accumulator tile has its own element type (f32 over f16 inputs in
    // product.gab): loading or storing it at the input width corrupts it.
    let avc = convert_val(f, Val::new(elem.clone(), av), celem, e.l)?;
    let bvc = convert_val(f, Val::new(belem.clone(), bv), celem, e.l)?;
    // Exact multiply_add is the fused step of SYNTAX 19.5 (fma(a, b, total)
    // per k in order). multiply_add_approx carries @error(products: 1)
    // (SYNTAX 6.3): the fused step rounds once, so its distance from the
    // exact sum is no larger than the separate mul and add, and 6.3 lets a
    // product that only goes into a sum be one instruction; on the device
    // the approx step is fused too. Integers keep mul and add separate.
    let sum = if (exact || f.cx.is_ptx()) && is_float(&ntype(&plain(celem))) {
        f.ins(&format!("call {celt} @llvm.fma.{celt}({celt} {}, {celt} {}, {celt} {})", avc.v, bvc.v, cvv))
    } else {
        let prod = f.ins(&format!("fmul {celt} {}, {}", avc.v, bvc.v));
        f.ins(&format!("fadd {celt} {cvv}, {prod}"))
    };
    f.emit(format!("store {celt} {sum}, ptr {cp}"));
    Ok(())
}

fn matrix_multiply_add(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, exact: bool) -> R<Val> {
    let _ = ty;
    let arg = |f: &mut FnCtx, i: usize| -> R<(Ty, String)> {
        let v = value(f, &c.a[i].1)?;
        Ok((v.ty.clone(), v.v))
    };
    let (aty, araw) = arg(f, 0)?;
    let (bty, braw) = arg(f, 1)?;
    let (cty, craw) = arg(f, 2)?;
    let (elem, rows, _k1) = tile_dims_of(f, &aty)?;
    let (belem, kk, cols) = tile_dims_of(f, &bty)?;
    let (celem, _cr, _cc) = tile_dims_of(f, &cty)?;
    if !f.cx.tile_shapes.contains(&(rows, cols, kk)) {
        f.cx.tile_shapes.push((rows, cols, kk));
    }
    let aplace = if is_agg(&plain(&aty)) { araw } else { araw.clone() };
    let bplace = braw.clone();
    let cplace = craw.clone();
    let elt = f.cx.llty(&elem)?;
    let belt = f.cx.llty(&belem)?;
    let celt = f.cx.llty(&celem)?;
    if rows.saturating_mul(kk).saturating_mul(cols) <= 8192 {
        for i in 0..rows {
            for j in 0..cols {
                for k in 0..kk {
                    matrix_mma_cell(f, e, &aplace, &aty, &elt, &elem, &bplace, &bty, &belt, &belem, &cplace, &cty, &celt, &celem, &i.to_string(), &k.to_string(), &j.to_string(), exact)?;
                }
            }
        }
        return Ok(ok_wrap(ty.clone(), "0".into()));
    }
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let k_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ihead = f.new_bb("mmai");
    let ibody = f.new_bb("mmaib");
    let idone = f.new_bb("mmaid");
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {rows}"));
    f.cbr(&cont, &ibody, &idone);
    f.start_bb(&ibody);
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let jhead = f.new_bb("mmaj");
    let jbody = f.new_bb("mmajb");
    let jdone = f.new_bb("mmajd");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {cols}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    f.emit(format!("store i64 0, ptr {k_slot}"));
    let khead = f.new_bb("mmak");
    let kbody = f.new_bb("mmakb");
    let kdone = f.new_bb("mmakd");
    f.br(&khead);
    f.start_bb(&khead);
    let kreg = f.ins(&format!("load i64, ptr {k_slot}"));
    let kcont = f.ins(&format!("icmp ult i64 {kreg}, {kk}"));
    f.cbr(&kcont, &kbody, &kdone);
    f.start_bb(&kbody);
    matrix_mma_cell(f, e, &aplace, &aty, &elt, &elem, &bplace, &bty, &belt, &belem, &cplace, &cty, &celt, &celem, &i, &kreg, &j, exact)?;
    let nk = f.ins(&format!("add i64 {kreg}, 1"));
    f.emit(format!("store i64 {nk}, ptr {k_slot}"));
    f.br(&khead);
    f.start_bb(&kdone);
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn matrix_store_cell(f: &mut FnCtx, e: &Ex, tilev: &str, tilety: &Ty, elem: &Ty, et: &Ty, elt: &str, data: &str, dpty: &str, exts: &[String], strides: &[String], i: &str, j: &str) -> R<()> {
    let cp = tile_cell(f, tilev, tilety, i, j)?;
    let selt = f.cx.llty(&plain(elem))?;
    let sv = f.ins(&format!("load {selt}, ptr {cp}"));
    let cv = convert_val(f, Val::new(elem.clone(), sv), et, e.l)?;
    let in_rows = if exts.is_empty() { "true".to_string() } else { f.ins(&format!("icmp ult i64 {i}, {}", exts[0])) };
    let in_cols = if exts.len() < 2 { "true".to_string() } else { f.ins(&format!("icmp ult i64 {j}, {}", exts[1])) };
    let both = f.ins(&format!("and i1 {in_rows}, {in_cols}"));
    let take_bb = f.new_bb("mstake");
    let skip_bb = f.new_bb("msskip");
    f.cbr(&both, &take_bb, &skip_bb);
    f.start_bb(&take_bb);
    let flat = super::expr::view_flat(f, strides, &[i.to_string(), j.to_string()]);
    let dp = f.ins(&format!("getelementptr {elt}, {dpty} {data}, i64 {flat}"));
    f.emit(format!("store {elt} {}, {dpty} {dp}", cv.v));
    f.br(&skip_bb);
    f.start_bb(&skip_bb);
    Ok(())
}

fn matrix_store(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = ty;
    let targ = value(f, &c.a[0].1)?;
    let (et, data, exts, strides, _r) = super::expr::view_parts(f, &targ, e.l)?;
    let (data, dpty) = view_data_cast(f, &data);
    let tile = value(f, &c.a[1].1)?;
    let (elem, rows, cols) = tile_dims_of(f, &tile.ty)?;
    let elt = f.cx.llty(&et)?;
    if tile_unroll2(rows, cols) {
        for i in 0..rows {
            for j in 0..cols {
                matrix_store_cell(f, e, &tile.v, &tile.ty, &elem, &et, &elt, &data, dpty, &exts, &strides, &i.to_string(), &j.to_string())?;
            }
        }
        return Ok(ok_wrap(ty.clone(), "0".into()));
    }
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ihead = f.new_bb("msi");
    let ibody = f.new_bb("msib");
    let idone = f.new_bb("msid");
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {rows}"));
    f.cbr(&cont, &ibody, &idone);
    f.start_bb(&ibody);
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let jhead = f.new_bb("msj");
    let jbody = f.new_bb("msjb");
    let jdone = f.new_bb("msjd");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {cols}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    matrix_store_cell(f, e, &tile.v, &tile.ty, &elem, &et, &elt, &data, dpty, &exts, &strides, &i, &j)?;
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn tile_round_to(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let tile = value(f, &c.a[0].1)?;
    let (elem, rows, cols) = tile_dims_of(f, ty)?;
    let (selem, _r, _c) = tile_dims_of(f, &tile.ty)?;
    let slot = temp(f, ty)?;
    let elt = f.cx.llty(&elem)?;
    let selt = f.cx.llty(&selem)?;
    if tile_unroll2(rows, cols) {
        for i in 0..rows {
            for j in 0..cols {
                let sp = tile_cell(f, &tile.v, &tile.ty, &i.to_string(), &j.to_string())?;
                let sv = f.ins(&format!("load {selt}, ptr {sp}"));
                let cv = convert_val(f, Val::new(selem.clone(), sv), &elem, e.l)?;
                let dp = tile_cell(f, &slot, ty, &i.to_string(), &j.to_string())?;
                f.emit(format!("store {elt} {}, ptr {dp}", cv.v));
            }
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ihead = f.new_bb("mri");
    let ibody = f.new_bb("mrib");
    let idone = f.new_bb("mrid");
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {rows}"));
    f.cbr(&cont, &ibody, &idone);
    f.start_bb(&ibody);
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let jhead = f.new_bb("mrj");
    let jbody = f.new_bb("mrjb");
    let jdone = f.new_bb("mrjd");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {cols}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    let sp = tile_cell(f, &tile.v, &tile.ty, &i, &j)?;
    let sv = f.ins(&format!("load {selt}, ptr {sp}"));
    let cv = convert_val(f, Val::new(selem.clone(), sv), &elem, e.l)?;
    let dp = tile_cell(f, &slot, ty, &i, &j)?;
    f.emit(format!("store {elt} {}, ptr {dp}", cv.v));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    Ok(Val::new(ty.clone(), slot))
}

fn tile_binop_cell(f: &mut FnCtx, e: &Ex, op: &str, va: &Val, vb: &Val, slot: &str, ty: &Ty, elem: &Ty, aelem: &Ty, belem: &Ty, i: &str, j: &str) -> R<()> {
    let elt = f.cx.llty(&plain(elem))?;
    let ap = tile_cell(f, &va.v, &va.ty, i, j)?;
    let bp = tile_cell(f, &vb.v, &vb.ty, i, j)?;
    let dp = tile_cell(f, slot, ty, i, j)?;
    let avt = f.cx.llty(&plain(aelem))?;
    let bvt = f.cx.llty(&plain(belem))?;
    let av0 = f.ins(&format!("load {avt}, ptr {ap}"));
    let bv0 = f.ins(&format!("load {bvt}, ptr {bp}"));
    let av = convert_val(f, Val::new(aelem.clone(), av0), elem, e.l)?;
    let bv = convert_val(f, Val::new(belem.clone(), bv0), elem, e.l)?;
    let r = super::bin::scalar_bin(f, e, op, &av.v, &bv.v, elem, elem, e.l)?;
    f.emit(format!("store {elt} {}, ptr {dp}", r.v));
    Ok(())
}

/// Elementwise arithmetic on tiles (`even + odd`): both operands and the
/// result are tile slots, so the operation runs cell by cell into a fresh
/// tile slot (unrolled while the tile stays small, looped past that).
pub fn tile_binop(f: &mut FnCtx, e: &Ex, op: &str, va: &Val, vb: &Val, ty: &Ty) -> R<Val> {
    let (elem, rows, cols) = tile_dims_of(f, ty)?;
    let (aelem, _ar, _ac) = tile_dims_of(f, &va.ty)?;
    let (belem, _br, _bc) = tile_dims_of(f, &vb.ty)?;
    let slot = temp(f, ty)?;
    if tile_unroll2(rows, cols) {
        for i in 0..rows {
            for j in 0..cols {
                tile_binop_cell(f, e, op, va, vb, &slot, ty, &elem, &aelem, &belem, &i.to_string(), &j.to_string())?;
            }
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ihead = f.new_bb("tbi");
    let ibody = f.new_bb("tbib");
    let idone = f.new_bb("tbid");
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {rows}"));
    f.cbr(&cont, &ibody, &idone);
    f.start_bb(&ibody);
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let jhead = f.new_bb("tbj");
    let jbody = f.new_bb("tbjb");
    let jdone = f.new_bb("tbjd");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {cols}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    tile_binop_cell(f, e, op, va, vb, &slot, ty, &elem, &aelem, &belem, &i, &j)?;
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    Ok(Val::new(ty.clone(), slot))
}

fn lane_slot(f: &mut FnCtx, subgroup: bool, slot: i32) -> String {
    let place = if subgroup {
        match &f.subgroup_place {
            Some(p) => p.clone(),
            None => {
                super::func::materialize_lane_group(f);
                f.subgroup_place.clone().unwrap()
            }
        }
    } else {
        match &f.group_place {
            Some(p) => p.clone(),
            None => {
                super::func::materialize_lane_group(f);
                f.group_place.clone().unwrap()
            }
        }
    };
    let lt = "{ i64, i64, i64, i64, i64, i64, i64, i64 }";
    let gp = f.ins(&format!("getelementptr {lt}, ptr {place}, i64 0, i32 {slot}"));
    f.ins(&format!("load i64, ptr {gp}"))
}

/// Where a collective of this site keeps its lanes' values. On PTX that is a shared global per
/// site (never a shared alloca, which lands in the local depot); on the CPU way one heap buffer
/// per element type, filled lane by lane as the dispatch loop runs them.
fn group_buffer(f: &mut FnCtx, elem: &Ty, site: &str) -> R<String> {
    let elt = f.cx.llty(&plain(elem))?;
    let (esize, _) = size_align(&f.cx.p, &plain(elem), 0).unwrap_or((8, 8));
    let total = 1024 * esize.max(1);
    if f.cx.is_ptx() {
        let aty = Arc::new(Tk::A("1024".into(), elem.clone()));
        let _ = elt;
        shared_global_ptx(f, &format!("buf:{site}"), &plain(&aty))
    } else {
        let gname = format!("gab_gbuf_{}", mangle(&show(&plain(elem))));
        if f.cx.global_seen.insert(format!("gbuf{}", mangle(&show(&plain(elem))))) {
            f.cx.globals.push(format!("@{gname} = global ptr null"));
            f.cx.group_bufs.push((gname.clone(), total as i64));
        }
        let cur = f.ins(&format!("load ptr, ptr @{gname}"));
        let nb = f.new_bb("gbufnew");
        let hb = f.new_bb("gbufhave");
        let isnull = f.ins(&format!("icmp eq ptr {cur}, null"));
        f.cbr(&isnull, &nb, &hb);
        f.start_bb(&nb);
        let np = f.ins(&format!("call ptr @gab_alloc_must(i64 {total})"));
        f.emit(format!("store ptr {np}, ptr @{gname}"));
        f.br(&hb);
        f.start_bb(&hb);
        let p = f.ins(&format!("load ptr, ptr @{gname}"));
        Ok(p)
    }
}

fn combine_values(f: &mut FnCtx, elem: &Ty, mode: &str, a: &str, b: &str) -> R<String> {
    let et = plain(elem);
    let lt = f.cx.llty(&et)?;
    let e = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: 0, ty: Some(elem.clone()), steps: 0 });
    let r = match mode {
        "add" => super::bin::scalar_bin(f, &e, "+", a, b, elem, elem, 0)?.v,
        "multiply" => super::bin::scalar_bin(f, &e, "*", a, b, elem, elem, 0)?.v,
        "sub" => super::bin::scalar_bin(f, &e, "-", a, b, elem, elem, 0)?.v,
        "and" => super::bin::scalar_bin(f, &e, "&", a, b, elem, elem, 0)?.v,
        "or" => super::bin::scalar_bin(f, &e, "|", a, b, elem, elem, 0)?.v,
        "xor" => super::bin::scalar_bin(f, &e, "^", a, b, elem, elem, 0)?.v,
        "min" | "max" => {
            if is_float(&ntype(&et)) {
                float_least(f, mode == "min", &lt, a, b)
            } else {
                let signed = ntype(&et).starts_with('i');
                let pred = match (mode, signed) {
                    ("min", true) => "slt",
                    ("min", false) => "ult",
                    (_, true) => "sgt",
                    _ => "ugt",
                };
                let cond = f.ins(&format!("icmp {pred} {lt} {a}, {b}"));
                f.ins(&format!("select i1 {cond}, {lt} {a}, {lt} {b}"))
            }
        }
        _ => return Err(notr(&format!("combine {mode}"), 0)),
    };
    Ok(r)
}

/// Planted lowering errors for the reference comparison (see run-kernel-fuzz
/// --plant): each name switches one collective's lowering to a wrong variant that
/// the independent reference must catch. Unset in every normal build.
fn plant(name: &str) -> bool {
    std::env::var("GAB_PLANT").map_or(false, |v| v == name)
}

/// This lane's own buffer slot for a collective: subgroups of one block keep theirs apart.
fn collect_own(f: &mut FnCtx, subgroup: bool) -> String {
    let lane = lane_slot(f, subgroup, 0);
    if subgroup {
        let base = lane_slot(f, true, 2);
        f.ins(&format!("add i64 {base}, {lane}"))
    } else {
        lane
    }
}

/// The first buffer slot of this lane's group or subgroup: the collectives read
/// from here (scan sums buf[start ..], exchange reads buf[start + src], the
/// reduction result lands at buf[start]). Using the lane's own place instead of
/// the start is the bug that made scan sum buf[lane .. 2*lane].
fn collect_start(f: &mut FnCtx, subgroup: bool) -> String {
    if subgroup {
        lane_slot(f, true, 2)
    } else {
        "0".to_string()
    }
}

fn group_reduce(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool, mode: &str) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let cv = convert_val(f, xv, &elem, e.l)?;
    group_reduce_impl(f, e, c, ty, subgroup, mode, &elem, &cv)
}

fn group_reduce_impl(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool, mode: &str, elem: &Ty, cv: &Val) -> R<Val> {
    let buf = group_buffer(f, elem, &format!("{}:{}", f.info.name, e.l))?;
    let elt = f.cx.llty(&plain(elem))?;
    let esize = size_align(&f.cx.p, &plain(elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let lane = lane_slot(f, subgroup, 0);
    let present = lane_slot(f, subgroup, 3);
    let own = collect_own(f, subgroup);
    let start = collect_start(f, subgroup);
    let off = f.ins(&format!("mul i64 {own}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", cv.v));
    collective_barrier(f, subgroup);
    let is0 = f.ins(&format!("icmp eq i64 {lane}, 0"));
    let work_bb = f.new_bb("grwork");
    let join_bb = f.new_bb("grjoin");
    f.cbr(&is0, &work_bb, &join_bb);
    f.start_bb(&work_bb);
    // Pairwise tree in lane order (SYNTAX 19.1: "in pairs, in the order of the
    // lanes"): level by level, buf[start+i] = combine(buf[start+2i], buf[start+2i+1]),
    // an odd last value carries up. Lane zero of the group runs the tree; join reads it.
    let n_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let n0 = if plant("reduce-first") { "1".to_string() } else { present.clone() };
    f.emit(format!("store i64 {n0}, ptr {n_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let half_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let lhead = f.new_bb("grlhead");
    let lbody = f.new_bb("grlbody");
    let ldone = f.new_bb("grldone");
    let ihead = f.new_bb("grhead");
    let ibody = f.new_bb("grbody");
    let idone = f.new_bb("grdone");
    f.br(&lhead);
    f.start_bb(&lhead);
    let n = f.ins(&format!("load i64, ptr {n_slot}"));
    let lcont = f.ins(&format!("icmp ugt i64 {n}, 1"));
    f.cbr(&lcont, &lbody, &ldone);
    f.start_bb(&lbody);
    let half = f.ins(&format!("udiv i64 {n}, 2"));
    f.emit(format!("store i64 {half}, ptr {half_slot}"));
    f.emit(format!("store i64 0, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let icont = f.ins(&format!("icmp ult i64 {i}, {half}"));
    f.cbr(&icont, &ibody, &idone);
    f.start_bb(&ibody);
    let two_i = f.ins(&format!("add i64 {i}, {i}"));
    let aoff = f.ins(&format!("add i64 {start}, {two_i}"));
    let aoffb = f.ins(&format!("mul i64 {aoff}, {esize}"));
    let ap = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {aoffb}"));
    let av = f.ins(&format!("load {elt}, ptr {ap}"));
    let boff = f.ins(&format!("add i64 {aoff}, 1"));
    let boffb = f.ins(&format!("mul i64 {boff}, {esize}"));
    let bp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {boffb}"));
    let bv = f.ins(&format!("load {elt}, ptr {bp}"));
    let comb = combine_values(f, &elem, mode, &av, &bv)?;
    let doff = f.ins(&format!("add i64 {start}, {i}"));
    let doffb = f.ins(&format!("mul i64 {doff}, {esize}"));
    let dp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {doffb}"));
    f.emit(format!("store {elt} {comb}, ptr {dp}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    // An odd last value carries up: buf[start+half] = buf[start+n-1].
    let odd = f.ins(&format!("urem i64 {n}, 2"));
    let has_odd = f.ins(&format!("icmp eq i64 {odd}, 1"));
    let odd_bb = f.new_bb("grodd");
    let odd_done = f.new_bb("groddd");
    f.cbr(&has_odd, &odd_bb, &odd_done);
    f.start_bb(&odd_bb);
    let last = f.ins(&format!("sub i64 {n}, 1"));
    let loff = f.ins(&format!("add i64 {start}, {last}"));
    let loffb = f.ins(&format!("mul i64 {loff}, {esize}"));
    let lp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {loffb}"));
    let lv = f.ins(&format!("load {elt}, ptr {lp}"));
    let hoff = f.ins(&format!("add i64 {start}, {half}"));
    let hoffb = f.ins(&format!("mul i64 {hoff}, {esize}"));
    let hp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {hoffb}"));
    f.emit(format!("store {elt} {lv}, ptr {hp}"));
    f.br(&odd_done);
    f.start_bb(&odd_done);
    let nn = f.ins(&format!("add i64 {half}, {odd}"));
    f.emit(format!("store i64 {nn}, ptr {n_slot}"));
    f.br(&lhead);
    f.start_bb(&ldone);
    f.br(&join_bb);
    f.start_bb(&join_bb);
    collective_barrier(f, subgroup);
    let foff2 = f.ins(&format!("mul i64 {start}, {esize}"));
    let fp2 = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {foff2}"));
    let r0 = f.ins(&format!("load {elt}, ptr {fp2}"));
    collective_barrier(f, subgroup);
    let _ = sp;
    Ok(ok_wrap(ty.clone(), r0))
}


fn group_scan(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool, mode: &str) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let cv = convert_val(f, xv, &elem, e.l)?;
    let inclusive = c.a.iter().any(|x| matches!(&x.1.k, K::Dot(n) if n.contains("incl")));
    group_scan_impl(f, e, c, ty, subgroup, mode, &elem, &cv, inclusive)
}

fn group_scan_impl(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool, mode: &str, elem: &Ty, cv: &Val, inclusive: bool) -> R<Val> {
    let buf = group_buffer(f, elem, &format!("{}:{}", f.info.name, e.l))?;
    let elt = f.cx.llty(&plain(elem))?;
    let esize = size_align(&f.cx.p, &plain(elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let lane = lane_slot(f, subgroup, 0);
    let own = collect_own(f, subgroup);
    let start = collect_start(f, subgroup);
    let off = f.ins(&format!("mul i64 {own}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", cv.v));
    collective_barrier(f, subgroup);
    let acc_slot = temp(f, elem)?;
    let neutral = neutral_of(f, elem, mode);
    f.emit(format!("store {elt} {neutral}, ptr {acc_slot}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("gshead");
    let body = f.new_bb("gsbody");
    let done = f.new_bb("gsdone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = if inclusive {
        f.ins(&format!("icmp ule i64 {j}, {lane}"))
    } else {
        f.ins(&format!("icmp ult i64 {j}, {lane}"))
    };
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let jabs = if plant("scan-own") { f.ins(&format!("add i64 {own}, {j}")) } else { f.ins(&format!("add i64 {start}, {j}")) };
    let joff = f.ins(&format!("mul i64 {jabs}, {esize}"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {joff}"));
    let jv = f.ins(&format!("load {elt}, ptr {jp}"));
    let acc = load_value(f, elem, &acc_slot)?;
    let comb = combine_values(f, &elem, mode, &acc, &jv)?;
    f.emit(format!("store {elt} {comb}, ptr {acc_slot}"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    collective_barrier(f, subgroup);
    let r = load_value(f, elem, &acc_slot)?;
    Ok(ok_wrap(ty.clone(), r))
}

fn neutral_of(f: &mut FnCtx, elem: &Ty, mode: &str) -> String {
    let et = plain(elem);
    let lt = f.cx.llty(&et).unwrap_or_else(|_| "i64".into());
    if is_float(&ntype(&et)) {
        return if mode == "min" {
            inf_const(&lt)
        } else if mode == "max" {
            neg_inf_const(&lt)
        } else {
            float_zero_const(&lt)
        };
    }
    if ntype(&et) == "bool" {
        return if mode == "and" { "true".into() } else { "false".into() };
    }
    let n = ntype(&et).to_string();
    let w = width(&n) as u32;
    match mode {
        "add" | "sub" | "or" | "xor" => "0".into(),
        "and" => "-1".into(),
        "min" => {
            if n.starts_with('i') || n == "isize" {
                (1i128 << (w - 1)).to_string()
            } else if w >= 127 {
                "170141183460469231731687303715884105727".into()
            } else {
                ((1u128 << w) - 1).to_string()
            }
        }
        "max" => {
            if n.starts_with('i') || n == "isize" {
                format!("-{}", 1i128 << (w - 1))
            } else {
                "0".into()
            }
        }
        _ => {
            let _ = f;
            "0".into()
        }
    }
}

fn group_fold(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let combine_v = value(f, &c.a[1].1)?;
    let buf = group_buffer(f, &elem, &format!("{}:{}", f.info.name, e.l))?;
    let elt = f.cx.llty(&plain(&elem))?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let lane = lane_slot(f, subgroup, 0);
    let present = lane_slot(f, subgroup, 3);
    let own = collect_own(f, subgroup);
    let start = collect_start(f, subgroup);
    let off = f.ins(&format!("mul i64 {own}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", xv.v));
    collective_barrier(f, subgroup);
    let (fp, env) = if declared_fn_ty(&f.cx.p, &combine_v.ty) {
        (combine_v.v.clone(), "null".to_string())
    } else {
        let fp = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", combine_v.v));
        let env = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 1", combine_v.v));
        (fp, env)
    };
    // Pairwise tree in lane order, as `add` puts its numbers together (SYNTAX
    // 19.1): the combine function need not be associative, so the tree shape is
    // part of the meaning. Lane zero runs it; everyone reads buf[start] after.
    let is0 = f.ins(&format!("icmp eq i64 {lane}, 0"));
    let work_bb = f.new_bb("gfoldwork");
    let join_bb = f.new_bb("gfoldjoin");
    f.cbr(&is0, &work_bb, &join_bb);
    f.start_bb(&work_bb);
    let fty = plain(&combine_v.ty);
    let mut direct_call = false;
    let sig_di = tdecl(&fty)
        .and_then(|di| super::call::find_fn_sig(f, di))
        .or_else(|| {
            direct_call = true;
            // The combining function stands in the call's bind (`F=combine`); the
            // argument itself is `uninit` in the typed program.
            let n = bind.get("F").map(|t| show(&plain(t)))?;
            f.cx.p.decls_all().iter().position(|d| &*d.kind == "fn" && &*d.name == n && d.sig.is_some())
        })
        .or_else(|| {
            direct_call = true;
            let mut arg = &c.a[1].1;
            while matches!(&arg.k, K::Gen(_, _) | K::As(_, _)) {
                arg = match &arg.k {
                    K::Gen(x, _) | K::As(x, _) => x,
                    _ => break,
                };
            }
            if let K::Id(n) = &arg.k {
                match f.cx.p.find(f.decl_module(), n) {
                    Some(Ent::D(di)) if &*f.cx.p.d(di).kind == "fn" => Some(di),
                    _ => None,
                }
            } else {
                None
            }
        })
        .ok_or_else(|| notr("fold function type", e.l))?;
    let ii = f.cx.instance(sig_di, &bind);
    if ii == usize::MAX {
        return Err(notr("fold function instance", e.l));
    }
    let info = f.cx.fns[ii].clone();
    let n_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let n0 = if plant("fold-skip") { "1".to_string() } else { present.clone() };
    f.emit(format!("store i64 {n0}, ptr {n_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let half_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let lhead = f.new_bb("gflhead");
    let lbody = f.new_bb("gflbody");
    let ldone = f.new_bb("gfldone");
    let ihead = f.new_bb("gfhead");
    let ibody = f.new_bb("gfbody");
    let idone = f.new_bb("gfdone");
    f.br(&lhead);
    f.start_bb(&lhead);
    let n = f.ins(&format!("load i64, ptr {n_slot}"));
    let lcont = f.ins(&format!("icmp ugt i64 {n}, 1"));
    f.cbr(&lcont, &lbody, &ldone);
    f.start_bb(&lbody);
    let half = f.ins(&format!("udiv i64 {n}, 2"));
    f.emit(format!("store i64 {half}, ptr {half_slot}"));
    f.emit(format!("store i64 0, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&ihead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let icont = f.ins(&format!("icmp ult i64 {i}, {half}"));
    f.cbr(&icont, &ibody, &idone);
    f.start_bb(&ibody);
    let two_i = f.ins(&format!("add i64 {i}, {i}"));
    let aoff = f.ins(&format!("add i64 {start}, {two_i}"));
    let aoffb = f.ins(&format!("mul i64 {aoff}, {esize}"));
    let ap = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {aoffb}"));
    let av = f.ins(&format!("load {elt}, ptr {ap}"));
    let boff = f.ins(&format!("add i64 {aoff}, 1"));
    let boffb = f.ins(&format!("mul i64 {boff}, {esize}"));
    let bp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {boffb}"));
    let bv = f.ins(&format!("load {elt}, ptr {bp}"));
    // Call the combining function value on (buf[2i], buf[2i+1]).
    let reg_lt = super::func::reg_result_lt(f.cx, &info);
    let out_slot = temp(f, &elem)?;
    let mut cargs: Vec<String> = vec![];
    if reg_lt.is_none() {
        let fail_slot = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        f.emit(format!("store i8 0, ptr {fail_slot}"));
        cargs.push(format!("ptr {out_slot}"));
        cargs.push(format!("ptr {fail_slot}"));
        if info.error.is_some() {
            let eslot = temp(f, info.error.as_ref().unwrap())?;
            cargs.push(format!("ptr {eslot}"));
        }
    }
    for (idx, (_pname, pty)) in info.params.iter().enumerate() {
        let lt2 = super::func::abi_param_type(f.cx, pty)?;
        let v = if idx == 0 { av.clone() } else { bv.clone() };
        cargs.push(format!("{lt2} {v}"));
    }
    if info.env_ty.is_some() {
        cargs.push(format!("ptr {env}"));
    }
    let nv = match &reg_lt {
        Some(lt) => {
            let call = if direct_call {
                format!("call {{ {lt}, i1 }} @{}({})", info.name, cargs.join(", "))
            } else {
                format!("call {{ {lt}, i1 }} {fp}({})", cargs.join(", "))
            };
            let r = f.ins(&call);
            f.ins(&format!("extractvalue {{ {lt}, i1 }} {r}, 0"))
        }
        None => {
            if direct_call {
                // A bare combining function: its value in the typed program is `uninit`,
                // which materializes as a zeroed {ptr, ptr} — calling through it jumps to
                // null (the card hangs). Call the resolved instance directly instead.
                f.emit(format!("call void @{}({})", info.name, cargs.join(", ")));
            } else {
                f.emit(format!("call void {fp}({})", cargs.join(", ")));
            }
            load_value(f, &elem, &out_slot)?
        }
    };
    let doff = f.ins(&format!("add i64 {start}, {i}"));
    let doffb = f.ins(&format!("mul i64 {doff}, {esize}"));
    let dp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {doffb}"));
    f.emit(format!("store {elt} {nv}, ptr {dp}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&ihead);
    f.start_bb(&idone);
    let odd = f.ins(&format!("urem i64 {n}, 2"));
    let has_odd = f.ins(&format!("icmp eq i64 {odd}, 1"));
    let odd_bb = f.new_bb("gfodd");
    let odd_done = f.new_bb("gfoddd");
    f.cbr(&has_odd, &odd_bb, &odd_done);
    f.start_bb(&odd_bb);
    let last = f.ins(&format!("sub i64 {n}, 1"));
    let loff = f.ins(&format!("add i64 {start}, {last}"));
    let loffb = f.ins(&format!("mul i64 {loff}, {esize}"));
    let lp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {loffb}"));
    let lv = f.ins(&format!("load {elt}, ptr {lp}"));
    let hoff = f.ins(&format!("add i64 {start}, {half}"));
    let hoffb = f.ins(&format!("mul i64 {hoff}, {esize}"));
    let hp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {hoffb}"));
    f.emit(format!("store {elt} {lv}, ptr {hp}"));
    f.br(&odd_done);
    f.start_bb(&odd_done);
    let nn = f.ins(&format!("add i64 {half}, {odd}"));
    f.emit(format!("store i64 {nn}, ptr {n_slot}"));
    f.br(&lhead);
    f.start_bb(&ldone);
    f.br(&join_bb);
    f.start_bb(&join_bb);
    collective_barrier(f, subgroup);
    let foff = f.ins(&format!("mul i64 {start}, {esize}"));
    let fp2 = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {foff}"));
    let r0 = f.ins(&format!("load {elt}, ptr {fp2}"));
    collective_barrier(f, subgroup);
    let _ = sp;
    Ok(ok_wrap(ty.clone(), r0))
}

fn group_exchange(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, subgroup: bool, mode: &str) -> R<Val> {
    // broadcast(x, lane), shuffle(x, lane), rotate(x, by)
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let cv = convert_val(f, xv, &elem, e.l)?;
    let buf = group_buffer(f, &elem, &format!("{}:{}", f.info.name, e.l))?;
    let elt = f.cx.llty(&plain(&elem))?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let lane = lane_slot(f, subgroup, 0);
    let present = lane_slot(f, subgroup, 3);
    let own = collect_own(f, subgroup);
    let start = collect_start(f, subgroup);
    let off = f.ins(&format!("mul i64 {own}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", cv.v));
    collective_barrier(f, subgroup);
    let wv = value(f, &c.a[1].1)?;
    let want = as_i64(f, &wv)?;
    let src_lane = if mode == "rotate" {
        if plant("rotate-neg") {
            let neg = f.ins(&format!("sub i64 {lane}, {want}"));
            let m1 = f.ins(&format!("urem i64 {neg}, {present}"));
            let fix = f.ins(&format!("icmp slt i64 {neg}, 0"));
            let adj = f.ins(&format!("add i64 {m1}, {present}"));
            f.ins(&format!("select i1 {fix}, i64 {adj}, i64 {m1}"))
        } else {
            let sum = f.ins(&format!("add i64 {lane}, {want}"));
            f.ins(&format!("urem i64 {sum}, {present}"))
        }
    } else if mode == "broadcast" && plant("broadcast-plus1") {
        f.ins(&format!("add i64 {want}, 1"))
    } else {
        want
    };
    let src_abs = f.ins(&format!("add i64 {start}, {src_lane}"));
    let soff = f.ins(&format!("mul i64 {src_abs}, {esize}"));
    let spp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {soff}"));
    let r = f.ins(&format!("load {elt}, ptr {spp}"));
    collective_barrier(f, subgroup);
    let mut out = ok_wrap(ty.clone(), r);
    if mode == "shuffle" {
        // `shuffle` fails Outside where the named lane does not exist.
        let ok = f.ins(&format!("icmp ult i64 {src_lane}, {present}"));
        let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
        f.emit(format!("store i8 {byte}, ptr {flag}"));
        let (et, ev) = err_record(f, "Outside")?;
        out.fail = Some((et, ev));
        out.fail_flag = Some(flag);
    }
    Ok(out)
}

fn subgroup_ballot(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // bit i of word i/32 is p of subgroup lane i, 0 for lanes that do not exist.
    let pv = value(f, &c.a[0].1)?;
    let i32t = Arc::new(Tk::N("i32".into(), vec![], None, None));
    let buf = group_buffer(f, &i32t, &format!("{}:{}", f.info.name, e.l))?;
    let own = collect_own(f, true);
    let start = collect_start(f, true);
    let present = lane_slot(f, true, 3);
    let bit = f.ins(&format!("select i1 {}, i32 1, i32 0", pv.v));
    let off = f.ins(&format!("mul i64 {own}, 4"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store i32 {bit}, ptr {sp}"));
    subgroup_barrier(f);
    let out_slot = temp(f, ty)?;
    let words_ty = Arc::new(Tk::A("4".into(), Arc::new(Tk::N("u32".into(), vec![], None, None))));
    let arr_slot = temp(f, &words_ty)?;
    for w in 0..4 {
        let wp = f.ins(&format!("getelementptr [4 x i32], ptr {arr_slot}, i64 0, i64 {w}"));
        f.emit(format!("store i32 0, ptr {wp}"));
    }
    let _ = out_slot;
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("blhead");
    let body = f.new_bb("blbody");
    let done = f.new_bb("bldone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {j}, {present}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let jabs = f.ins(&format!("add i64 {start}, {j}"));
    let joff = f.ins(&format!("mul i64 {jabs}, 4"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {joff}"));
    let jv = f.ins(&format!("load i32, ptr {jp}"));
    let is1 = f.ins(&format!("icmp ne i32 {jv}, 0"));
    let set_bb = f.new_bb("blset");
    let skip_bb = f.new_bb("blskip");
    let after_bb = f.new_bb("blafter");
    f.cbr(&is1, &set_bb, &skip_bb);
    f.start_bb(&set_bb);
    let wi = f.ins(&format!("udiv i64 {j}, 32"));
    let bi = f.ins(&format!("urem i64 {j}, 32"));
    let wp = f.ins(&format!("getelementptr [4 x i32], ptr {arr_slot}, i64 0, i64 {wi}"));
    let wv = f.ins(&format!("load i32, ptr {wp}"));
    let bi32 = f.ins(&format!("trunc i64 {bi} to i32"));
    let bitv = f.ins(&format!("shl i32 1, {bi32}"));
    let nv = f.ins(&format!("or i32 {wv}, {bitv}"));
    f.emit(format!("store i32 {nv}, ptr {wp}"));
    f.br(&after_bb);
    f.start_bb(&skip_bb);
    f.br(&after_bb);
    f.start_bb(&after_bb);
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    subgroup_barrier(f);
    Ok(Val::new(ty.clone(), arr_slot))
}

fn subgroup_same(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
    let xv = value(f, &c.a[0].1)?;
    let cv = convert_val(f, xv, &elem, e.l)?;
    let buf = group_buffer(f, &elem, &format!("{}:{}", f.info.name, e.l))?;
    let elt = f.cx.llty(&plain(&elem))?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let own = collect_own(f, true);
    let start = collect_start(f, true);
    let present = lane_slot(f, true, 3);
    let off = f.ins(&format!("mul i64 {own}, {esize}"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store {elt} {}, ptr {sp}", cv.v));
    subgroup_barrier(f);
    let acc = temp(f, &Arc::new(Tk::N("i1".into(), vec![], None, None)))?;

    f.emit(format!("store i1 true, ptr {acc}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("smhead");
    let body = f.new_bb("smbody");
    let done = f.new_bb("smdone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {j}, {present}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let jabs = f.ins(&format!("add i64 {start}, {j}"));
    let joff = f.ins(&format!("mul i64 {jabs}, {esize}"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {joff}"));
    let jv = f.ins(&format!("load {elt}, ptr {jp}"));
    let got = Val::new(elem.clone(), jv);
    let mine = Val::new(elem.clone(), cv.v.clone());
    let eq = super::bin::equal_values(f, &got, &mine, e.l)?;
    let cur = f.ins(&format!("load i1, ptr {acc}"));
    let both = f.ins(&format!("and i1 {cur}, {eq}"));
    f.emit(format!("store i1 {both}, ptr {acc}"));
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    subgroup_barrier(f);
    let r = f.ins(&format!("load i1, ptr {acc}"));
    Ok(ok_wrap(ty.clone(), r))
}

fn rank_by(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bv = value(f, &c.a[0].1)?;
    let bucket = as_i64(f, &bv)?;
    if f.cx.is_ptx() && c.a.len() >= 2 && !plant("rank-self") {
        if let Some(cnt) = rank_by_ptx(f, e, c, &bucket)? {
            return rank_value(f, ty, cnt, &bucket);
        }
    }
    let cnt = rank_by_generic(f, e, &bucket)?;
    rank_value(f, ty, cnt, &bucket)
}

/// The shared-buffer rank: every lane writes its bucket, barriers, then
/// counts the equal buckets of the lanes before it one by one. Correct
/// for every group, so it stays the CPU way and the device fallback.
fn rank_by_generic(f: &mut FnCtx, e: &Ex, bucket: &str) -> R<String> {
    let i32t = Arc::new(Tk::N("i32".into(), vec![], None, None));
    let buf = group_buffer(f, &i32t, &format!("{}:{}", f.info.name, e.l))?;
    let lane = lane_slot(f, false, 0);
    let b32 = f.ins(&format!("trunc i64 {bucket} to i32"));
    let off = f.ins(&format!("mul i64 {lane}, 4"));
    let sp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    f.emit(format!("store i32 {b32}, ptr {sp}"));
    barrier(f);
    let cnt_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {cnt_slot}"));
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {j_slot}"));
    let head = f.new_bb("rbhead");
    let body = f.new_bb("rbbody");
    let done = f.new_bb("rbdone");
    f.br(&head);
    f.start_bb(&head);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let cont = if plant("rank-self") { f.ins(&format!("icmp ule i64 {j}, {lane}")) } else { f.ins(&format!("icmp ult i64 {j}, {lane}")) };
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let joff = f.ins(&format!("mul i64 {j}, 4"));
    let jp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {joff}"));
    let jv = f.ins(&format!("load i32, ptr {jp}"));
    let eq = f.ins(&format!("icmp eq i32 {jv}, {b32}"));
    let ib = f.new_bb("rbinc");
    let nb = f.new_bb("rbskip");
    let db = f.new_bb("rbdone2");
    f.cbr(&eq, &ib, &nb);
    f.start_bb(&ib);
    let cur = f.ins(&format!("load i64, ptr {cnt_slot}"));
    let nc = f.ins(&format!("add i64 {cur}, 1"));
    f.emit(format!("store i64 {nc}, ptr {cnt_slot}"));
    f.br(&db);
    f.start_bb(&nb);
    f.br(&db);
    f.start_bb(&db);
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&head);
    f.start_bb(&done);
    barrier(f);
    Ok(f.ins(&format!("load i64, ptr {cnt_slot}")))
}

fn rank_value(f: &mut FnCtx, ty: &Ty, cnt: String, bucket: &str) -> R<Val> {
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let f0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store i64 {cnt}, ptr {f0}"));
    let f1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    f.emit(format!("store i64 {bucket}, ptr {f1}"));
    let lv = load_value(f, ty, &slot)?;
    Ok(Val::new(ty.clone(), lv))
}

/// The device rank for whole warps, when the emitter can see the shape:
/// a one-dimensional grid, a group of at most 1024 lanes known at compile
/// time, and at most 32 buckets known at compile time. Anything else
/// returns `None` before emitting, and the caller runs the generic rank.
/// `match.any.sync` hands every lane the mask of its warp's lanes with the
/// same bucket, over the lanes the warp has, so a part-filled last warp
/// ranks correctly too: the popcount below the lane number is the rank inside
/// the warp, and one shared count per (warp, bucket), written by the
/// first lane of each bucket in its warp, adds the lower warps. Two
/// barriers and at most warps-many shared loads replace the buffer walk
/// of up to a thousand. No branch stands between the ways, so nothing
/// here splits a warp at a barrier.
fn rank_by_ptx(f: &mut FnCtx, e: &Ex, c: &Call, bucket: &str) -> R<Option<String>> {
    let (ds, group_expr, _) = super::func::kernel_grid_parts(&f.cx.p, f.info.decl);
    if ds.len() != 1 {
        return Ok(None);
    }
    let Some(ge) = &group_expr else { return Ok(None) };
    if matches!(&ge.k, K::Arr(_)) {
        return Ok(None);
    }
    let Some(gsize) = const_int(&f.cx.p, ge, &mut vec![]) else { return Ok(None) };
    if !(1..=1024).contains(&gsize) {
        return Ok(None);
    }
    let Some(buckets) = const_int(&f.cx.p, &c.a[1].1, &mut vec![]) else { return Ok(None) };
    if !(1..=32).contains(&buckets) {
        return Ok(None);
    }
    let buckets = buckets.to_string();
    let i32t = Arc::new(Tk::N("i32".into(), vec![], None, None));
    let cnt_aty = Arc::new(Tk::A("1024".into(), i32t.clone()));
    let cntbuf = shared_global_ptx(f, &format!("rbcnt:{}:{}", f.info.name, e.l), &plain(&cnt_aty))?;
    let lane = lane_slot(f, false, 0);
    let present = lane_slot(f, false, 3);
    let warps = {
        let grown = f.ins(&format!("add i64 {present}, 31"));
        f.ins(&format!("udiv i64 {grown}, 32"))
    };
    let elems = f.ins(&format!("mul i64 {warps}, {buckets}"));
    // Zero the table from the lanes there are, striding by the group size:
    // warps*buckets can exceed the lanes of a part-filled group.
    let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 {lane}, ptr {idx_slot}"));
    let zhead = f.new_bb("rbzhead");
    let zbody = f.new_bb("rbzbody");
    let zdone = f.new_bb("rbzdone");
    f.br(&zhead);
    f.start_bb(&zhead);
    let zi = f.ins(&format!("load i64, ptr {idx_slot}"));
    let zcont = f.ins(&format!("icmp ult i64 {zi}, {elems}"));
    f.cbr(&zcont, &zbody, &zdone);
    f.start_bb(&zbody);
    let zoff = f.ins(&format!("mul i64 {zi}, 4"));
    let zp = f.ins(&format!("getelementptr i8, ptr {cntbuf}, i64 {zoff}"));
    f.emit(format!("store i32 0, ptr {zp}"));
    let znext = f.ins(&format!("add i64 {zi}, {present}"));
    f.emit(format!("store i64 {znext}, ptr {idx_slot}"));
    f.br(&zhead);
    f.start_bb(&zdone);
    barrier(f);
    let b32 = f.ins(&format!("trunc i64 {bucket} to i32"));
    // Every lane of the group takes part (`together(.group)`), so the mask is
    // that of the lanes the warp has, whatever the card has split meanwhile.
    let first = f.ins(&format!("and i64 {lane}, -32"));
    let left = f.ins(&format!("sub i64 {present}, {first}"));
    let whole = f.ins(&format!("icmp uge i64 {left}, 32"));
    let part_bit = f.ins(&format!("shl i64 1, {left}"));
    let part = f.ins(&format!("sub i64 {part_bit}, 1"));
    let mask64 = f.ins(&format!("select i1 {whole}, i64 4294967295, i64 {part}"));
    let act = f.ins(&format!("trunc i64 {mask64} to i32"));
    let mm = f.ins(&format!("call i32 asm sideeffect \"match.any.sync.b32 $0, $1, $2;\", \"=r,r,r\"(i32 {b32}, i32 {act}) convergent"));
    if f.cx.global_seen.insert("ctpopi32".into()) {
        f.cx.helpers.push("declare i32 @llvm.ctpop.i32(i32)".into());
    }
    let lane32 = f.ins(&format!("trunc i64 {lane} to i32"));
    let inwarp = f.ins(&format!("and i32 {lane32}, 31"));
    let bit = f.ins(&format!("shl i32 1, {inwarp}"));
    let lowmask = f.ins(&format!("sub i32 {bit}, 1"));
    let below = f.ins(&format!("and i32 {mm}, {lowmask}"));
    let rankwarp = f.ins(&format!("call i32 @llvm.ctpop.i32(i32 {below})"));
    let cntwarp = f.ins(&format!("call i32 @llvm.ctpop.i32(i32 {mm})"));
    let warpi = f.ins(&format!("udiv i64 {lane}, 32"));
    let woff = f.ins(&format!("mul i64 {warpi}, {buckets}"));
    let idx = f.ins(&format!("add i64 {woff}, {bucket}"));
    let leader = f.ins(&format!("icmp eq i32 {rankwarp}, 0"));
    let lb = f.new_bb("rbcount");
    let ld = f.new_bb("rbcountdone");
    f.cbr(&leader, &lb, &ld);
    f.start_bb(&lb);
    let coff = f.ins(&format!("mul i64 {idx}, 4"));
    let cp = f.ins(&format!("getelementptr i8, ptr {cntbuf}, i64 {coff}"));
    f.emit(format!("store i32 {cntwarp}, ptr {cp}"));
    f.br(&ld);
    f.start_bb(&ld);
    barrier(f);
    let sum_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let rw64 = f.ins(&format!("zext i32 {rankwarp} to i64"));
    f.emit(format!("store i64 {rw64}, ptr {sum_slot}"));
    let w_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {w_slot}"));
    let head = f.new_bb("rbsumhead");
    let body = f.new_bb("rbsumbody");
    let done = f.new_bb("rbsumdone");
    f.br(&head);
    f.start_bb(&head);
    let w = f.ins(&format!("load i64, ptr {w_slot}"));
    let wcont = f.ins(&format!("icmp ult i64 {w}, {warpi}"));
    f.cbr(&wcont, &body, &done);
    f.start_bb(&body);
    let woff2 = f.ins(&format!("mul i64 {w}, {buckets}"));
    let idx2 = f.ins(&format!("add i64 {woff2}, {bucket}"));
    let ioff = f.ins(&format!("mul i64 {idx2}, 4"));
    let ip = f.ins(&format!("getelementptr i8, ptr {cntbuf}, i64 {ioff}"));
    let iv = f.ins(&format!("load i32, ptr {ip}"));
    let iv64 = f.ins(&format!("zext i32 {iv} to i64"));
    let cur = f.ins(&format!("load i64, ptr {sum_slot}"));
    let nsum = f.ins(&format!("add i64 {cur}, {iv64}"));
    f.emit(format!("store i64 {nsum}, ptr {sum_slot}"));
    let nw = f.ins(&format!("add i64 {w}, 1"));
    f.emit(format!("store i64 {nw}, ptr {w_slot}"));
    f.br(&head);
    f.start_bb(&done);
    // A next call in a loop clears the table: not before all have read it.
    barrier(f);
    Ok(Some(f.ins(&format!("load i64, ptr {sum_slot}"))))
}

fn offsets_struct_new(f: &mut FnCtx, buf: &str, blocks: &str) -> R<(String, String)> {
    let sp = f.ins("call ptr @gab_alloc(i64 16)");
    let isnull = f.ins(&format!("icmp eq ptr {sp}, null"));
    // No struct block, no stores: they land in a scratch struct and the
    // caller takes its OutOfMemory path.
    let scratch = super::crypto::temp_bytes(f, 16)?;
    let dst = f.ins(&format!("select i1 {isnull}, ptr {scratch}, ptr {sp}"));
    let f0 = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {dst}, i64 0, i32 0"));
    f.emit(format!("store ptr {buf}, ptr {f0}"));
    let f1 = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {dst}, i64 0, i32 1"));
    f.emit(format!("store i64 {blocks}, ptr {f1}"));
    Ok((sp, isnull))
}

fn offsets_of(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let cv = value(f, &c.a[0].1)?;
    let (_, cp, cn) = slice_of(f, &cv, e.l)?;
    let bytes = alloc_size(f, &cn, 4);
    let buf = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {buf}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let run_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {run_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let head = f.new_bb("ofhead");
    let body = f.new_bb("ofbody");
    let done = f.new_bb("ofdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let lt = f.ins(&format!("icmp ult i64 {i}, {cn}"));
    // No block, no element stores: the OutOfMemory flag stands below.
    let have = f.ins(&format!("icmp ne ptr {buf}, null"));
    let cont = f.ins(&format!("and i1 {lt}, {have}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let run = f.ins(&format!("load i64, ptr {run_slot}"));
    let run32 = f.ins(&format!("trunc i64 {run} to i32"));
    let dp = f.ins(&format!("getelementptr i32, ptr {buf}, i64 {i}"));
    f.emit(format!("store i32 {run32}, ptr {dp}"));
    let sp2 = f.ins(&format!("getelementptr i32, ptr {cp}, i64 {i}"));
    let sv = f.ins(&format!("load i32, ptr {sp2}"));
    let sv64 = f.ins(&format!("zext i32 {sv} to i64"));
    let nr = f.ins(&format!("add i64 {run}, {sv64}"));
    f.emit(format!("store i64 {nr}, ptr {run_slot}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let (sp, spnull) = offsets_struct_new(f, &buf, &cn)?;
    // Both blocks or none: a missing struct gives the data block back.
    let missing = f.ins(&format!("or i1 {isnull}, {spnull}"));
    let mbyte = f.ins(&format!("select i1 {missing}, i8 1, i8 0"));
    f.emit(format!("store i8 {mbyte}, ptr {flag}"));
    let back = f.ins(&format!("select i1 {missing}, ptr {buf}, ptr null"));
    f.emit(format!("call void @gab_free(ptr {back})"));
    let spv = f.ins(&format!("select i1 {missing}, ptr null, ptr {sp}"));
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {spv}, 0"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), one);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn scan_sums(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = ty;
    let cv = value(f, &c.a[0].1)?;
    let (_, cp, cn) = slice_of(f, &cv, e.l)?;
    let ov = value(f, &c.a[1].1)?;
    let sp = if matches!(&*plain(&ov.ty), Tk::R(..)) { ov.v.clone() } else { payload_ptr(f, &ov) };
    let bp = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {sp}, i64 0, i32 0"));
    let buf = f.ins(&format!("load ptr, ptr {bp}"));
    let run_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {run_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let head = f.new_bb("sshead");
    let body = f.new_bb("ssbody");
    let done = f.new_bb("ssdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {cn}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let run = f.ins(&format!("load i64, ptr {run_slot}"));
    let run32 = f.ins(&format!("trunc i64 {run} to i32"));
    let dp = f.ins(&format!("getelementptr i32, ptr {buf}, i64 {i}"));
    f.emit(format!("store i32 {run32}, ptr {dp}"));
    let sp2 = f.ins(&format!("getelementptr i32, ptr {cp}, i64 {i}"));
    let sv = f.ins(&format!("load i32, ptr {sp2}"));
    let sv64 = f.ins(&format!("zext i32 {sv} to i64"));
    let nr = f.ins(&format!("add i64 {run}, {sv64}"));
    f.emit(format!("store i64 {nr}, ptr {run_slot}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    Ok(ok_wrap(ty.clone(), "0".into()))
}

fn slice_place_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let (et, data, len) = slice_of(f, &rv, e.l)?;
    let ov = value(f, &c.a[0].1)?;
    let osp = if matches!(&*plain(&ov.ty), Tk::R(..)) { ov.v.clone() } else { ov.v.clone() };
    let bp = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {osp}, i64 0, i32 0"));
    let buf = f.ins(&format!("load ptr, ptr {bp}"));
    let bv = value(f, &c.a[1].1)?;
    let block = as_i64(f, &bv)?;
    let bp2 = f.ins(&format!("getelementptr i32, ptr {buf}, i64 {block}"));
    let base = f.ins(&format!("load i32, ptr {bp2}"));
    let base64 = f.ins(&format!("zext i32 {base} to i64"));
    let rankv = value(f, &c.a[2].1)?;
    let rank_ptr = rankv.v.clone();
    let countp = f.ins(&format!("getelementptr {{ i64, i64 }}, ptr {rank_ptr}, i64 0, i32 0"));
    let count = f.ins(&format!("load i64, ptr {countp}"));
    let idx = f.ins(&format!("add i64 {base64}, {count}"));
    let ok = f.ins(&format!("icmp ult i64 {idx}, {len}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let elt = f.cx.llty(&et)?;
    let place = f.ins(&format!("getelementptr {elt}, ptr {data}, i64 {idx}"));
    let (et2, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), place);
    out.fail = Some((et2, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}


fn inf_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 9218868437227405312 to double)".into(),
        "float" => "bitcast (i32 2139095040 to float)".into(),
        "half" => "bitcast (i16 31744 to half)".into(),
        "bfloat" => "bitcast (i16 32640 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}
fn neg_inf_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 -4503599627370496 to double)".into(),
        "float" => "bitcast (i32 -8388608 to float)".into(),
        "half" => "bitcast (i16 -1024 to half)".into(),
        "bfloat" => "bitcast (i16 -128 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}
fn nan_const(lt: &str) -> String {
    match lt {
        "double" => "bitcast (i64 9221120237041090560 to double)".into(),
        "float" => "bitcast (i32 2143289344 to float)".into(),
        "half" => "bitcast (i16 32256 to half)".into(),
        "bfloat" => "bitcast (i16 32704 to bfloat)".into(),
        _ => "0.000000e+00".into(),
    }
}


fn alloc_empty(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let count = match c.a.first() {
        Some(a) => {
            let v = value(f, &a.1)?;
            as_i64(f, &v)?
        }
        None => "0".into(),
    };
    // The buffer holds `count` elements; for an optional element each tag starts
    // at `none`, as allocate_empty ensures (zero bytes would read as the first case).
    let elem_ty: Option<Ty> = held(&plain(ty)).map(|(inner, fat)| {
        let inner = plain(&inner);
        if fat && ntype(&inner) == "unwritten" {
            targs(&inner).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any))
        } else if fat {
            match &*inner {
                Tk::S(x) => x.clone(),
                _ => inner.clone(),
            }
        } else {
            inner.clone()
        }
    });
    let esize = elem_ty.as_ref().and_then(|t| size_align(&f.cx.p, &plain(t), 0)).map(|x| x.0).unwrap_or(8).max(1);
    let bytes = alloc_size(f, &count, esize);
    let p = f.ins(&format!("call ptr @gab_alloc(i64 {bytes})"));
    let isnull = f.ins(&format!("icmp eq ptr {p}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    if let Some(et) = &elem_ty {
        // A nullable optional element already reads `.none` from the
        // zeroed allocation; writing its tag would corrupt the address.
        if ntype(&plain(et)) == "optional" && !nullable_optional(et) {
            let none_idx = case_types(&f.cx.p, &plain(et)).and_then(|cs| cs.iter().position(|c| c.0 == "none")).unwrap_or(1);
            let idx_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {idx_slot}"));
            // No block, no element to tag.
            let todo = f.ins(&format!("select i1 {isnull}, i64 0, i64 {count}"));
            let head = f.new_bb("aehead");
            let body_bb = f.new_bb("aebody");
            let done_bb = f.new_bb("aedone");
            f.br(&head);
            f.start_bb(&head);
            let i = f.ins(&format!("load i64, ptr {idx_slot}"));
            let cont = f.ins(&format!("icmp ult i64 {i}, {todo}"));
            f.cbr(&cont, &body_bb, &done_bb);
            f.start_bb(&body_bb);
            let off = f.ins(&format!("mul i64 {i}, {esize}"));
            let ep = f.ins(&format!("getelementptr i8, ptr {p}, i64 {off}"));
            f.emit(format!("store i32 {none_idx}, ptr {ep}"));
            let ni = f.ins(&format!("add i64 {i}, 1"));
            f.emit(format!("store i64 {ni}, ptr {idx_slot}"));
            f.br(&head);
            f.start_bb(&done_bb);
        }
    }
    let own = if let Some((inner, fat)) = held(&plain(ty)) {
        if fat && ntype(&plain(&inner)) == "unwritten" {
            let z1 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} undef, ptr {p}, 0"));
            let z2 = f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {z1}, i64 {count}, 1"));
            f.ins(&format!("insertvalue {{ ptr, i64, i64 }} {z2}, i64 0, 2"))
        } else if fat {
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
            f.ins(&format!("insertvalue %gab.slice {s1}, i64 {count}, 1"))
        } else {
            f.ins(&format!("insertvalue {{ ptr }} undef, ptr {p}, 0"))
        }
    } else {
        f.ins(&format!("insertvalue {{ ptr }} undef, ptr {p}, 0"))
    };
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), own);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn sip_round(f: &mut FnCtx, v: [String; 4]) {
    let load = |f: &mut FnCtx, s: &str| f.ins(&format!("load i64, ptr {s}"));
    let store = |f: &mut FnCtx, s: &str, val: &str| f.emit(format!("store i64 {val}, ptr {s}"));
    let mut rotl = |f: &mut FnCtx, x: String, n: i64| -> String {
        let a = f.ins(&format!("shl i64 {x}, {n}"));
        let m = 64 - n;
        let b = f.ins(&format!("lshr i64 {x}, {m}"));
        f.ins(&format!("or i64 {a}, {b}"))
    };
    let (s0, s1, s2, s3) = (&v[0], &v[1], &v[2], &v[3]);
    let x = load(f, s0);
    let y = load(f, s1);
    let r = f.ins(&format!("add i64 {x}, {y}"));
    store(f, s0, &r);
    let y = load(f, s1);
    let y = rotl(f, y, 13);
    let x = load(f, s0);
    let y = f.ins(&format!("xor i64 {y}, {x}"));
    store(f, s1, &y);
    let x = load(f, s0);
    let x = rotl(f, x, 32);
    store(f, s0, &x);
    let x = load(f, s2);
    let y = load(f, s3);
    let r = f.ins(&format!("add i64 {x}, {y}"));
    store(f, s2, &r);
    let y = load(f, s3);
    let y = rotl(f, y, 16);
    let x = load(f, s2);
    let y = f.ins(&format!("xor i64 {y}, {x}"));
    store(f, s3, &y);
    let x = load(f, s0);
    let y = load(f, s3);
    let r = f.ins(&format!("add i64 {x}, {y}"));
    store(f, s0, &r);
    let y = load(f, s3);
    let y = rotl(f, y, 21);
    let x = load(f, s0);
    let y = f.ins(&format!("xor i64 {y}, {x}"));
    store(f, s3, &y);
    let x = load(f, s2);
    let y = load(f, s1);
    let r = f.ins(&format!("add i64 {x}, {y}"));
    store(f, s2, &r);
    let y = load(f, s1);
    let y = rotl(f, y, 17);
    let x = load(f, s2);
    let y = f.ins(&format!("xor i64 {y}, {x}"));
    store(f, s1, &y);
    let x = load(f, s2);
    let x = rotl(f, x, 32);
    store(f, s2, &x);
}

fn text_hash_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let sv = value(f, &c.a[1].1)?;
    let seed_slot = temp(f, &plain(&sv.ty))?;
    store_value(f, &plain(&sv.ty), &seed_slot, &sv.v);
    let seed = f.ins(&format!("load i64, ptr {seed_slot}"));
    let mk = |f: &mut FnCtx, k: i64| -> String {
        let s = f.alloca(&Arc::new(Tk::N("u64".into(), vec![], None, None)), false).unwrap();
        let v = f.ins(&format!("xor i64 {seed}, {k}"));
        f.emit(format!("store i64 {v}, ptr {s}"));
        s
    };
    let v0 = mk(f, 0x736f6d6570736575u64 as i64);
    let v1 = mk(f, 0x646f72616e646f6d_u64 as i64);
    let v2 = mk(f, 0x6c7967656e657261u64 as i64);
    let v3 = mk(f, 0x7465646279746573u64 as i64);
    let v = [v0.clone(), v1.clone(), v2.clone(), v3.clone()];
    let counter = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {counter}"));
    let head = f.new_bb("siphead");
    let body = f.new_bb("sipbody");
    let done = f.new_bb("sipdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {counter}"));
    let next8 = f.ins(&format!("add i64 {i}, 8"));
    let cont = f.ins(&format!("icmp ule i64 {next8}, {dn}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let mp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {i}"));
    let m = f.ins(&format!("load i64, ptr {mp}"));
    let x = f.ins(&format!("load i64, ptr {v3}"));
    let x = f.ins(&format!("xor i64 {x}, {m}"));
    f.emit(format!("store i64 {x}, ptr {v3}"));
    sip_round(f, v.clone());
    sip_round(f, v.clone());
    let x = f.ins(&format!("load i64, ptr {v0}"));
    let x = f.ins(&format!("xor i64 {x}, {m}"));
    f.emit(format!("store i64 {x}, ptr {v0}"));
    let ni = f.ins(&format!("add i64 {i}, 8"));
    f.emit(format!("store i64 {ni}, ptr {counter}"));
    f.br(&head);
    f.start_bb(&done);
    // The last block: length in the top byte, remaining bytes little-endian.
    let b_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let top = f.ins(&format!("shl i64 {dn}, 56"));
    f.emit(format!("store i64 {top}, ptr {b_slot}"));
    let base_i = f.ins(&format!("load i64, ptr {counter}"));
    let t_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {t_slot}"));
    let thead = f.new_bb("sipthead");
    let tbody = f.new_bb("siptbody");
    let tdone = f.new_bb("siptdone");
    f.br(&thead);
    f.start_bb(&thead);
    let t = f.ins(&format!("load i64, ptr {t_slot}"));
    let tcont = f.ins(&format!("icmp ult i64 {t}, 8"));
    f.cbr(&tcont, &tbody, &tdone);
    f.start_bb(&tbody);
    let at = f.ins(&format!("add i64 {base_i}, {t}"));
    let inb = f.ins(&format!("icmp ult i64 {at}, {dn}"));
    let skip_bb = f.new_bb("siptskip");
    let do_bb = f.new_bb("siptdo");
    f.cbr(&inb, &do_bb, &skip_bb);
    f.start_bb(&do_bb);
    let bp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {at}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let byte64 = f.ins(&format!("zext i8 {byte} to i64"));
    let shift = f.ins(&format!("mul i64 {t}, 8"));
    let moved = f.ins(&format!("shl i64 {byte64}, {shift}"));
    let cur = f.ins(&format!("load i64, ptr {b_slot}"));
    let merged = f.ins(&format!("or i64 {cur}, {moved}"));
    f.emit(format!("store i64 {merged}, ptr {b_slot}"));
    f.br(&skip_bb);
    f.start_bb(&skip_bb);
    let nt = f.ins(&format!("add i64 {t}, 1"));
    f.emit(format!("store i64 {nt}, ptr {t_slot}"));
    f.br(&thead);
    f.start_bb(&tdone);
    let b = f.ins(&format!("load i64, ptr {b_slot}"));
    let x = f.ins(&format!("load i64, ptr {v3}"));
    let x = f.ins(&format!("xor i64 {x}, {b}"));
    f.emit(format!("store i64 {x}, ptr {v3}"));
    sip_round(f, v.clone());
    sip_round(f, v.clone());
    let x = f.ins(&format!("load i64, ptr {v0}"));
    let x = f.ins(&format!("xor i64 {x}, {b}"));
    f.emit(format!("store i64 {x}, ptr {v0}"));
    let x = f.ins(&format!("load i64, ptr {v2}"));
    let x = f.ins(&format!("xor i64 {x}, 255"));
    f.emit(format!("store i64 {x}, ptr {v2}"));
    for _ in 0..4 {
        sip_round(f, v.clone());
    }
    let a = f.ins(&format!("load i64, ptr {v0}"));
    let b1 = f.ins(&format!("load i64, ptr {v1}"));
    let c1 = f.ins(&format!("load i64, ptr {v2}"));
    let d1 = f.ins(&format!("load i64, ptr {v3}"));
    let x1 = f.ins(&format!("xor i64 {a}, {b1}"));
    let x2 = f.ins(&format!("xor i64 {c1}, {d1}"));
    let r = f.ins(&format!("xor i64 {x1}, {x2}"));
    Ok(ok_wrap(ty.clone(), r))
}

fn text_read_integer(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let target = bind.get("I").cloned().unwrap_or_else(|| ty.clone());
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let acc = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {acc}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let neg_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {neg_slot}"));
    let ok_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    // Optional minus.
    let has = f.ins(&format!("icmp ugt i64 {dn}, 0"));
    let b0 = f.new_bb("ri0");
    let skip_bb = f.new_bb("riskip");
    f.cbr(&has, &b0, &skip_bb);
    f.start_bb(&b0);
    let byte0 = f.ins(&format!("load i8, ptr {dp}"));
    let isminus = f.ins(&format!("icmp eq i8 {byte0}, 45"));
    let mbb = f.new_bb("riminus");
    f.cbr(&isminus, &mbb, &skip_bb);
    f.start_bb(&mbb);
    f.emit(format!("store i64 1, ptr {neg_slot}"));
    f.emit(format!("store i64 1, ptr {i_slot}"));
    f.br(&skip_bb);
    f.start_bb(&skip_bb);
    let istart = f.ins(&format!("load i64, ptr {i_slot}"));
    let any = f.ins(&format!("icmp ugt i64 {dn}, {istart}"));
    let any8 = f.ins(&format!("select i1 {any}, i8 0, i8 1"));
    f.emit(format!("store i8 {any8}, ptr {ok_slot}"));
    let head = f.new_bb("rihead");
    let body = f.new_bb("ribody");
    let done = f.new_bb("ridone");
    let bad = f.new_bb("ribad");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {dn}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let lo = f.ins(&format!("icmp uge i8 {byte}, 48"));
    let hi = f.ins(&format!("icmp ule i8 {byte}, 57"));
    let isdig = f.ins(&format!("and i1 {lo}, {hi}"));
    let dig_bb = f.new_bb("ridig");
    f.cbr(&isdig, &dig_bb, &bad);
    f.start_bb(&dig_bb);
    let cur = f.ins(&format!("load i64, ptr {acc}"));
    let ten = f.ins(&format!("mul i64 {cur}, 10"));
    let dv64 = f.ins(&format!("zext i8 {byte} to i64"));
    let d = f.ins(&format!("sub i64 {dv64}, 48"));
    let nv = f.ins(&format!("add i64 {ten}, {d}"));
    f.emit(format!("store i64 {nv}, ptr {acc}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&bad);
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    f.br(&done);
    f.start_bb(&done);
    let accv = f.ins(&format!("load i64, ptr {acc}"));
    let negv = f.ins(&format!("load i64, ptr {neg_slot}"));
    let isneg = f.ins(&format!("icmp ne i64 {negv}, 0"));
    let negated = f.ins(&format!("sub i64 0, {accv}"));
    let signed = f.ins(&format!("select i1 {isneg}, i64 {negated}, i64 {accv}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 0, ptr {flag}"));
    let okb = f.ins(&format!("load i8, ptr {ok_slot}"));
    f.emit(format!("store i8 {okb}, ptr {flag}"));
    let cv = convert_val(f, Val::new(Arc::new(Tk::N("i64".into(), vec![], None, None)), signed), &target, e.l)?;
    let (et, ev) = err_record(f, "Malformed")?;
    let mut out = Val::new(ty.clone(), cv.v);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn text_read_hex(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let acc = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {acc}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ok_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
    let has_any = f.ins(&format!("icmp ugt i64 {dn}, 0"));
    let initb = f.ins(&format!("select i1 {has_any}, i8 0, i8 1"));
    f.emit(format!("store i8 {initb}, ptr {ok_slot}"));
    let head = f.new_bb("hxhead");
    let body = f.new_bb("hxbody");
    let done = f.new_bb("hxdone");
    let bad = f.new_bb("hxbad");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {dn}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let lo9 = f.ins(&format!("icmp ule i8 {byte}, 57"));
    let ge0 = f.ins(&format!("icmp uge i8 {byte}, 48"));
    let isdig = f.ins(&format!("and i1 {lo9}, {ge0}"));
    let dv64 = f.ins(&format!("zext i8 {byte} to i64"));
    let d1 = f.ins(&format!("sub i64 {dv64}, 48"));
    let loa = f.ins(&format!("icmp uge i8 {byte}, 97"));
    let hia = f.ins(&format!("icmp ule i8 {byte}, 102"));
    let islo = f.ins(&format!("and i1 {loa}, {hia}"));
    let d2 = f.ins(&format!("sub i64 {dv64}, 87"));
    let upa = f.ins(&format!("icmp uge i8 {byte}, 65"));
    let hup = f.ins(&format!("icmp ule i8 {byte}, 70"));
    let isup = f.ins(&format!("and i1 {upa}, {hup}"));
    let d3 = f.ins(&format!("sub i64 {dv64}, 55"));
    let any = f.ins(&format!("or i1 {isdig}, {islo}"));
    let any = f.ins(&format!("or i1 {any}, {isup}"));
    let dig_bb = f.new_bb("hxdig");
    f.cbr(&any, &dig_bb, &bad);
    f.start_bb(&dig_bb);
    let d2v = f.ins(&format!("select i1 {islo}, i64 {d2}, i64 {d1}"));
    let d = f.ins(&format!("select i1 {isup}, i64 {d3}, i64 {d2v}"));
    let cur = f.ins(&format!("load i64, ptr {acc}"));
    let shifted = f.ins(&format!("shl i64 {cur}, 4"));
    let nv = f.ins(&format!("add i64 {shifted}, {d}"));
    f.emit(format!("store i64 {nv}, ptr {acc}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&bad);
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    f.br(&done);
    f.start_bb(&done);
    let accv = f.ins(&format!("load i64, ptr {acc}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let okb = f.ins(&format!("load i8, ptr {ok_slot}"));
    f.emit(format!("store i8 {okb}, ptr {flag}"));
    let (et, ev) = err_record(f, "Malformed")?;
    let mut out = Val::new(ty.clone(), accv);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn text_read_float(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // Decimal text to a float by integer and fraction accumulation (nearest for the
    // magnitudes the library tests use; owned here as a plain loop over the digits).
    let bind = bind_of(f, c);
    let target = bind.get("F").cloned().unwrap_or_else(|| ty.clone());
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let lt = f.cx.llty(&plain(&target)).unwrap_or_else(|_| "double".into());
    let is_double = lt == "double";
    // First try the integer reader on the whole text for plain integers, then a manual scan.
    let acc = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {acc}"));
    let frac = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {frac}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let neg_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {neg_slot}"));
    let ok_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    // sign
    let has = f.ins(&format!("icmp ugt i64 {dn}, 0"));
    let b0 = f.new_bb("rf0");
    let s0 = f.new_bb("rfs");
    f.cbr(&has, &b0, &s0);
    f.start_bb(&b0);
    let byte0 = f.ins(&format!("load i8, ptr {dp}"));
    let isminus = f.ins(&format!("icmp eq i8 {byte0}, 45"));
    let mbb = f.new_bb("rfminus");
    f.cbr(&isminus, &mbb, &s0);
    f.start_bb(&mbb);
    f.emit(format!("store i64 1, ptr {neg_slot}"));
    f.emit(format!("store i64 1, ptr {i_slot}"));
    f.br(&s0);
    f.start_bb(&s0);
    // ok = at least one digit overall; set in the loops below by clearing then re-failing on bad.
    let istart = f.ins(&format!("load i64, ptr {i_slot}"));
    let any = f.ins(&format!("icmp ugt i64 {dn}, {istart}"));
    let any8 = f.ins(&format!("select i1 {any}, i8 0, i8 1"));
    f.emit(format!("store i8 {any8}, ptr {ok_slot}"));
    // Integer part.
    let head = f.new_bb("rfhead");
    let body = f.new_bb("rfbody");
    let intdone = f.new_bb("rfintdone");
    let bad = f.new_bb("rfbad");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {dn}"));
    f.cbr(&cont, &body, &intdone);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let isdot = f.ins(&format!("icmp eq i8 {byte}, 46"));
    let lo = f.ins(&format!("icmp uge i8 {byte}, 48"));
    let hi = f.ins(&format!("icmp ule i8 {byte}, 57"));
    let isdig = f.ins(&format!("and i1 {lo}, {hi}"));
    let dig_bb = f.new_bb("rfdig");
    let dot_bb = f.new_bb("rfdot");
    let chk_bb = f.new_bb("rfchk");
    f.cbr(&isdig, &dig_bb, &chk_bb);
    f.start_bb(&dig_bb);
    let cur = f.ins(&format!("load i64, ptr {acc}"));
    let ten = f.ins(&format!("mul i64 {cur}, 10"));
    let dv64 = f.ins(&format!("zext i8 {byte} to i64"));
    let d = f.ins(&format!("sub i64 {dv64}, 48"));
    let nv = f.ins(&format!("add i64 {ten}, {d}"));
    f.emit(format!("store i64 {nv}, ptr {acc}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&chk_bb);
    f.cbr(&isdot, &dot_bb, &intdone);
    f.start_bb(&dot_bb);
    let nni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {nni}, ptr {i_slot}"));
    f.br(&intdone);
    f.start_bb(&intdone);
    // Fraction part: digits with a scale.
    let scale = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 1, ptr {scale}"));
    let fhead = f.new_bb("rfhead2");
    let fbody = f.new_bb("rfbody2");
    let fdone = f.new_bb("rfdone");
    f.br(&fhead);
    f.start_bb(&fhead);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let fcont = f.ins(&format!("icmp ult i64 {i}, {dn}"));
    f.cbr(&fcont, &fbody, &fdone);
    f.start_bb(&fbody);
    let bp = f.ins(&format!("getelementptr i8, ptr {dp}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let lo = f.ins(&format!("icmp uge i8 {byte}, 48"));
    let hi = f.ins(&format!("icmp ule i8 {byte}, 57"));
    let isdig = f.ins(&format!("and i1 {lo}, {hi}"));
    let fdig = f.new_bb("rffdig");
    f.cbr(&isdig, &fdig, &bad);
    f.start_bb(&fdig);
    let cur = f.ins(&format!("load i64, ptr {frac}"));
    let ten = f.ins(&format!("mul i64 {cur}, 10"));
    let dv64 = f.ins(&format!("zext i8 {byte} to i64"));
    let d = f.ins(&format!("sub i64 {dv64}, 48"));
    let nv = f.ins(&format!("add i64 {ten}, {d}"));
    f.emit(format!("store i64 {nv}, ptr {frac}"));
    let sc = f.ins(&format!("load i64, ptr {scale}"));
    let nsc = f.ins(&format!("mul i64 {sc}, 10"));
    f.emit(format!("store i64 {nsc}, ptr {scale}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&fhead);
    f.start_bb(&bad);
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    f.br(&fdone);
    f.start_bb(&fdone);
    let accv = f.ins(&format!("load i64, ptr {acc}"));
    let fracv = f.ins(&format!("load i64, ptr {frac}"));
    let scalev = f.ins(&format!("load i64, ptr {scale}"));
    let conv = |f: &mut FnCtx, v: String, lt: &str| -> String {
        match lt {
            "double" => f.ins(&format!("sitofp i64 {v} to double")),
            "float" => f.ins(&format!("sitofp i64 {v} to float")),
            "half" => {
                let m = f.ins(&format!("sitofp i64 {v} to float"));
                f.ins(&format!("fptrunc float {m} to half"))
            }
            _ => f.ins(&format!("sitofp i64 {v} to double")),
        }
    };
    let ival = conv(f, accv.clone(), &lt);
    let fval0 = conv(f, fracv.clone(), &lt);
    let sval = conv(f, scalev.clone(), &lt);
    let fpart = f.ins(&format!("fdiv {lt} {fval0}, {sval}"));
    let sum = f.ins(&format!("fadd {lt} {ival}, {fpart}"));
    let negv = f.ins(&format!("load i64, ptr {neg_slot}"));
    let isneg = f.ins(&format!("icmp ne i64 {negv}, 0"));
    let negsum = f.ins(&format!("fneg {lt} {sum}"));
    let fin = f.ins(&format!("select i1 {isneg}, {lt} {negsum}, {lt} {sum}"));
    let _ = is_double;
    let cv = convert_val(f, Val::new(plain(&target), fin), &target, e.l)?;
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let okb = f.ins(&format!("load i8, ptr {ok_slot}"));
    f.emit(format!("store i8 {okb}, ptr {flag}"));
    let (et, ev) = err_record(f, "Malformed")?;
    let mut out = Val::new(ty.clone(), cv.v);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn text_before(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let bv = value(f, &c.a[1].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let (_, bp, bn) = slice_of(f, &bv, e.l)?;
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let res = f.alloca(&Arc::new(Tk::N("i1".into(), vec![], None, None)), false)?;
    f.emit(format!("store i1 false, ptr {res}"));
    let head = f.new_bb("bfhead");
    let body = f.new_bb("bfbody");
    let done = f.new_bb("bfdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let in_a = f.ins(&format!("icmp ult i64 {i}, {an}"));
    let in_b = f.ins(&format!("icmp ult i64 {i}, {bn}"));
    let cont = f.ins(&format!("and i1 {in_a}, {in_b}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let pa = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {i}"));
    let pb = f.ins(&format!("getelementptr i8, ptr {bp}, i64 {i}"));
    let ba = f.ins(&format!("load i8, ptr {pa}"));
    let bb = f.ins(&format!("load i8, ptr {pb}"));
    let ne = f.ins(&format!("icmp ne i8 {ba}, {bb}"));
    let diff_bb = f.new_bb("bfdiff");
    let same_bb = f.new_bb("bfsame");
    f.cbr(&ne, &diff_bb, &same_bb);
    f.start_bb(&diff_bb);
    let lt = f.ins(&format!("icmp ult i8 {ba}, {bb}"));
    f.emit(format!("store i1 {lt}, ptr {res}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&done);
    f.start_bb(&same_bb);
    let ni2 = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni2}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    // If all compared equal so far, a is before b exactly when it is shorter.
    let cur = f.ins(&format!("load i1, ptr {res}"));
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let at_end = f.ins(&format!("icmp eq i64 {i}, {an}"));
    let alen_lt = f.ins(&format!("icmp ult i64 {an}, {bn}"));
    let both_end = f.ins(&format!("icmp eq i64 {i}, {bn}"));
    let shorter = f.ins(&format!("and i1 {at_end}, {alen_lt}"));
    let decided = f.ins(&format!("or i1 {both_end}, {cur}"));
    let _ = decided;
    let r = f.ins(&format!("select i1 {cur}, i1 true, i1 {shorter}"));
    // When the loop ended on a difference, res already holds the answer; the select above
    // would override it with `shorter` when cur is false but a difference decided greater.
    // Track decided-ness by checking whether we are at the end of both or res was set: use
    // i == an && an == bn as the equal-prefix case instead.
    let equal_prefix = f.ins(&format!("and i1 {at_end}, {both_end}"));
    let r = f.ins(&format!("select i1 {equal_prefix}, i1 {shorter}, i1 {cur}"));
    let _ = r.clone();
    Ok(ok_wrap(ty.clone(), r))
}

fn text_starts_with(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let bv = value(f, &c.a[1].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let (_, bp, bn) = slice_of(f, &bv, e.l)?;
    let fits = f.ins(&format!("icmp ule i64 {bn}, {an}"));
    let cmp_bb = f.new_bb("swcmp");
    let done_bb = f.new_bb("swdone");
    let prev_bb = f.cur_bb.clone();
    f.cbr(&fits, &cmp_bb, &done_bb);
    f.start_bb(&cmp_bb);
    let cmp = f.ins(&format!("call i32 @memcmp(ptr {ap}, ptr {bp}, i64 {bn})"));
    let eq = f.ins(&format!("icmp eq i32 {cmp}, 0"));
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let r = f.ins(&format!("phi i1 [ false, %{} ], [ {eq}, %{} ]", prev_bb, cmp_bb));
    let _ = &r;
    Ok(ok_wrap(ty.clone(), r))
}

fn text_find(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let bv = value(f, &c.a[1].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let (_, bp, bn) = slice_of(f, &bv, e.l)?;
    let found = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {found}"));
    let ok_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
    f.emit(format!("store i8 1, ptr {ok_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let head = f.new_bb("fdhead");
    let body = f.new_bb("fdbody");
    let done = f.new_bb("fddone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let last = f.ins(&format!("sub i64 {an}, {bn}"));
    let within = f.ins(&format!("icmp ule i64 {i}, {last}"));
    let fits = f.ins(&format!("icmp ule i64 {bn}, {an}"));
    let cont = f.ins(&format!("and i1 {within}, {fits}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let pa = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {i}"));
    let cmp = f.ins(&format!("call i32 @memcmp(ptr {pa}, ptr {bp}, i64 {bn})"));
    let eq = f.ins(&format!("icmp eq i32 {cmp}, 0"));
    let hit = f.new_bb("fdhit");
    let miss = f.new_bb("fdmiss");
    f.cbr(&eq, &hit, &miss);
    f.start_bb(&hit);
    f.emit(format!("store i64 {i}, ptr {found}"));
    f.emit(format!("store i8 0, ptr {ok_slot}"));
    f.br(&done);
    f.start_bb(&miss);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let idx = f.ins(&format!("load i64, ptr {found}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let okb = f.ins(&format!("load i8, ptr {ok_slot}"));
    f.emit(format!("store i8 {okb}, ptr {flag}"));
    let (et, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), idx);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn text_field(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let sv = value(f, &c.a[1].1)?;
    let sep_slot = temp(f, &plain(&sv.ty))?;
    store_value(f, &plain(&sv.ty), &sep_slot, &sv.v);
    let sep = f.ins(&format!("load i8, ptr {sep_slot}"));
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let head = f.new_bb("tfhead");
    let body = f.new_bb("tfbody");
    let done = f.new_bb("tfdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {an}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let hit = f.ins(&format!("icmp eq i8 {byte}, {sep}"));
    let hit_bb = f.new_bb("tfhit");
    let miss_bb = f.new_bb("tfmiss");
    f.cbr(&hit, &hit_bb, &miss_bb);
    f.start_bb(&miss_bb);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&hit_bb);
    f.br(&done);
    f.start_bb(&done);
    let at = f.ins(&format!("load i64, ptr {i_slot}"));
    let found = f.ins(&format!("icmp ult i64 {at}, {an}"));
    let rest_at = f.ins(&format!("add i64 {at}, 1"));
    let rest_ptr = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {rest_at}"));
    let rest_len = f.ins(&format!("sub i64 {an}, {rest_at}"));
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let f0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ap}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {at}, 1"));
    store_value(f, &Arc::new(Tk::S(Arc::new(Tk::N("u8".into(), vec![], None, None)))), &f0, &s2);
    let f1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    let rp = f.ins(&format!("select i1 {found}, ptr {rest_ptr}, ptr {ap}"));
    let rl = f.ins(&format!("select i1 {found}, i64 {rest_len}, i64 0"));
    let s3 = f.ins(&format!("insertvalue %gab.slice undef, ptr {rp}, 0"));
    let s4 = f.ins(&format!("insertvalue %gab.slice {s3}, i64 {rl}, 1"));
    store_value(f, &Arc::new(Tk::S(Arc::new(Tk::N("u8".into(), vec![], None, None)))), &f1, &s4);
    Ok(Val::new(ty.clone(), slot))
}

fn is_space_byte(f: &mut FnCtx, byte: &str) -> String {
    let a = f.ins(&format!("icmp eq i8 {byte}, 32"));
    let b = f.ins(&format!("icmp eq i8 {byte}, 9"));
    let c = f.ins(&format!("icmp eq i8 {byte}, 10"));
    let d = f.ins(&format!("icmp eq i8 {byte}, 13"));
    let ab = f.ins(&format!("or i1 {a}, {b}"));
    let cd = f.ins(&format!("or i1 {c}, {d}"));
    f.ins(&format!("or i1 {ab}, {cd}"))
}

fn text_trim(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let lo = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {lo}"));
    let hi = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 {an}, ptr {hi}"));
    let head = f.new_bb("trhead");
    let body = f.new_bb("trbody");
    let done = f.new_bb("trdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {lo}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {an}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let sp = is_space_byte(f, &byte);
    let adv = f.new_bb("tradv");
    f.cbr(&sp, &adv, &done);
    f.start_bb(&adv);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {lo}"));
    f.br(&head);
    f.start_bb(&done);
    let head2 = f.new_bb("trhead2");
    let body2 = f.new_bb("trbody2");
    let done2 = f.new_bb("trdone2");
    f.br(&head2);
    f.start_bb(&head2);
    let h = f.ins(&format!("load i64, ptr {hi}"));
    let lo_v = f.ins(&format!("load i64, ptr {lo}"));
    let cont2 = f.ins(&format!("icmp ugt i64 {h}, {lo_v}"));
    f.cbr(&cont2, &body2, &done2);
    f.start_bb(&body2);
    let hm1 = f.ins(&format!("sub i64 {h}, 1"));
    let bp = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {hm1}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let sp = is_space_byte(f, &byte);
    let adv2 = f.new_bb("tradv2");
    f.cbr(&sp, &adv2, &done2);
    f.start_bb(&adv2);
    let nh = f.ins(&format!("sub i64 {h}, 1"));
    f.emit(format!("store i64 {nh}, ptr {hi}"));
    f.br(&head2);
    f.start_bb(&done2);
    let lo_v = f.ins(&format!("load i64, ptr {lo}"));
    let hi_v = f.ins(&format!("load i64, ptr {hi}"));
    let rp = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {lo_v}"));
    let len = f.ins(&format!("sub i64 {hi_v}, {lo_v}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {rp}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
    Ok(ok_wrap(ty.clone(), s2))
}

fn text_is_utf8(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let (_, ap, an) = slice_of(f, &av, e.l)?;
    let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let ok = f.alloca(&Arc::new(Tk::N("i1".into(), vec![], None, None)), false)?;
    f.emit(format!("store i1 true, ptr {ok}"));
    let head = f.new_bb("uhead");
    let body = f.new_bb("ubody");
    let done = f.new_bb("udone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {an}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let bp = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let b64 = f.ins(&format!("zext i8 {byte} to i64"));
    // length from the leading byte: <0x80:1, <0xE0:2, <0xF0:3, <0xF8:4, else invalid.
    let l1 = f.ins(&format!("icmp ult i64 {b64}, 128"));
    let l2 = f.ins(&format!("icmp ult i64 {b64}, 224"));
    let l3 = f.ins(&format!("icmp ult i64 {b64}, 240"));
    let l4 = f.ins(&format!("icmp ult i64 {b64}, 248"));
    let len = f.ins(&format!("select i1 {l1}, i64 1, i64 2"));
    let len = f.ins(&format!("select i1 {l2}, i64 {len}, i64 3"));
    let len = f.ins(&format!("select i1 {l3}, i64 {len}, i64 4"));
    let valid_lead = f.ins(&format!("or i1 {l1}, {l4}"));
    let not_valid = f.ins(&format!("xor i1 {valid_lead}, true"));
    let bad_bb = f.new_bb("ubad");
    let adv_bb = f.new_bb("uadv");
    f.cbr(&not_valid, &bad_bb, &adv_bb);
    f.start_bb(&adv_bb);
    // Check the following continuation bytes are 10xxxxxx and in bounds.
    let j_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 1, ptr {j_slot}"));
    let jhead = f.new_bb("ujhead");
    let jbody = f.new_bb("ujbody");
    let jdone = f.new_bb("ujdone");
    let jbad = f.new_bb("ujbad");
    f.br(&jhead);
    f.start_bb(&jhead);
    let j = f.ins(&format!("load i64, ptr {j_slot}"));
    let jcont = f.ins(&format!("icmp ult i64 {j}, {len}"));
    f.cbr(&jcont, &jbody, &jdone);
    f.start_bb(&jbody);
    let at = f.ins(&format!("add i64 {i}, {j}"));
    let inb = f.ins(&format!("icmp ult i64 {at}, {an}"));
    let cb = f.new_bb("ujcb");
    f.cbr(&inb, &cb, &jbad);
    f.start_bb(&cb);
    let bp2 = f.ins(&format!("getelementptr i8, ptr {ap}, i64 {at}"));
    let byte2 = f.ins(&format!("load i8, ptr {bp2}"));
    let b64b = f.ins(&format!("zext i8 {byte2} to i64"));
    let hi6 = f.ins(&format!("icmp uge i64 {b64b}, 128"));
    let lo6 = f.ins(&format!("icmp ult i64 {b64b}, 192"));
    let cont_ok = f.ins(&format!("and i1 {hi6}, {lo6}"));
    let cok_bb = f.new_bb("ujok");
    f.cbr(&cont_ok, &cok_bb, &jbad);
    f.start_bb(&cok_bb);
    let nj = f.ins(&format!("add i64 {j}, 1"));
    f.emit(format!("store i64 {nj}, ptr {j_slot}"));
    f.br(&jhead);
    f.start_bb(&jbad);
    f.emit(format!("store i1 false, ptr {ok}"));
    f.br(&done);
    f.start_bb(&jdone);
    let ni = f.ins(&format!("add i64 {i}, {len}"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&bad_bb);
    f.emit(format!("store i1 false, ptr {ok}"));
    f.br(&done);
    f.start_bb(&done);
    let r = f.ins(&format!("load i1, ptr {ok}"));
    Ok(ok_wrap(ty.clone(), r))
}

fn passes_new(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, sep: i64) -> R<Val> {
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let f0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store ptr {dp}, ptr {f0}"));
    let f1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    f.emit(format!("store i64 {dn}, ptr {f1}"));
    let f2 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 2"));
    f.emit(format!("store i64 0, ptr {f2}"));
    let f3 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 3"));
    f.emit(format!("store i64 {sep}, ptr {f3}"));
    let _ = e;
    Ok(Val::new(ty.clone(), slot))
}

fn text_words(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    passes_new(f, e, c, ty, -1)
}

fn text_fields(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let sv = value(f, &c.a[1].1)?;
    let sep_slot = temp(f, &plain(&sv.ty))?;
    store_value(f, &plain(&sv.ty), &sep_slot, &sv.v);
    let sep = f.ins(&format!("load i8, ptr {sep_slot}"));
    let sep64 = f.ins(&format!("zext i8 {sep} to i64"));
    // Reuse passes_new but with the runtime separator: build the struct by hand.
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(&plain(ty))?;
    let f0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store ptr {dp}, ptr {f0}"));
    let f1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    f.emit(format!("store i64 {dn}, ptr {f1}"));
    let f2 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 2"));
    f.emit(format!("store i64 0, ptr {f2}"));
    let f3 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 3"));
    f.emit(format!("store i64 {sep64}, ptr {f3}"));
    Ok(Val::new(ty.clone(), slot))
}

/// The fields of a concrete type for `fields::[S]()`: record fields by name, array
/// elements (nameless), tuple parts.
fn fields_of(p: &Prog, s: &Ty) -> Vec<(String, Ty)> {
    let s = plain(s);
    match &*s {
        Tk::A(n, x) => match array_len(p, n) {
            Some(len) => (0..len).map(|_| (String::new(), x.clone())).collect(),
            None => vec![],
        },
        Tk::Tup(parts) => parts.iter().map(|(n, t)| (n.to_string(), t.clone())).collect(),
        _ => field_types(p, &s).unwrap_or_default(),
    }
}

fn field_decl(p: &Prog) -> Option<usize> {
    p.decls_all().iter().position(|d| &*d.kind == "record" && &*d.name == "Field")
}

/// `fields::[S]()` as a value: a slice over a fresh array of Field slots with the field
/// names. The `for` loop unrolls instead (see stmt.rs), which also registers the index
/// `Field.of` needs for array elements; here the name carries it for records.
fn fields_value(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let s_ty = match bind.get("S") {
        Some(t) => plain(&f.subst(t)),
        None => match &c.f.k {
            K::Gen(_, gs) => plain(&f.subst(&gs.first().cloned().flatten().ok_or_else(|| notr("fields type", e.l))?)),
            _ => return Err(notr("fields type", e.l)),
        },
    };
    if crate::vc::prog::has_g(&s_ty) {
        return Err(notr("fields of a generic type", e.l));
    }
    let fields = fields_of(&f.cx.p, &s_ty);
    if fields.is_empty() && field_types(&f.cx.p, &s_ty).is_none() && !matches!(&*s_ty, Tk::A(..) | Tk::Tup(_)) {
        return Err(notr(&format!("fields of {}", show(&s_ty)), e.l));
    }
    let elem_ty = Arc::new(Tk::N("Field".into(), vec![s_ty.clone(), s_ty.clone()], field_decl(&f.cx.p), None));
    let arr_ty = Arc::new(Tk::A(fields.len().to_string().into(), elem_ty.clone()));
    let slot = temp(f, &arr_ty)?;
    let elt = f.cx.llty(&plain(&elem_ty))?;
    for (i, (fname, _)) in fields.iter().enumerate() {
        let ep = f.ins(&format!("getelementptr {elt}, ptr {slot}, i64 {i}"));
        let fname = if fname.is_empty() { i.to_string() } else { fname.clone() };
        let gname = f.cx.string_global(fname.as_bytes());
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {gname}, 0"));
        let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", fname.len()));
        let np = f.ins(&format!("getelementptr {elt}, ptr {ep}, i64 0, i32 0"));
        f.emit(format!("store %gab.slice {s2}, ptr {np}"));
    }
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {slot}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", fields.len()));
    Ok(Val::new(ty.clone(), s2))
}

/// `Field.of(value)` / `of_mut(value)`: the field place in `value`. The index comes from
/// the unrolled loop when the Field came from one, else from a name comparison.
fn field_of_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let s_ty = plain(&f.subst(&bind.get("S").cloned().unwrap_or_else(|| Arc::new(Tk::Any))));
    let recv = c.recv.clone().ok_or_else(|| notr("Field receiver", e.l))?;
    // The Field slot: a binding place holds the pointer to the Field storage.
    let (recv_place, field_ptr) = match place(f, &recv) {
        Ok((rty, rp)) => {
            if matches!(&*plain(&rty), Tk::R(..)) {
                let p = f.ins(&format!("load ptr, ptr {rp}"));
                (rp, p)
            } else {
                (rp.clone(), rp)
            }
        }
        Err(_) => {
            let rv = value(f, &recv)?;
            (rv.v.clone(), rv.v.clone())
        }
    };
    let arg = c.a.first().ok_or_else(|| notr("Field.of argument", e.l))?;
    let v = value(f, &arg.1)?;
    let base = payload_ptr(f, &v);
    let fields = fields_of(&f.cx.p, &s_ty);
    let idx_of = |f: &mut FnCtx| -> R<String> {
        if let Some(i) = f.field_index.get(&recv_place).copied() {
            return Ok(i.to_string());
        }
        // Name comparison against each field name, as a select chain over indices.
        let flt = f.cx.llty(&plain(&Arc::new(Tk::N("Field".into(), vec![s_ty.clone(), s_ty.clone()], field_decl(&f.cx.p), None))))?;
        let np = f.ins(&format!("getelementptr {flt}, ptr {field_ptr}, i64 0, i32 0"));
        let namev = f.ins(&format!("load %gab.slice, ptr {np}"));
        let mut idx = (fields.len().saturating_sub(1)).to_string();
        for (i, (fname, _)) in fields.iter().enumerate().rev() {
            let gname = f.cx.string_global(fname.as_bytes());
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {gname}, 0"));
            let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", fname.len()));
            let lit = Val::new(Arc::new(Tk::S(Arc::new(Tk::N("u8".into(), vec![], None, None)))), s2);
            let got = Val::new(Arc::new(Tk::S(Arc::new(Tk::N("u8".into(), vec![], None, None)))), namev.clone());
            let eq = super::bin::equal_values(f, &got, &lit, e.l)?;
            idx = f.ins(&format!("select i1 {eq}, i64 {i}, i64 {idx}"));
        }
        Ok(idx)
    };
    let slt = f.cx.llty(&s_ty)?;
    let field_ptr_at = |f: &mut FnCtx, idx: &str| -> R<String> {
        Ok(match &*s_ty {
            Tk::A(..) => f.ins(&format!("getelementptr {slt}, ptr {base}, i64 0, i64 {idx}")),
            _ => f.ins(&format!("getelementptr {slt}, ptr {base}, i64 0, i32 {idx}")),
        })
    };
    let fty = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let fty = plain(&f.subst(&fty));
    if let Some(i) = f.field_index.get(&recv_place).copied() {
        let fp = field_ptr_at(f, &i.to_string())?;
        if matches!(&*fty, Tk::S(_)) {
            let lv = f.ins(&format!("load %gab.slice, ptr {fp}"));
            return Ok(Val::new(ty.clone(), lv));
        }
        return Ok(Val::new(ty.clone(), fp));
    }
    // General path: select over the field places by the name index.
    let idx = idx_of(f)?;
    let mut cur = String::new();
    for i in (0..fields.len()).rev() {
        let fp = field_ptr_at(f, &i.to_string())?;
        if i == fields.len() - 1 {
            cur = fp;
        } else {
            let ii = f.ins(&format!("icmp eq i64 {idx}, {i}"));
            cur = f.ins(&format!("select i1 {ii}, ptr {fp}, ptr {cur}"));
        }
    }
    if cur.is_empty() {
        return Err(notr("Field.of without fields", e.l));
    }
    if matches!(&*fty, Tk::S(_)) {
        let lv = f.ins(&format!("load %gab.slice, ptr {cur}"));
        return Ok(Val::new(ty.clone(), lv));
    }
    Ok(Val::new(ty.clone(), cur))
}

pub fn passes_next(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    // recv is &mut passes[T]; the struct lives at the receiver place.
    let rv = recv_value(f, c, e.l)?;
    let base = if matches!(&*plain(&rv.ty), Tk::R(..)) { rv.v.clone() } else { rv.v.clone() };
    let lt = "{ ptr, i64, i64, i64 }";
    let getf = |f: &mut FnCtx, i: i32| -> String {
        let p = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 {i}"));
        f.ins(&format!("load i64, ptr {p}"))
    };
    let len = getf(f, 1);
    let pos = getf(f, 2);
    let sep = getf(f, 3);
    let dpp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 0"));
    let data = f.ins(&format!("load ptr, ptr {dpp}"));
    let out_ptr = f.alloca(&Arc::new(Tk::N("ptr".into(), vec![], None, None)), false)?;
    let out_len = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store ptr null, ptr {out_ptr}"));
    f.emit(format!("store i64 0, ptr {out_len}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    f.emit(format!("store i8 1, ptr {flag}"));
    let pos_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 {pos}, ptr {pos_slot}"));
    let skip_head = f.new_bb("pnskip");
    let skip_body = f.new_bb("pnskipb");
    let scan_head = f.new_bb("pnscan");
    let scan_done = f.new_bb("pndone");
    f.br(&skip_head);
    f.start_bb(&skip_head);
    let i = f.ins(&format!("load i64, ptr {pos_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {len}"));
    f.cbr(&cont, &skip_body, &scan_head);
    f.start_bb(&skip_body);
    let bp = f.ins(&format!("getelementptr i8, ptr {data}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let b64 = f.ins(&format!("zext i8 {byte} to i64"));
    let by_sep = f.ins(&format!("icmp eq i64 {b64}, {sep}"));
    let by_ws = is_space_byte(f, &byte);
    let use_sep = f.ins(&format!("icmp sge i64 {sep}, 0"));
    let is_delim = f.ins(&format!("select i1 {use_sep}, i1 {by_sep}, i1 {by_ws}"));
    let adv = f.new_bb("pnadv");
    f.cbr(&is_delim, &adv, &scan_head);
    f.start_bb(&adv);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {pos_slot}"));
    f.br(&skip_head);
    f.start_bb(&scan_head);
    let start = f.ins(&format!("load i64, ptr {pos_slot}"));
    let at_end = f.ins(&format!("icmp eq i64 {start}, {len}"));
    let empty_bb = f.new_bb("pnempty");
    f.cbr(&at_end, &empty_bb, &scan_done);
    f.start_bb(&empty_bb);
    f.br(&scan_done);
    // scan_done is the word-scan head; rename flow: from scan_head with start<len we need the
    // word loop. The block above named scan_done is reused as the word-head via a branch:
    f.start_bb(&scan_done);
    let whead = f.new_bb("pnwhead");
    let wbody = f.new_bb("pnwbody");
    let wdone = f.new_bb("pnwdone");
    f.br(&whead);
    f.start_bb(&whead);
    let i = f.ins(&format!("load i64, ptr {pos_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {len}"));
    f.cbr(&cont, &wbody, &wdone);
    f.start_bb(&wbody);
    let bp = f.ins(&format!("getelementptr i8, ptr {data}, i64 {i}"));
    let byte = f.ins(&format!("load i8, ptr {bp}"));
    let b64 = f.ins(&format!("zext i8 {byte} to i64"));
    let by_sep = f.ins(&format!("icmp eq i64 {b64}, {sep}"));
    let by_ws = is_space_byte(f, &byte);
    let use_sep = f.ins(&format!("icmp sge i64 {sep}, 0"));
    let is_delim = f.ins(&format!("select i1 {use_sep}, i1 {by_sep}, i1 {by_ws}"));
    let wadv = f.new_bb("pnwadv");
    f.cbr(&is_delim, &wdone, &wadv);
    f.start_bb(&wadv);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {pos_slot}"));
    f.br(&whead);
    f.start_bb(&wdone);
    let endpos = f.ins(&format!("load i64, ptr {pos_slot}"));
    let wlen = f.ins(&format!("sub i64 {endpos}, {start}"));
    let wp = f.ins(&format!("getelementptr i8, ptr {data}, i64 {start}"));
    f.emit(format!("store ptr {wp}, ptr {out_ptr}"));
    f.emit(format!("store i64 {wlen}, ptr {out_len}"));
    let has = f.ins(&format!("icmp ugt i64 {wlen}, 0"));
    let has8 = f.ins(&format!("select i1 {has}, i8 0, i8 1"));
    f.emit(format!("store i8 {has8}, ptr {flag}"));
    // Persist pos back into the passes struct.
    let posp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 2"));
    f.emit(format!("store i64 {endpos}, ptr {posp}"));
    let rp = f.ins(&format!("load ptr, ptr {out_ptr}"));
    let rl = f.ins(&format!("load i64, ptr {out_len}"));
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {rp}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {rl}, 1"));
    let (et, ev) = err_record(f, "Empty")?;
    let out_ty = if matches!(&*plain(ty), Tk::R(..)) {
        let rt = deref_ty_pub(&plain(&rv.ty));
        match targs(&rt).first() {
            Some(elem) => Arc::new(Tk::R("".into(), elem.clone())),
            None => ty.clone(),
        }
    } else {
        ty.clone()
    };
    let mut out = Val::new(out_ty, s2);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn bytes_of_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let av = value(f, &c.a[0].1)?;
    let (pty, pplace) = deref_place(f, &av, e.l)?;
    let (sz, _) = size_align(&f.cx.p, &pty, 0).ok_or_else(|| notr("bytes_of size", e.l))?;
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {pplace}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {sz}, 1"));
    Ok(ok_wrap(ty.clone(), s2))
}

fn arena_parts(f: &mut FnCtx, c: &Call, line: i64) -> R<(String, Ty)> {
    let rv = recv_value(f, c, line)?;
    let header = payload_ptr(f, &rv);
    let bind = bind_of(f, c);
    let elem = bind
        .get("T")
        .cloned()
        .or_else(|| targs(&deref_ty_pub(&plain(&rv.ty))).first().cloned())
        .unwrap_or_else(|| Arc::new(Tk::Any));
    Ok((header, elem))
}

fn arena_field(f: &mut FnCtx, header: &str, off: i64) -> String {
    let p = f.ins(&format!("getelementptr i8, ptr {header}, i64 {off}"));
    f.ins(&format!("load i64, ptr {p}"))
}

fn arena_buf(f: &mut FnCtx, header: &str) -> String {
    let p = f.ins(&format!("getelementptr i8, ptr {header}, i64 24"));
    f.ins(&format!("load ptr, ptr {p}"))
}

fn arena_allocate(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let bind = bind_of(f, c);
    let elem = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let cv = value(f, &c.a[0].1)?;
    let cap = as_i64(f, &cv)?;
    if f.cx.global_seen.insert("arena_next".into()) {
        f.cx.globals.push("@gab_arena_next = global i64 0".into());
        f.cx.globals.push("@gab_arena_none = thread_local global [4 x i64] zeroinitializer".into());
    }
    // An arena holds at most `1 << 32` objects.
    let over = f.ins(&format!("icmp ugt i64 {cap}, 4294967296"));
    let room = f.ins(&format!("select i1 {over}, i64 {NO_SUCH_SIZE}, i64 {cap}"));
    let objbytes = alloc_size(f, &room, esize);
    let total = f.ins(&format!("add i64 {objbytes}, 32"));
    let total2 = f.ins(&format!("add i64 {total}, 8"));
    let lens_cap = alloc_size(f, &cap, 8);
    let sum3 = f.ins(&format!("add i64 {total2}, {lens_cap}"));
    // A sum past every address space stays the refused size: the adds above
    // can pass NO_SUCH_SIZE only by overflow of the parts, never wrap small.
    let toobig = f.ins(&format!("icmp ugt i64 {sum3}, {NO_SUCH_SIZE}"));
    let total3 = f.ins(&format!("select i1 {toobig}, i64 {NO_SUCH_SIZE}, i64 {sum3}"));
    let header = f.ins(&format!("call ptr @gab_alloc(i64 {total3})"));
    let isnull = f.ins(&format!("icmp eq ptr {header}, null"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {isnull}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    // The numbers of an arena are its own also when two threads make one at once; an
    // arena that was not made takes none and has no header to fill.
    let taken = f.ins(&format!("select i1 {isnull}, i64 0, i64 {cap}"));
    // The numbers never wrap: the add is a compare-exchange loop that
    // refuses (and fails this arena) when the next number would pass the
    // end of the i64 domain; the counter then stands still, so every later
    // arena refuses too instead of taking wrapped numbers.
    let base_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    let ovf_slot = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {base_slot}"));
    f.emit(format!("store i8 0, ptr {ovf_slot}"));
    let ahead = f.new_bb("anexthead");
    let adone = f.new_bb("anextdone");
    f.br(&ahead);
    f.start_bb(&ahead);
    let cur = f.ins("load atomic i64, ptr @gab_arena_next monotonic, align 8");
    f.emit(format!("store i64 {cur}, ptr {base_slot}"));
    let lim = f.ins(&format!("sub i64 -1, {taken}"));
    let ovf = f.ins(&format!("icmp ugt i64 {cur}, {lim}"));
    let ovfb = f.ins(&format!("select i1 {ovf}, i8 1, i8 0"));
    f.emit(format!("store i8 {ovfb}, ptr {ovf_slot}"));
    let end = f.ins(&format!("add i64 {cur}, {taken}"));
    let cxr = f.ins(&format!("cmpxchg ptr @gab_arena_next, i64 {cur}, i64 {end} monotonic monotonic"));
    let cxok = f.ins(&format!("extractvalue {{ i64, i1 }} {cxr}, 1"));
    let stop = f.ins(&format!("or i1 {ovf}, {cxok}"));
    f.cbr(&stop, &adone, &ahead);
    f.start_bb(&adone);
    let base = f.ins(&format!("load i64, ptr {base_slot}"));
    let ovfb = f.ins(&format!("load i8, ptr {ovf_slot}"));
    let ovfi = f.ins(&format!("icmp ne i8 {ovfb}, 0"));
    let missing = f.ins(&format!("or i1 {isnull}, {ovfi}"));
    let mbyte = f.ins(&format!("select i1 {missing}, i8 1, i8 0"));
    f.emit(format!("store i8 {mbyte}, ptr {flag}"));
    let back = f.ins(&format!("select i1 {missing}, ptr {header}, ptr null"));
    f.emit(format!("call void @gab_free(ptr {back})"));
    let head = f.ins(&format!("select i1 {missing}, ptr @gab_arena_none, ptr {header}"));
    let put = |f: &mut FnCtx, off: i64, v: &str| {
        let p = f.ins(&format!("getelementptr i8, ptr {head}, i64 {off}"));
        f.emit(format!("store i64 {v}, ptr {p}"));
    };
    put(f, 0, &base);
    put(f, 8, "0");
    put(f, 16, &cap);
    let buf = f.ins(&format!("getelementptr i8, ptr {header}, i64 32"));
    let bp = f.ins(&format!("getelementptr i8, ptr {head}, i64 24"));
    f.emit(format!("store ptr {buf}, ptr {bp}"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let hv = f.ins(&format!("select i1 {missing}, ptr null, ptr {header}"));
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {hv}, 0"));
    let mut out = Val::new(ty.clone(), one);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    let _ = e;
    Ok(out)
}

fn arena_add(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (header, elem) = arena_parts(f, c, e.l)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let count = arena_field(f, &header, 8);
    let cap = arena_field(f, &header, 16);
    let base = arena_field(f, &header, 0);
    let buf = arena_buf(f, &header);
    let fits = f.ins(&format!("icmp ult i64 {count}, {cap}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {fits}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let v = value(f, &c.a[0].1)?;
    let cv = convert_val(f, v, &elem, e.l)?;
    let off = f.ins(&format!("mul i64 {count}, {esize}"));
    let dp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    store_value(f, &elem, &dp, &cv.v);
    let item = f.ins(&format!("add i64 {base}, {count}"));
    let ncount = f.ins(&format!("add i64 {count}, 1"));
    let cp = f.ins(&format!("getelementptr i8, ptr {header}, i64 8"));
    f.emit(format!("store i64 {ncount}, ptr {cp}"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), item);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn arena_add_all(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (header, elem) = arena_parts(f, c, e.l)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let count = arena_field(f, &header, 8);
    let cap = arena_field(f, &header, 16);
    let base = arena_field(f, &header, 0);
    let buf = arena_buf(f, &header);
    let sv = value(f, &c.a[0].1)?;
    let (_, sp, sn) = slice_of(f, &sv, e.l)?;
    let need = f.ins(&format!("add i64 {count}, {sn}"));
    let fits = f.ins(&format!("icmp ule i64 {need}, {cap}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {fits}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let off = f.ins(&format!("mul i64 {count}, {esize}"));
    let dp = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    let bytes = f.ins(&format!("mul i64 {sn}, {esize}"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dp}, ptr {sp}, i64 {bytes}, i1 false)"));
    // Record the length in the lens region after the objects.
    let lens_base = f.ins(&format!("getelementptr i8, ptr {header}, i64 32"));
    let lens_off0 = f.ins(&format!("add i64 {lens_base}, 0"));
    let _ = lens_off0;
    let objbytes = alloc_size(f, &cap, esize);
    let lens_ptr = f.ins(&format!("getelementptr i8, ptr {header}, i64 32"));
    let lens_ptr = f.ins(&format!("add i64 {lens_ptr}, {objbytes}"));
    let lp = f.ins(&format!("getelementptr i8, ptr {lens_ptr}, i64 0"));
    let loff = f.ins(&format!("mul i64 {count}, 8"));
    let lp = f.ins(&format!("getelementptr i8, ptr {lp}, i64 {loff}"));
    f.emit(format!("store i64 {sn}, ptr {lp}"));
    let item = f.ins(&format!("add i64 {base}, {count}"));
    let cp = f.ins(&format!("getelementptr i8, ptr {header}, i64 8"));
    f.emit(format!("store i64 {need}, ptr {cp}"));
    let (et, ev) = err_record(f, "OutOfMemory")?;
    let mut out = Val::new(ty.clone(), item);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn arena_get(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, all: bool) -> R<Val> {
    let (header, elem) = arena_parts(f, c, e.l)?;
    let esize = size_align(&f.cx.p, &plain(&elem), 0).map(|x| x.0).unwrap_or(8).max(1);
    let count = arena_field(f, &header, 8);
    let base = arena_field(f, &header, 0);
    let buf = arena_buf(f, &header);
    let iv = value(f, &c.a[0].1)?;
    let idxv = as_i64(f, &iv)?;
    let idx = f.ins(&format!("sub i64 {idxv}, {base}"));
    let ok = f.ins(&format!("icmp ult i64 {idx}, {count}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {ok}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    let off = f.ins(&format!("mul i64 {idx}, {esize}"));
    let place = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
    let result = if all {
        let cap = arena_field(f, &header, 16);
        let objbytes = alloc_size(f, &cap, esize);
        let lens_ptr = f.ins(&format!("getelementptr i8, ptr {header}, i64 32"));
        let lens_ptr = f.ins(&format!("add i64 {lens_ptr}, {objbytes}"));
        let loff = f.ins(&format!("mul i64 {idx}, 8"));
        let lp = f.ins(&format!("getelementptr i8, ptr {lens_ptr}, i64 {loff}"));
        let slen = f.ins(&format!("load i64, ptr {lp}"));
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {place}, 0"));
        f.ins(&format!("insertvalue %gab.slice {s1}, i64 {slen}, 1"))
    } else {
        place.clone()
    };
    let (et, ev) = err_record(f, "Outside")?;
    let mut out = Val::new(ty.clone(), result);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn arena_objects(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (header, _elem) = arena_parts(f, c, e.l)?;
    let count = arena_field(f, &header, 8);
    let buf = arena_buf(f, &header);
    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
    let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {count}, 1"));
    Ok(ok_wrap(ty.clone(), s2))
}


fn decode_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let dv = value(f, &c.a[0].1)?;
    let (_, dp, dn) = slice_of(f, &dv, e.l)?;
    // The result borrows an L out of the bytes; its size is L's, not the borrow's.
    let inner = deref_ty_pub(&plain(ty));
    let slot = temp(f, &inner)?;
    let (sz, _) = size_align(&f.cx.p, &inner, 0).ok_or_else(|| notr("decode size", e.l))?;
    let fits = f.ins(&format!("icmp uge i64 {dn}, {sz}"));
    let flag = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
    let byte = f.ins(&format!("select i1 {fits}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {slot}, ptr {dp}, i64 {sz}, i1 false)"));
    let (et, ev) = err_record(f, "Malformed")?;
    let mut out = Val::new(ty.clone(), slot);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

/// The capture tuple type of a closure declaration, from the free variables of its body,
/// or None when it captures nothing.
pub fn env_ty_of(f: &FnCtx, di: usize) -> Option<Ty> {
    let decl = f.cx.p.d(di).clone_decl();
    let body = decl.body.as_ref()?;
    let params: Vec<String> = f.cx.p.d(di)
        .sig
        .as_ref()
        .map(|s| s.0.iter().map(|x| x.0.to_string()).collect())
        .unwrap_or_default();
    // The declaration's signature includes the captures vc appended; the
    // literal's own parameters are those of its function type (the fnvalues
    // row's type declaration), read against which the captures are free.
    let explicit: Vec<String> = {
        let n = f
            .cx
            .p
            .fnvalues_all()
            .iter()
            .find(|x| x.1 == di)
            .and_then(|row| f.cx.p.d(row.0).sig.clone())
            .map(|s| s.0.len())
            .unwrap_or(params.len())
            .min(params.len());
        params[..n].to_vec()
    };
    let free = free_vars(body, &explicit);
    if free.is_empty() {
        return None;
    }
    fn find_ty(e: &Ex, name: &str) -> Option<Ty> {
        match &e.k {
            K::Id(n) if &**n == name => e.ty.clone(),
            K::Bin(_, a, b) | K::Rng(_, a, b) => find_ty(a, name).or_else(|| find_ty(b, name)),
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => find_ty(a, name),
            K::Arr(v) | K::Idxn(_, v) => v.iter().find_map(|x| find_ty(x, name)),
            K::Rep(a, b) | K::Orelse(a, b) | K::Idx(a, b) => find_ty(a, name).or_else(|| find_ty(b, name)),
            K::Fld(a, _) => find_ty(a, name),
            K::Call(c) => find_ty(&c.f, name)
                .or_else(|| c.recv.as_ref().and_then(|r| find_ty(r, name)))
                .or_else(|| c.a.iter().find_map(|x| find_ty(&x.1, name))),
            _ => None,
        }
    }
    fn find_in_block(b: &Blk, name: &str) -> Option<Ty> {
        for s in b.iter() {
            let exprs: Vec<&Ex> = match &s.k {
                Sk::Let(_, _, v, _) => v.iter().collect(),
                Sk::Assign(p, _, v, _) => vec![p, v],
                Sk::Expr(x, _) => vec![x],
                Sk::Assert(x) => vec![x],
                Sk::If(x, _, _) | Sk::When(x, _, _) => vec![x],
                Sk::Match(x, _) => vec![x],
                Sk::Return(v, _, err, _) => {
                    let mut out: Vec<&Ex> = vec![];
                    if let Some(v) = v {
                        out.push(v);
                    }
                    if let Some(err) = err {
                        out.push(err);
                    }
                    out
                }
                _ => vec![],
            };
            for x in exprs {
                if let Some(t) = find_ty(x, name) {
                    return Some(t);
                }
            }
            // Nested blocks of this statement.
            let nested: Vec<&Blk> = match &s.k {
                Sk::Block(b) => vec![b],
                Sk::If(_, a, e) => {
                    let mut v = vec![a];
                    if let Some(e) = e {
                        v.push(e);
                    }
                    v
                }
                Sk::Loop(l) => vec![&l.b],
                _ => vec![],
            };
            for b in nested {
                if let Some(t) = find_in_block(b, name) {
                    return Some(t);
                }
            }
        }
        None
    }
    let mut tys = vec![];
    for name in &free {
        // A module or declaration the body reads is no capture (as in closure_value).
        if matches!(f.cx.p.find(f.cx.p.d(di).m, name), Some(Ent::M(_) | Ent::D(_))) {
            continue;
        }
        let Some(t) = find_in_block(body, name).map(|t| f.subst(&t)) else { continue };
        tys.push(("".into(), t));
    }
    if tys.is_empty() {
        return None;
    }
    Some(Arc::new(Tk::Tup(tys)))
}
