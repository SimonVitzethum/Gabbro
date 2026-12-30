//! Expression values: literals, conversions, operators, equality, clause checks.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::bin::{bin_value, convert, equal_values, int_wide_name, wide};
use super::expr::*;
use super::types::*;
use crate::vc::prog::*;

pub fn unquote(t: &str) -> Vec<u8> {
    let inner = if t.len() >= 2 && t.starts_with('"') { &t[1..t.len() - 1] } else { t };
    let mut out: Vec<u8> = vec![];
    let mut it = inner.chars();
    while let Some(c) = it.next() {
        match c {
            '\\' => match it.next() {
                Some('n') => out.push(b'\n'),
                Some('t') => out.push(b'\t'),
                Some('r') => out.push(b'\r'),
                Some('0') => out.push(0),
                Some('x') => {
                    let digits: String = it.by_ref().take(2).collect();
                    out.push(u8::from_str_radix(&digits, 16).unwrap_or(0));
                }
                Some(c) => {
                    let mut b = [0u8; 4];
                    out.extend_from_slice(c.encode_utf8(&mut b).as_bytes());
                }
                None => {}
            },
            c => {
                let mut b = [0u8; 4];
                out.extend_from_slice(c.encode_utf8(&mut b).as_bytes());
            }
        }
    }
    out
}

pub fn int_bits(s: &str, width: u64) -> String {
    let v: u128 = s.replace('_', "").parse::<u128>().unwrap_or(0);
    let mask: u128 = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
    (v & mask).to_string()
}

fn float_const(f: &mut FnCtx, text: &str, ty: &Ty) -> R<String> {
    let t = plain(ty);
    let n0 = ntype(&t);
    let n = if n0.is_empty() { "f64" } else { n0 };
    let v: f64 = text.replace('_', "").parse().unwrap_or(0.0);
    Ok(match n {
        "f64" => format!("bitcast (i64 {} to double)", v.to_bits()),
        "f32" => format!("bitcast (i32 {} to float)", (v as f32).to_bits()),
        "f16" => {
            // f16 bits through f32 narrowing in the compiler host.
            let bits = half_bits(v as f32);
            format!("bitcast (i16 {bits} to half)")
        }
        "bf16" => format!("bitcast (i16 {} to bfloat)", ((v as f32).to_bits() >> 16) as u16),
        _ => {
            if std::env::var("GAB_DEBUG").is_ok() {
                panic!("float type {n} ty={}", show(&t));
            }
            return Err(notr(&format!("float type {n}"), 0));
        }
    })
}

fn half_bits(v: f32) -> u16 {
    let bits = v.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp = ((bits >> 23) & 0xff) as i32 - 112;
    let frac = bits & 0x7fffff;
    if exp >= 31 {
        sign | 0x7c00 | if frac != 0 { 0x200 } else { 0 }
    } else if exp <= 0 {
        if exp < -10 {
            sign
        } else {
            let m = frac | 0x800000;
            let shift = 14 - exp;
            let out = (m >> shift) as u16;
            let tail = m & ((1u32 << shift) - 1);
            let half = 1u32 << (shift - 1);
            sign | out | if tail > half { 1 } else { 0 }
        }
    } else {
        sign | ((exp as u16) << 10) | (frac >> 13) as u16
    }
}

pub fn value(f: &mut FnCtx, e: &Ex) -> R<Val> {
    let ty = f.subst(&ty_of(&e.ty));
    Ok(match &e.k {
        K::Lit(kind, s, n) => lit(f, e, kind, s, *n, &ty)?,
        K::Id(name) => id_value(f, e, name, &ty)?,
        K::Dot(name) => dot_value(f, e, name, &ty)?,
        K::Uninit => {
            if tdecl(&plain(&ty)).is_some() {
                match super::ops::closure_value(f, e, &ty) {
                    Ok(v) => v,
                    Err(err) => {
                        if std::env::var("GAB_DEBUG").is_ok() {
                            eprintln!("closure_value failed at {}: {err}", e.l);
                        }
                        let slot = temp(f, &ty)?;
                        load_value(f, &ty, &slot).map(|v| Val::new(ty.clone(), v))?
                    }
                }
            } else {
                let slot = temp(f, &ty)?;
                load_value(f, &ty, &slot).map(|v| Val::new(ty.clone(), v))?
            }
        }
        K::Un(op, a) => un_value(f, e, op, a, &ty)?,
        K::As(a, _) => convert(f, e, a, &ty)?,
        K::Bin(op, a, b) => bin_value(f, e, op, a, b, &ty)?,
        K::Arr(elems) => arr_value(f, e, elems, &ty, None)?,
        K::Rep(a, cnt) => rep_value(f, e, a, cnt, &ty, None)?,
        K::Gen(a, _) => value(f, a)?,
        K::Fld(a, name) => fld_value(f, e, a, name, &ty)?,
        K::Idx(a, x) => idx_value(f, e, a, x, &ty)?,
        K::Idxn(a, idxs) => {
            let base = value(f, a)?;
            if super::expr::view_parts(f, &base, e.l).is_ok() {
                let (et, data, _exts, base_strides, _rank) = super::expr::view_parts(f, &base, e.l)?;
                let all_ranges = idxs.iter().all(|x| matches!(&x.k, K::Rng(..)));
                if all_ranges {
                    // A part of the view: a new view over the ranged extents.
                    let slot = temp(f, &ty)?;
                    let tyt = plain(&ty);
                    let lt = f.cx.llty(&tyt)?;
                    let mut los: Vec<String> = vec![];
                    let mut news: Vec<String> = vec![];
                    for ix in idxs {
                        if let K::Rng(op, lo, hi) = &ix.k {
                            let lov = value(f, lo)?;
                            let hiv = value(f, hi)?;
                            let (loi, hii) = (as_i64(f, &lov)?, as_i64(f, &hiv)?);
                            let end = if &**op == "..<" { hii.clone() } else { f.ins(&format!("add i64 {hii}, 1")) };
                            los.push(loi.clone());
                            news.push(f.ins(&format!("sub i64 {end}, {loi}")));
                            let _ = &loi;
                        }
                    }
                    let flat = super::expr::view_flat(f, &base_strides, &los);
                    let elt = f.cx.llty(&et)?;
                    let nptr = f.ins(&format!("getelementptr {elt}, ptr {data}, i64 {flat}"));
                    let pp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
                    f.emit(format!("store ptr {nptr}, ptr {pp}"));
                    let ep = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
                    for (i, nv) in news.iter().enumerate() {
                        let xi = f.ins(&format!("getelementptr [{} x i64], ptr {ep}, i64 0, i64 {i}", news.len()));
                        f.emit(format!("store i64 {nv}, ptr {xi}"));
                    }
                    // The part keeps the base view's strides: its elements lie at those steps.
                    let sp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 2"));
                    for (i, sv) in base_strides.iter().enumerate() {
                        let xi = f.ins(&format!("getelementptr [{} x i64], ptr {sp}, i64 0, i64 {i}", base_strides.len()));
                        f.emit(format!("store i64 {sv}, ptr {xi}"));
                    }
                    return Ok(Val::new(ty.clone(), slot));
                }
                let (ety, eplace) = place(f, e)?;
                let lv = load_value(f, &ety, &eplace)?;
                return Ok(Val::new(ty.clone(), lv));
            }
            // A tile element `t[i, j]`: the tile stands in a slot, the cell
            // is its [0, i, j] element (the matrix ops address it the same).
            {
                let bt = deref_ty_pub(&plain(&base.ty));
                if matches!(&*bt, Tk::N(n, ..) if &**n == "tile") && idxs.len() == 2 && idxs.iter().all(|x| !matches!(&x.k, K::Rng(..))) {
                    let (elem, _r, _c) = super::ops::tile_dims_of(f, &base.ty)?;
                    let i0v = value(f, &idxs[0])?;
                    let i0 = as_i64(f, &i0v)?;
                    let i1v = value(f, &idxs[1])?;
                    let i1 = as_i64(f, &i1v)?;
                    let cell = super::ops::tile_cell(f, &base.v, &base.ty, &i0, &i1)?;
                    let elt = f.cx.llty(&plain(&elem))?;
                    let lv = f.ins(&format!("load {elt}, ptr {cell}"));
                    return Ok(Val::new(ty.clone(), lv));
                }
            }
            Err(notr("view index", e.l))?
        }
        K::Try(a) => {
            let v = value(f, a)?;
            if let Some((et, ev)) = v.fail.clone() {
                let cond = match &v.fail_cond {
                    Some(c) => {
                        let c = c.clone();
                        c
                    }
                    None => {
                        let flag = v.fail_flag.clone().ok_or_else(|| notr("? without a failure flag", e.l))?;
                        let b = f.ins(&format!("load i8, ptr {flag}"));
                        f.ins(&format!("icmp ne i8 {b}, 0"))
                    }
                };
                let fail_bb = f.new_bb("tryfail");
                let ok_bb = f.new_bb("tryok");
                f.cbr(&cond, &fail_bb, &ok_bb);
                f.start_bb(&fail_bb);
                super::stmt::fail_exit(f, et.clone(), ev.clone(), e.l)?;
                f.start_bb(&ok_bb);
                return Ok(Val::new(v.ty.clone(), v.v));
            }
            Val::new(ty.clone(), v.v)
        }
        K::Orelse(a, b) => {
            let va = value(f, a)?;
            if va.fail.is_none() || va.fail_flag.is_none() {
                super::bin::convert_val(f, va, &ty, e.l)?
            } else {
                // `a else b`: b stands only on a's failure path, and its value is
                // taken there; a's value is taken on the ok path.
                let flag_slot = va.fail_flag.clone().unwrap();
                let bad = f.ins(&format!("load i8, ptr {flag_slot}"));
                let is_bad = f.ins(&format!("icmp ne i8 {bad}, 0"));
                let va_c = super::bin::convert_val(f, va.clone(), &ty, e.l)?;
                let ok_bb = f.new_bb("orok");
                let fail_bb = f.new_bb("orfail");
                let done_bb = f.new_bb("ordone");
                f.cbr(&is_bad, &fail_bb, &ok_bb);
                f.start_bb(&fail_bb);
                let vb = value(f, b)?;
                let vb_c = super::bin::convert_val(f, vb.clone(), &ty, e.l)?;
                let vb_bb = f.cur_bb.clone();
                let (vb_fail, vb_flag) = (vb_c.fail.clone(), vb_c.fail_flag.clone());
                let vb_v = vb_c.v.clone();
                if !f.dead {
                    f.br(&done_bb);
                }
                f.start_bb(&ok_bb);
                f.br(&done_bb);
                f.start_bb(&done_bb);
                let lt = f.cx.llty(&plain(&ty))?;
                let sel = f.ins(&format!("phi {lt} [ {}, %{} ], [ {}, %{} ]", va_c.v, ok_bb, vb_v, vb_bb));
                let mut out = Val::new(ty.clone(), sel);
                out.fail = vb_fail;
                out.fail_flag = vb_flag;
                out
            }
        }
        K::Lend(a, b, _) => {
            // A loan into a place: on this target the place is the memory there is.
            let _ = place(f, b);
            value(f, a)?
        }
        K::Quant(..) | K::Sum(..) => quant_value(f, e, &ty)?,
        K::Rng(..) => return Err(notr("range as a value", e.l)),
        K::Call(_) => super::call::call_value(f, e, &ty)?,
    })
}

fn zero_of(f: &mut FnCtx, t: &Ty) -> R<String> {
    let slot = temp(f, t)?;
    Ok(load_value(f, t, &slot)?)
}

pub fn lit_as(f: &mut FnCtx, e: &Ex, ty: &Ty) -> R<Val> {
    match &e.k {
        K::Lit(kind, s, n) => lit(f, e, kind, s, *n, ty),
        _ => value(f, e),
    }
}

fn lit(f: &mut FnCtx, e: &Ex, kind: &str, s: &str, n: i64, ty: &Ty) -> R<Val> {
    if is_storage(&plain(ty)) && matches!(kind, "INT" | "CHAR" | "FLOAT") {
        // A scalar standing for a whole tile or vector: broadcast it.
        let (elem, count) = agg_elem_count(f, ty).ok_or_else(|| notr("aggregate literal", e.l))?;
        let scalar_ty = elem.clone();
        let sv = lit(f, e, kind, s, n, &scalar_ty)?;
        let slot = temp(f, ty)?;
        let elt = f.cx.llty(&elem)?;
        let flat_ty = format!("[{} x {}]", count, elt);
        for i in 0..count {
            let p = f.ins(&format!("getelementptr {flat_ty}, ptr {slot}, i64 0, i64 {i}"));
            f.emit(format!("store {elt} {}, ptr {p}", sv.v));
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    match kind {
        "INT" | "CHAR" => {
            let t = plain(ty);
            if f.in_clause && int_of(&Some(t.clone())).is_some() {
                // A clause integer has no width: the literal is its mathematical value.
                let clean: String = s.chars().filter(|c| *c != '_').collect();
                if let Ok(v) = clean.parse::<i128>() {
                    return Ok(Val::new(Arc::new(Tk::N("i128".into(), vec![], None, None)), v.to_string()));
                }
                if let Ok(v) = clean.parse::<u128>() {
                    return Ok(Val::new(Arc::new(Tk::N("i128".into(), vec![], None, None)), v.to_string()));
                }
            }
            let w = int_of(&Some(t.clone())).map(|x| width(&x) as u64).unwrap_or(64);
            Ok(Val::new(ty.clone(), int_bits(s, w)))
        }
        "FLOAT" => {
            // An untyped float literal stands as f64 (float_const's default).
            let t = plain(ty);
            let vt = if ntype(&t).is_empty() {
                Arc::new(Tk::N("f64".into(), vec![], None, None))
            } else {
                ty.clone()
            };
            Ok(Val::new(vt, float_const(f, s, ty)?))
        }
        "STRING" => {
            let bytes = unquote(s);
            let t = plain(ty);
            let g = f.cx.string_global(&bytes);
            let ptr = f.ins(&format!("getelementptr i8, ptr {g}, i64 0"));
            match &*t {
                Tk::S(_) => {
                    let a = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
                    let b = f.ins(&format!("insertvalue %gab.slice {a}, i64 {}, 1", bytes.len()));
                    Ok(Val::new(ty.clone(), b))
                }
                Tk::A(len, _) => {
                    let n = array_len(&f.cx.p, len).unwrap_or(bytes.len() as u64);
                    let slot = temp(f, ty)?;
                    if n > 0 && !bytes.is_empty() {
                        let take = (bytes.len() as u64).min(n);
                        f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {slot}, ptr {ptr}, i64 {take}, i1 false)"));
                    }
                    Ok(Val::new(ty.clone(), slot))
                }
                Tk::R(_, x) if matches!(&*plain(x), Tk::S(_)) => {
                    let a = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
                    let b = f.ins(&format!("insertvalue %gab.slice {a}, i64 {}, 1", bytes.len()));
                    Ok(Val::new(ty.clone(), b))
                }
                _ => {
                    let _ = n;
                    Err(notr("text literal", e.l))
                }
            }
        }
        "true" | "false" | "bool" => Ok(Val::new(ty.clone(), if s == "true" { "true".into() } else { "false".into() })),
        _ => Err(notr(&format!("literal {kind}"), e.l)),
    }
}

/// The cell array of a simulated (`in_memory`) device declaration: 256 i64 cells,
/// one per layout field, reset before every test by the harness.
pub fn declared_device_global(f: &mut FnCtx, di: usize) -> String {
    let name = format!("gab_dev_{di}");
    if f.cx.global_seen.insert(format!("dev{di}")) {
        f.cx.globals.push(format!("@{name} = global [256 x i64] zeroinitializer, align 8"));
        f.cx.devices.push(name.clone());
    }
    name
}

pub fn declared_device_value(f: &mut FnCtx, di: usize, ty: &Ty) -> R<Val> {
    let g = declared_device_global(f, di);
    let slot = temp(f, ty)?;
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr @{g}, 0"));
    f.emit(format!("store {{ ptr }} {one}, ptr {slot}"));
    Ok(Val::new(ty.clone(), slot))
}

/// The cells pointer inside a device value (borrowed or owned): device values are
/// aggregates here, so the value is a place holding the `{ ptr }` cell pointer.
/// A borrowed device value instead holds a pointer to that place (the borrow
/// itself), so the handle is loaded through it.
pub fn device_cells_ptr(f: &mut FnCtx, v: &Val) -> R<String> {
    // `v` is a place holding the `{ ptr }` handle, or, for a borrowed device,
    // already the loaded pointer to that place; either way one load of the
    // handle word does it.
    let loaded = f.ins(&format!("load {{ ptr }}, ptr {}", v.v));
    Ok(f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0")))
}

/// The bit fields of one layout register, read from the module text: the typed
/// program carries field types but not `at` positions (vc convert keeps only the
/// last offset), so the position of each named bit is recovered here.
pub fn layout_bitfields(f: &FnCtx, layout_di: usize, field: &str) -> Vec<(String, u64)> {
    let d = f.cx.p.d(layout_di);
    let text = f.cx.sem.m(crate::sem::ty::Mi(d.m as u32)).text.clone();
    let Some(cap) = crate::base::rx::rx(&format!(r"layout\s+{}\b", d.name)).cap(&text) else { return vec![] };
    let Some(open_rel) = text[cap.end()..].find('{') else { return vec![] };
    let start = cap.end() + open_rel;
    let mut depth = 0i32;
    let mut end = None;
    for (i, c) in text[start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    end = Some(start + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(end) = end else { return vec![] };
    let block = &text[start..=end];
    let needle = format!("{field}:");
    let mut at = 0usize;
    while let Some(rel) = block[at..].find(&needle) {
        let idx = at + rel;
        let rest = &block[idx..];
        let head = &rest[..rest.len().min(160)];
        if head.contains("register[") {
            let Some(bopen) = rest.find('{') else { return vec![] };
            let Some(bclose) = rest[bopen..].find('}') else { return vec![] };
            let inner = &rest[bopen + 1..bopen + bclose];
            let mut out = vec![];
            for cap in crate::base::rx::rx(r"(\w+)\s*:[^;{}]*?\bat\s+(\d+)").all(inner) {
                out.push((cap.g(1).to_string(), cap.g(2).parse().unwrap_or(0)));
            }
            return out;
        }
        at = idx + needle.len();
    }
    vec![]
}

fn id_value(f: &mut FnCtx, e: &Ex, name: &str, ty: &Ty) -> R<Val> {
    super::call::materialize(f, name)?;
    if let Some(b) = f.lookup(name) {
        let v = load_value(f, &b.ty, &b.place)?;
        f.track_derived(&b.place.clone(), &v.clone());
        return Ok(Val::new(b.ty.clone(), v));
    }
    if matches!(name, "lane" | "group" | "grid" | "subgroup") {
        let (t, p) = lane_values(f, name);
        let v = load_value(f, &t, &p)?;
        return Ok(Val::new(ty.clone(), v));
    }
    // A declared device stands for its simulated cells (SYNTAX 17.1, in_memory).
    {
        let module = f.decl_module();
        if let Some(Ent::D(di)) = f.cx.p.find(module, name) {
            let dt = f.cx.p.d(di).ty.clone().unwrap_or_else(|| ty.clone());
            if ntype(&plain(&dt)) == "device" {
                return declared_device_value(f, di, ty);
            }
        }
    }
    // A declared value of the environment stands for a zeroed global of its
    // type (the typed program carries no type on a declare, so the type of
    // this use is its type): `declare board: platform[Board]` is a Board.
    {
        let module = f.decl_module();
        if let Some(Ent::D(di)) = f.cx.p.find(module, name) {
            let pt = plain(ty);
            if &*f.cx.p.d(di).kind == "declare" && ntype(&pt) != "fn" {
                let eff = if ntype(&pt) == "platform" {
                    targs(&pt).first().cloned().unwrap_or_else(|| ty.clone())
                } else {
                    ty.clone()
                };
                let g = super::expr::declare_global(f, di, &eff);
                let v = load_value(f, &eff, &g)?;
                return Ok(Val::new(eff, v));
            }
        }
    }
    if let Some(r) = const_value(f, name, e.l) {
        let (t, p) = r?;
        let v = load_value(f, &t, &p)?;
        return Ok(Val::new(ty.clone(), v));
    }
    // A function or a constructor standing as a value.
    let module = f.decl_module();
    if let Some(Ent::D(di)) = f.cx.p.find(module, name) {
        let d = f.cx.p.d(di);
        if &*d.kind == "fn" {
            return super::call::fn_value(f, di, e, ty);
        }
        if &*d.kind == "union" || &*d.kind == "record" {
            // A case or record used as a constructor value: a function value built by the caller
            // sites that need it; standing alone it is the type itself.
            return Err(notr(&format!("constructor {name} as a value"), e.l));
        }
    }
    // A type parameter standing for a case (a constant parameter), or a name of the clauses.
    if let Some(t) = f.bind.get(name) {
        let t = plain(t);
        if let Tk::C(s) = &*t {
            if let Some(c) = s.strip_prefix('.') {
                return dot_value(f, e, c, ty);
            }
            if let Ok(v) = s.parse::<i128>() {
                return Ok(Val::new(ty.clone(), v.to_string()));
            }
            if let Some(v) = const_of(&f.cx.p, s) {
                return Ok(Val::new(ty.clone(), v.to_string()));
            }
        }
        if let Tk::N(..) = &*t {
            // A case parameter standing for a case of its union.
            if let Some(c) = show(&t).strip_prefix('.') {
                return dot_value(f, e, c, ty);
            }
        }
    }
    if name == &*f.cx.p.d(f.info.decl).name {
        return Err(notr("self name as a value", e.l));
    }
    Err(notr(&format!("name {name}"), e.l))
}

fn dot_value(f: &mut FnCtx, e: &Ex, name: &str, ty: &Ty) -> R<Val> {
    let t = plain(ty);
    if let Some(di) = tdecl(&t) {
        if &*f.cx.p.d(di).kind == "union" {
            let slot = temp(f, &t)?;
            if nullable_optional(&t) {
                // `.none` of a held value is the zeroed slot (null); a
                // `.some` standing alone here carries no payload.
                return Ok(Val::new(ty.clone(), slot));
            }
            let cases = case_types(&f.cx.p, &t).unwrap_or_default();
            let idx = cases.iter().position(|x| x.0 == name).ok_or_else(|| notr(&format!("case {name}"), e.l))?;
            let tlt = f.cx.llty(&t)?;
            let tagp = f.ins(&format!("getelementptr {tlt}, ptr {slot}, i64 0, i32 0"));
            f.emit(format!("store i32 {idx}, ptr {tagp}"));
            return Ok(Val::new(ty.clone(), slot));
        }
    }
    if matches!(&*t, Tk::C(_)) || matches!(&*t, Tk::X(..)) || matches!(&*t, Tk::Any) {
        return Ok(Val::new(ty.clone(), "0".into()));
    }
    // A case of a union whose type was not spelled, an order, a lock kind: a number no code reads.
    let _ = f;
    Ok(Val::new(ty.clone(), "0".into()))
}

fn un_value(f: &mut FnCtx, e: &Ex, op: &str, a: &Ex, ty: &Ty) -> R<Val> {
    match op {
        "*" => {
            let v = value(f, a)?;
            if let Some((et, ev)) = v.fail.clone() {
                let _ = (et, ev);
            }
            let (it, p) = deref_place(f, &v, e.l)?;
            let lv = load_value(f, &it, &p)?;
            Ok(Val::new(ty.clone(), lv))
        }
        "&" | "&mut" | "&out" => borrow_value(f, e, a, ty),
        "-" => {
            let v = value(f, a)?;
            let t = plain(&v.ty);
            if is_float(ntype(&t)) {
                let lt = f.cx.llty(&t)?;
                let r = f.ins(&format!("fneg {lt} {}", v.v));
                let rt = if ntype(&plain(ty)).is_empty() { v.ty.clone() } else { ty.clone() };
                return Ok(Val::new(rt, r));
            }
            if f.in_clause && int_wide_name(&t).is_some() {
                // `-a` in a clause is mathematical: widen first, then negate in i128.
                let w = wide(f, &v.v, &t)?;
                let r = f.ins(&format!("sub i128 0, {w}"));
                return Ok(Val::new(Arc::new(Tk::N("i128".into(), vec![], None, None)), r));
            }
            if !f.in_clause {
                if let K::Lit(_, s, _) = &a.k {
                    if let Some(n) = super::bin::int_name(ty) {
                        let w = width(&n) as u32;
                        if w < 128 {
                            if let Ok(v) = int_bits(s, 128).parse::<u128>() {
                                let mask = (1u128 << w) - 1;
                                return Ok(Val::new(ty.clone(), (0u128.wrapping_sub(v) & mask).to_string()));
                            }
                        }
                    }
                }
            }
            // In a typed width: bring the operand to the result type first
            // (a literal 2 for a u8 result negates/complements in u8, not i64).
            let v = if int_wide_name(&plain(ty)).is_some() && plain(ty) != t {
                super::bin::convert_val(f, v, ty, e.l)?
            } else {
                v
            };
            let lt = f.cx.llty(&plain(ty))?;
            let r = f.ins(&format!("sub {lt} 0, {}", v.v));
            Ok(Val::new(ty.clone(), r))
        }
        "!" => {
            let v = value(f, a)?;
            let lt = f.cx.llty(&plain(&v.ty))?;
            if lt == "i1" {
                let r = f.ins(&format!("xor i1 {}, true", v.v));
                Ok(Val::new(ty.clone(), r))
            } else {
                let r = f.ins(&format!("xor {lt} {}, -1", v.v));
                Ok(Val::new(ty.clone(), r))
            }
        }
        "~" => {
            // A literal complemented in the result type's width: `~2` for a u8
            // is 253, not the i64 -3 a later conversion would refuse.
            if !f.in_clause {
                if let K::Lit(_, s, _) = &a.k {
                    if let Some(n) = super::bin::int_name(ty) {
                        let w = width(&n) as u32;
                        if w < 128 {
                            if let Ok(v) = int_bits(s, 128).parse::<u128>() {
                                let mask = (1u128 << w) - 1;
                                return Ok(Val::new(ty.clone(), ((!v) & mask).to_string()));
                            }
                        }
                    }
                }
            }
            let v = value(f, a)?;
            // In the result type's width (in a clause that width is the
            // operand's own, per SYNTAX 7.2).
            let v = if int_wide_name(&plain(ty)).is_some() && plain(ty) != plain(&v.ty) {
                super::bin::convert_val(f, v, ty, e.l)?
            } else {
                v
            };
            let lt = f.cx.llty(&plain(ty))?;
            let r = f.ins(&format!("xor {lt} {}, -1", v.v));
            Ok(Val::new(ty.clone(), r))
        }
        _ => Err(notr(&format!("unary {op}"), e.l)),
    }
}

pub fn borrow_value(f: &mut FnCtx, e: &Ex, a: &Ex, ty: &Ty) -> R<Val> {
    if let K::Id(n) = &a.k {
        super::call::materialize(f, n)?;
    }
    // A borrow whose type the typed program did not record (a spawn argument, say)
    // takes the type of the place it borrows: the shape is all the callers read.
    let any_ty;
    let ty = if matches!(&*plain(ty), Tk::Any) {
        match place(f, a) {
            Ok((pty, _)) => {
                any_ty = Arc::new(Tk::R("&".into(), pty));
                &any_ty
            }
            Err(_) => ty,
        }
    } else {
        ty
    };
    // A borrow of a borrow value is the address of the borrow's own place.
    if let Tk::R(_, inner2) = &*plain(ty) {
        if matches!(&*plain(inner2), Tk::R(..)) {
            if let Ok((_, place)) = place(f, a) {
                return Ok(Val::new(ty.clone(), place));
            }
        }
    }
    if let K::Idx(_, x) = &a.k {
        if matches!(&x.k, K::Rng(..)) {
            let v = value(f, a)?;
            return Ok(Val::new(ty.clone(), v.v));
        }
    }
    let at = ty_of(&a.ty);
    // A borrow of a double-borrowed slice loads the slice struct it points to.
    if matches!(&*plain(ty), Tk::R(_, x) if is_slice_like(x)) {
        if let K::Id(n) = &a.k {
            if let Some(b) = f.lookup(n) {
                if let Tk::R(_, inner_b) = &*plain(&b.ty) {
                    if matches!(&*plain(inner_b), Tk::R(..)) {
                        let pv = load_value(f, &b.ty, &b.place)?;
                        let sv = f.ins(&format!("load %gab.slice, ptr {pv}"));
                        return Ok(Val::new(ty.clone(), sv));
                    }
                }
            }
        }
    }
    // A borrow of a borrow is the borrow itself.
    if let K::Id(n) = &a.k {
        if let Some(b) = f.lookup(n) {
            if matches!(&*plain(&b.ty), Tk::R(..)) {
                // A double borrow of a borrow is the address of its place.
                if matches!(&*plain(ty), Tk::R(_, x) if matches!(&*plain(x), Tk::R(..))) {
                    return Ok(Val::new(ty.clone(), b.place.clone()));
                }
                let v = load_value(f, &b.ty, &b.place)?;
                return Ok(Val::new(ty.clone(), v));
            }
            if held(&b.ty).is_some() {
                let v = load_value(f, &b.ty, &b.place)?;
                let (inner, fat) = held(&b.ty).unwrap();
                let _ = inner;
                if fat {
                    return Ok(Val::new(ty.clone(), v));
                }
                let p = f.ins(&format!("extractvalue {{ ptr }} {v}, 0"));
                return Ok(Val::new(ty.clone(), p));
            }
            let _ = &inner_unused(b.ty.clone());
        }
    }
    // A borrow of an owner value standing in an expression.
    if held(&at).is_some() && matches!(&*plain(ty), Tk::R(_, x) if is_slice_like(x)) {
        let v = value(f, a)?;
        return Ok(Val::new(ty.clone(), v.v));
    }
    let (pty, pplace) = match place(f, a) {
        Ok(x) => x,
        Err(_) => {
            let v = value(f, a)?;
            let inner_want_slice2 = matches!(&*plain(ty), Tk::R(_, x) if is_slice_like(x));
            if inner_want_slice2 {
                if is_slice_like(&v.ty) {
                    return Ok(Val::new(ty.clone(), v.v));
                }
                let (_, ptr, len) = slice_of(f, &v, e.l)?;
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
                return Ok(Val::new(ty.clone(), s2));
            }
            if is_agg(&plain(&v.ty)) {
                return Ok(Val::new(ty.clone(), v.v));
            }
            // A temporary value: borrow its own slot.
            let slot = temp(f, &v.ty)?;
            store_value(f, &v.ty, &slot, &v.v);
            return Ok(Val::new(ty.clone(), slot));
        }
    };
    let inner_want_slice = matches!(&*plain(ty), Tk::R(_, x) if is_slice_like(x));
    if inner_want_slice {
        // The requested borrow type may still carry a generic length
        // (`&[A.KEY + 8]u8` at an `Opener.unwrap` call) while the place itself
        // stands concrete (`[40]u8`, from the value bound there). The value
        // produced describes the place, so its type goes by the place's type
        // under the same borrow mode; otherwise taking the slice apart
        // cannot count the generic length.
        let mode = match &*plain(ty) {
            Tk::R(m, _) => m.clone(),
            _ => "&".into(),
        };
        if matches!(&*plain(&pty), Tk::R(_, x) if is_slice_like(x)) {
            // The place holds a slice borrow; load it before taking it apart.
            let sv = load_value(f, &pty, &pplace)?;
            return Ok(Val::new(pty.clone(), sv));
        }
        if is_slice_like(&pty) {
            let sv = load_value(f, &pty, &pplace)?;
            return Ok(Val::new(Arc::new(Tk::R(mode, pty.clone())), sv));
        }
        let (et, ptr, len) = slice_of(f, &Val::new(pty.clone(), pplace.clone()), e.l)?;
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
        let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
        return Ok(Val::new(Arc::new(Tk::R(mode, Arc::new(Tk::S(et)))), s2));
    }
    if held(&pty).is_some() {
        let v = load_value(f, &pty, &pplace)?;
        let (inner, fat) = held(&pty).unwrap();
        let _ = inner;
        if fat {
            return Ok(Val::new(ty.clone(), v));
        }
        let p = f.ins(&format!("extractvalue {{ ptr }} {v}, 0"));
        return Ok(Val::new(ty.clone(), p));
    }
    if matches!(&*plain(&pty), Tk::R(..)) {
        let v = load_value(f, &pty, &pplace)?;
        return Ok(Val::new(ty.clone(), v));
    }
    // The value is the place itself, so under a single borrow it carries the
    // place's type: the requested borrow type may still name a generic
    // length (`&[A.KEY + 8]u8` for a `[40]u8` local) that nothing here can
    // count, while the place stands concrete.
    let out_ty = match &*plain(ty) {
        Tk::R(m, x) if !matches!(&*plain(x), Tk::R(..)) => Arc::new(Tk::R(m.clone(), pty.clone())),
        _ => ty.clone(),
    };
    Ok(Val::new(out_ty, pplace))
}

fn inner_unused(_t: Ty) {}

pub fn arr_value(f: &mut FnCtx, e: &Ex, elems: &[Ex], ty: &Ty, dest: Option<String>) -> R<Val> {
    let t = plain(ty);
    let (len, et) = match &*t {
        Tk::A(n, x) => (array_len(&f.cx.p, n).unwrap_or(elems.len() as u64), x.clone()),
        Tk::N(..) if ntype(&t) == "vec" => {
            let a = targs(&t);
            (const_of(&f.cx.p, &show(&a[1])).unwrap_or(elems.len() as i128) as u64, a[0].clone())
        }
        _ => {
            let et = elems.first().and_then(|x| x.ty.clone()).unwrap_or_else(|| Arc::new(Tk::Any));
            (elems.len() as u64, et)
        }
    };
    let aty = Arc::new(Tk::A(len.to_string().into(), et.clone()));
    let has_dest = dest.is_some();
    let slot = match dest {
        Some(d) => d,
        None => temp(f, &aty)?,
    };
    let lt = f.cx.llty(&aty)?;
    for (i, el) in elems.iter().enumerate() {
        if !matches!(&*plain(&et), Tk::R(..)) {
            super::stmt::note_move(f, el);
        }
        let p = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
        if has_dest {
            if let Some(fv) = super::call::value_into(f, el, &p, &et)? {
                if let Some((ft, fe)) = fv.fail.clone() {
                    return Ok(Val::new(ty.clone(), slot).with_fail(ft, fe));
                }
            }
            continue;
        }
        let v = value(f, el)?;
        store_value(f, &et, &p, &v.v);
        if let Some((ft, fe)) = v.fail.clone() {
            return Ok(Val::new(ty.clone(), slot).with_fail(ft, fe));
        }
    }
    Ok(Val::new(ty.clone(), slot))
}

pub fn rep_value(f: &mut FnCtx, e: &Ex, a: &Ex, cnt: &Ex, ty: &Ty, dest: Option<String>) -> R<Val> {
    let t = plain(ty);
    let (len, et) = match &*t {
        Tk::A(n, x) => {
            let mut seen = vec![];
            let from_cnt = const_int(&f.cx.p, cnt, &mut seen).and_then(|v| u64::try_from(v).ok());
            (array_len(&f.cx.p, n).or(from_cnt).unwrap_or(0), x.clone())
        }
        Tk::N(..) if ntype(&t) == "vec" => {
            let ar = targs(&t);
            (const_of(&f.cx.p, &show(&ar[1])).unwrap_or(0) as u64, ar[0].clone())
        }
        _ => (0, ty_of(&a.ty)),
    };
    let v = value(f, a)?;
    let cv = value(f, cnt)?;
    let _ = cv;
    let aty = Arc::new(Tk::A(len.to_string().into(), et.clone()));
    let has_dest = dest.is_some();
    let slot = match dest {
        Some(d) => d,
        None => temp(f, &aty)?,
    };
    let lt = f.cx.llty(&aty)?;
    // A literal fill whose every byte is the same (zero of any element size,
    // or any literal of a one-byte element) is one memset: the elementwise
    // stores below would name each element in the IR (a `[0; 4096]` block
    // cost 4,178 stores on the server build).
    fn fill_byte(f: &FnCtx, et: &Ty, a: &Ex) -> Option<u8> {
        // A fresh atomic is its value in its own storage.
        if let (K::Call(c), Some(inner)) = (&a.k, super::types::atomic_inner(et)) {
            let same = size_align(&f.cx.p, &plain(et), 0)? == size_align(&f.cx.p, &plain(&inner), 0)?;
            return if same && c.fun.is_none() && c.ctor.is_none() && c.a.len() == 1 && matches!(c.a[0].1.k, K::Lit(..)) { fill_byte(f, &inner, &c.a[0].1) } else { None };
        }
        let lit: Option<i128> = match &a.k {
            K::Lit(kind, s, _) if &**kind == "INT" || &**kind == "CHAR" => s.replace('_', "").parse::<i128>().ok(),
            K::Lit(kind, s, _) if &**kind == "FLOAT" => {
                if s.replace('_', "").parse::<f64>().ok()? == 0.0 {
                    Some(0)
                } else {
                    return None;
                }
            }
            K::Lit(kind, s, _) if matches!(&**kind, "true" | "false" | "bool") => Some((&**s == "true") as i128),
            K::Un(op, inner) if &**op == "-" => match &inner.k {
                K::Lit(_, s, _) => s.replace('_', "").parse::<i128>().ok().map(|x| -x),
                _ => return None,
            },
            _ => return None,
        };
        let v = lit?;
        let (esz, _) = size_align(&f.cx.p, &plain(et), 0)?;
        if esz == 1 {
            Some(v as u8)
        } else if v == 0 {
            Some(0)
        } else {
            None
        }
    }
    if len >= 8 {
        if let Some(byte) = fill_byte(f, &et, a) {
            if let Some((esz, _)) = size_align(&f.cx.p, &plain(&et), 0) {
                let total = len * esz;
                if byte == 0 && f.zeroed && !f.cx.opts.check {
                    return Ok(Val::new(ty.clone(), slot));
                }
                if f.cx.opts.check {
                    f.emit(format!("call void @gab_shadow_write(ptr {slot}, i64 {total})"));
                }
                // Plant skip-zero (with the temporary zeroing in
                // llty::alloca_z): the one-memset literal fill is
                // skipped, so the array keeps the slot's old bytes.
                if !super::cx::gab_plant("skip-zero") {
                    f.emit(format!("call void @llvm.memset.p0.i64(ptr {slot}, i8 {byte}, i64 {total}, i1 false)"));
                }
                return Ok(Val::new(ty.clone(), slot));
            }
        }
    }
    if len > 64 {
        // Large fills loop at run time instead of naming every element:
        // the unrolled form cost 4,096 stores for one server static.
        let i_slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
        f.emit(format!("store i64 0, ptr {i_slot}"));
        let head = f.new_bb("rep");
        let body = f.new_bb("repb");
        let done = f.new_bb("repd");
        f.br(&head);
        f.start_bb(&head);
        let i = f.ins(&format!("load i64, ptr {i_slot}"));
        let cont = f.ins(&format!("icmp ult i64 {i}, {len}"));
        f.cbr(&cont, &body, &done);
        f.start_bb(&body);
        let p = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
        store_value(f, &et, &p, &v.v);
        let ni = f.ins(&format!("add i64 {i}, 1"));
        f.emit(format!("store i64 {ni}, ptr {i_slot}"));
        f.br(&head);
        f.start_bb(&done);
        return Ok(Val::new(ty.clone(), slot));
    }
    for i in 0..len {
        let p = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i64 {i}"));
        store_value(f, &et, &p, &v.v);
    }
    Ok(Val::new(ty.clone(), slot))
}

fn fld_value(f: &mut FnCtx, e: &Ex, a: &Ex, name: &str, ty: &Ty) -> R<Val> {
    // Module constants and types: `mod.CONST`, `T.CONST` on a type parameter's value.
    if let Some(at) = a.ty.clone() {
        match &*plain(&at) {
            Tk::X(k, s) if &**k == "mod" => {
                if let Some(m) = f.cx.p.mods_all().iter().position(|m| &*m.name == &**s) {
                    if let Some(di) = f.cx.p.m(m).d.get(name).copied() {
                        let d = f.cx.p.d(di);
                        if &*d.kind == "const" || &*d.kind == "static" {
                            let fake = Arc::new(E { k: K::Id(name.into()), l: e.l, ty: Some(ty.clone()), steps: 0 });
                            let (t, p) = const_decl_place(f, di, &fake)?;
                            let v = load_value(f, &t, &p)?;
                            return Ok(Val::new(ty.clone(), v));
                        }
                    }
                }
                return Err(notr(&format!("module member {name}"), e.l));
            }
            Tk::X(k, _) if &**k == "ctor" => {
                return dot_value(f, e, name, ty);
            }
            Tk::X(k, n) if &**k == "type" => {
                if let Some(t) = f.bind.get(&**n).cloned() {
                    // An implemented constant of that type.
                    let found_ex = f
                        .cx
                        .p
                        .implconst_all()
                        .iter()
                        .find(|(tn, kk, _, _)| &**tn == ntype(&plain(&t)) && &**kk == name)
                        .map(|x| x.2.clone());
                    if let Some(ex) = found_ex {
                        let v = value(f, &ex)?;
                        return Ok(Val::new(ty.clone(), v.v));
                    }
                }
                return Err(notr(&format!("constant {name} of a type"), e.l));
            }
            _ => {}
        }
    }
    let v = value(f, a)?;
    // Simulated device registers: a field of a device is a register cell, a field
    // of a register is one of its bit fields in that cell.
    {
        let bt = deref_ty_pub(&plain(&v.ty));
        let bt_dev = match held(&bt) {
            Some((inner, _)) => plain(&inner),
            None => bt.clone(),
        };
        if ntype(&bt_dev) == "device" {
            if let Some(layout_ty) = targs(&bt_dev).first().cloned() {
                if let Some(fields) = field_types(&f.cx.p, &layout_ty) {
                    if let Some((fi, (_, fty))) = fields.iter().enumerate().find(|(_, (n, _))| n == name) {
                        // The device value may travel as a place or as a
                        // `{ ptr }` register; go through its place when it has one.
                        let cells = match place(f, a) {
                            Ok((_, pl)) => {
                                // A borrowed device's place holds a pointer to
                                // the handle place; an owned one's holds the
                                // handle word itself.
                                let hp = if matches!(&*plain(&ty_of(&a.ty)), Tk::R(..)) {
                                    f.ins(&format!("load ptr, ptr {pl}"))
                                } else {
                                    pl.clone()
                                };
                                let loaded = f.ins(&format!("load {{ ptr }}, ptr {hp}"));
                                f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0"))
                            }
                            Err(_) => device_cells_ptr(f, &v)?,
                        };
                        let cellp = f.ins(&format!("getelementptr i64, ptr {cells}, i64 {fi}"));
                        return Ok(Val::new(fty.clone(), cellp));
                    }
                }
            }
        }
        // A bit field of a value read out of a register: the typed program
        // carries only the plain integer, so the bits are recovered from the
        // one register bit field of this name in the program (refused when
        // the name is ambiguous).
        if is_int(&ntype(&bt)) && !matches!(name, "len" | "count") {
            let mut hits: Vec<u64> = vec![];
            for di in 0..f.cx.p.decls_all().len() {
                let d = f.cx.p.d(di);
                if &*d.kind != "layout" {
                    continue;
                }
                let layout_ty: Ty = Arc::new(Tk::N(d.name.clone(), vec![], Some(di), None));
                let Some(fields) = field_types(&f.cx.p, &layout_ty) else { continue };
                for (regname, rty) in &fields {
                    if ntype(&plain(rty)) != "register" {
                        continue;
                    }
                    for (bn, pos) in layout_bitfields(f, di, regname) {
                        if &*bn == name {
                            hits.push(pos);
                        }
                    }
                }
            }
            hits.sort_unstable();
            hits.dedup();
            if hits.len() == 1 {
                let pos = hits[0];
                let x = as_i64(f, &v)?;
                let shifted = if pos == 0 { x } else { f.ins(&format!("lshr i64 {x}, {pos}")) };
                let ty_plain = plain(ty);
                let width: u64 = if ntype(&ty_plain) == "bool" {
                    1
                } else {
                    width(&ntype(&ty_plain)) as u64
                };
                let masked = if width >= 64 {
                    shifted
                } else {
                    let mask = (1u64 << width) - 1;
                    f.ins(&format!("and i64 {shifted}, {mask}"))
                };
                if ntype(&ty_plain) == "bool" {
                    let c = f.ins(&format!("icmp ne i64 {masked}, 0"));
                    let z = f.ins(&format!("zext i1 {c} to i64"));
                    let out = match f.cx.llty(&ty_plain) {
                        Ok(lt) if lt.starts_with('i') && lt != "i64" => f.ins(&format!("trunc i64 {z} to {lt}")),
                        _ => z,
                    };
                    return Ok(Val::new(ty.clone(), out));
                }
                let out = match f.cx.llty(&ty_plain) {
                    Ok(lt) if lt.starts_with('i') && lt != "i64" => f.ins(&format!("trunc i64 {masked} to {lt}")),
                    _ => masked,
                };
                return Ok(Val::new(ty.clone(), out));
            }
        }
        if ntype(&bt) == "register" {
            if let K::Fld(dev_expr, regname) = &a.k {
                let dev_ty0 = deref_ty_pub(&plain(&ty_of(&dev_expr.ty)));
                let dev_ty = match held(&dev_ty0) {
                    Some((inner, _)) => plain(&inner),
                    None => dev_ty0,
                };
                if ntype(&dev_ty) == "device" {
                    if let Some(layout_ty) = targs(&dev_ty).first().cloned() {
                        if let Some(ldi) = tdecl(&layout_ty) {
                            let bits = layout_bitfields(f, ldi, regname);
                            if bits.iter().any(|(n, _)| n == name) {
                                return Ok(Val::new(ty.clone(), v.v.clone()));
                            }
                        }
                    }
                }
            }
        }
    }
    // @field accessors of a translation table (SYNTAX.md 16.2): the
    // simulated table stands at level 0 with no entries.
    {
        let bt0 = deref_ty_pub(&plain(&v.ty));
        let inner = held(&bt0).map(|(i, _)| plain(&i)).unwrap_or_else(|| bt0.clone());
        if ntype(&inner) == "table" && matches!(name, "level" | "entries") {
            return Ok(Val::new(ty.clone(), "0".into()));
        }
    }
    // @field accessors of an execution or a paused thread (SYNTAX.md 16.5):
    // number at 0, note at 8, priority the higher of own (16) and inherited
    // (17), in the one buffer behind the value (see ops.rs).
    {
        let bt0 = deref_ty_pub(&plain(&v.ty));
        let inner = held(&bt0).map(|(i, _)| plain(&i)).unwrap_or_else(|| bt0.clone());
        if (ntype(&inner) == "execution" || ntype(&inner) == "paused") && matches!(name, "priority" | "number" | "note") {
            let buf = super::ops::exec_buf(f, &v, e.l)?;
            let at = |f: &mut FnCtx, off: i64| f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
            let got = if name == "priority" {
                let own_p = at(f, 16);
                let inh_p = at(f, 17);
                let own = f.ins(&format!("load i8, ptr {own_p}"));
                let inh = f.ins(&format!("load i8, ptr {inh_p}"));
                let ow = f.ins(&format!("zext i8 {own} to i64"));
                let iw = f.ins(&format!("zext i8 {inh} to i64"));
                let hi = f.ins(&format!("icmp ugt i64 {ow}, {iw}"));
                let best = f.ins(&format!("select i1 {hi}, i64 {ow}, i64 {iw}"));
                match f.cx.llty(&plain(ty)) {
                    Ok(lt) if lt == "i8" => f.ins(&format!("trunc i64 {best} to i8")),
                    _ => best,
                }
            } else {
                let off = if name == "note" { 8 } else { 0 };
                let p = at(f, off);
                f.ins(&format!("load i64, ptr {p}"))
            };
            return Ok(Val::new(ty.clone(), got));
        }
    }
    // @field accessor of an accelerator queue (SYNTAX.md 19.3): the number
    // of the queue's device; the simulated queue stands at device 0.
    {
        let btq = deref_ty_pub(&plain(&v.ty));
        if ntype(&btq) == "queue" && name == "device" && targs(&btq).len() == 1 {
            return Ok(Val::new(ty.clone(), "0".into()));
        }
    }
    let has_field = field_types(&f.cx.p, &deref_ty_pub(&plain(&v.ty))).map_or(false, |fs| fs.iter().any(|x| x.0 == name));
    // @field accessors of a block header and of an owner in a block (SYNTAX.md 10):
    // size, unit, number and offset stand at fixed places in the block buffer.
    {
        let bt0 = deref_ty_pub(&plain(&v.ty));
        let is_block = |t: &Ty| tdecl(t).map_or(false, |di| &*f.cx.p.d(di).name == "block");
        let held_block = held(&bt0).map_or(false, |(i, _)| is_block(&plain(&i)));
        let own_block = ntype(&bt0) == "own" && targs(&bt0).get(1).map_or(false, |a| show(&plain(a)) == ".block");
        let off = if (is_block(&bt0) || held_block) && matches!(name, "size" | "unit" | "number" | "offset") {
            Some(match name {
                "size" => 0,
                "unit" => 8,
                "number" => 16,
                _ => 24,
            })
        } else if own_block && matches!(name, "room" | "unit") {
            Some(match name {
                "room" => 0,
                _ => 8,
            })
        } else {
            None
        };
        if let Some(off) = off {
            let buf = if own_block && matches!(&*plain(&v.ty), Tk::R(..)) {
                // A borrowed owner binding's value is the address of the
                // wrapper place: load the wrapper there, take its buffer.
                let lw = f.ins(&format!("load {{ ptr }}, ptr {}", v.v));
                f.ins(&format!("extractvalue {{ ptr }} {lw}, 0"))
            } else if matches!(&*plain(&v.ty), Tk::R(..)) {
                v.v.clone()
            } else if held(&plain(&v.ty)).is_some() || own_block {
                f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v))
            } else {
                v.v.clone()
            };
            let p = f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"));
            let lt = f.cx.llty(&plain(ty))?;
            let lv = f.ins(&format!("load {lt}, ptr {p}"));
            return Ok(Val::new(ty.clone(), lv));
        }
    }
    {
        let bt0 = deref_ty_pub(&plain(&v.ty));
        let view_ty = if ntype(&bt0) == "view" {
            Some(bt0.clone())
        } else {
            held(&bt0).map(|(i, _)| plain(&i)).filter(|i| ntype(i) == "view")
        };
        if name == "extents" {
            if let Some(vt) = view_ty {
                let base = if matches!(&*plain(&v.ty), Tk::R(..)) {
                    v.v.clone()
                } else if held(&plain(&v.ty)).is_some() {
                    f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v))
                } else {
                    v.v.clone()
                };
                let ep = f.ins(&format!("getelementptr i8, ptr {base}, i64 8"));
                let rank = targs(&vt).get(1).and_then(|r| const_of(&f.cx.p, &show(&plain(r)))).unwrap_or(0);
                let as_array = matches!(&*plain(&deref_ty_pub(&plain(ty))), Tk::A(..));
                if as_array {
                    return Ok(Val::new(ty.clone(), ep));
                }
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ep}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {rank}, 1"));
                return Ok(Val::new(ty.clone(), s2));
            }
        }
    }
    let own_field = !has_field && f.cx.p.method(&deref_ty_pub(&plain(&v.ty)), name).is_some_and(|m| f.cx.p.d(m).attrs.iter().any(|a| &**a == "field") && f.cx.p.d(m).body.is_some());
    if (name == "len" || name == "count" || own_field) && !has_field {
        let bt = deref_ty_pub(&plain(&v.ty));
        if let Some((inner, _)) = held(&bt) {
            if ntype(&plain(&inner)) == "unwritten" {
                let cap = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 1", v.v));
                return Ok(Val::new(ty.clone(), cap));
            }
        }
        let v = &v;
        // A `len` that is a method, not a field of a slice: `List.len` returns its `used`.
        if let Some(mdi) = f.cx.p.method(&bt, "len").filter(|_| name == "len") {
            let body = f.cx.p.d(mdi).body.clone();
            if let Some(body) = &body {
                if body.len() == 1 {
                    if let Sk::Return(Some(re), End::None, None, None) = &body[0].k {
                        if let Some(fname) = match &re.k { K::Fld(s, x) if matches!(&s.k, K::Id(n) if &**n == "self") => Some(x), _ => None } {
                            let fname = fname.to_string();
                            let (_, fp) = field_place_of_value_pub(f, v, &fname, e.l)?;
                            let lv = load_value(f, &ty_of(&re.ty), &fp)?;
                            return Ok(Val::new(ty.clone(), lv));
                        }
                    }
                }
            }
        }
        // A `len`/`count` method with a body of its own is called.
        if let Some(mdi) = f.cx.p.method(&bt, name) {
            if f.cx.p.d(mdi).body.is_some() {
                let mut bind: Bind = Bind::new();
                bind.insert("Self".to_string(), bt.clone());
                for ((g, _), a) in f.cx.p.d(mdi).gens.iter().zip(targs(&bt).iter()) {
                    bind.insert(g.to_string(), a.clone());
                }
                let ii = f.cx.instance(mdi, &bind);
                if ii != usize::MAX {
                    let info = f.cx.fns[ii].clone();
                    // Behind a borrow the object stands where the borrow leads, not where the borrow itself lies.
                    let rplace = if matches!(&*plain(&v.ty), Tk::R(..)) { v.v.clone() } else { place(f, a)?.1 };
                    let dummy = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: e.l, ty: Some(ty.clone()), steps: 0 });
                    let r = super::call::emit_call_values(f, &dummy, &info, vec![rplace], &info.result, None, None)?;
                    return Ok(Val::new(ty.clone(), r.v).with_fail_opt(r.fail.clone()));
                }
            }
        }
        let arena_bt = held(&bt).map(|(i, _)| plain(&i)).unwrap_or_else(|| bt.clone());
        if ntype(&arena_bt) == "arena" && name == "len" {
            let hp = super::ops::payload_ptr(f, v);
            let cp = f.ins(&format!("getelementptr i8, ptr {hp}, i64 8"));
            let cnt = f.ins(&format!("load i64, ptr {cp}"));
            return Ok(Val::new(ty.clone(), cnt));
        }
        let (_, _, len) = slice_of(f, &v, e.l)?;
        return Ok(Val::new(ty.clone(), len));
    }
    {
        let bt3 = deref_ty_pub(&plain(&v.ty));
        let bn3 = ntype(&bt3).to_string();
        if bn3 == "offsets" && name == "blocks" {
            let sv = if matches!(&*plain(&v.ty), Tk::R(..)) {
                let lt0 = f.cx.llty(&bt3)?;
                f.ins(&format!("load {lt0}, ptr {}", v.v))
            } else {
                v.v.clone()
            };
            let r = f.ins(&format!("extractvalue {{ ptr, i64 }} {sv}, 1"));
            return Ok(Val::new(ty.clone(), r));
        }
        if bn3 == "rank" && name == "bucket" {
            let r = f.ins(&format!("extractvalue {{ i64, i64 }} {}, 1", v.v));
            return Ok(Val::new(ty.clone(), r));
        }
        if bn3 == "arena" && name == "count" {
            let sp = if matches!(&*plain(&v.ty), Tk::R(..)) {
                v.v.clone()
            } else if held(&plain(&v.ty)).is_some() {
                let h = f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v));
                h
            } else {
                v.v.clone()
            };
            let cp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 8"));
            let r = f.ins(&format!("load i64, ptr {cp}"));
            return Ok(Val::new(ty.clone(), r));
        }
        if bn3 == "appender" && name == "len" {
            let sv = if matches!(&*plain(&v.ty), Tk::R(..)) {
                let lt0 = f.cx.llty(&bt3)?;
                f.ins(&format!("load {lt0}, ptr {}", v.v))
            } else {
                v.v.clone()
            };
            let r = f.ins(&format!("extractvalue {{ ptr, ptr, i64, i64 }} {sv}, 2"));
            return Ok(Val::new(ty.clone(), r));
        }
    }
    // Lane and group numbers of a kernel, in the four materialized words.
    {
        let v_place = place(f, a).ok().map(|x| x.1);
        let v = &v;
        let bt = deref_ty_pub(&plain(&v.ty));
        let bn = ntype(&bt).to_string();
        if matches!(bn.as_str(), "lane_id" | "group_id" | "grid_id" | "subgroup_id") {
            let slot: i32 = match (bn.as_str(), name) {
                ("group_id" | "subgroup_id", "index") => 1,
                (_, "index") => 0,
                ("lane_id", "lane") => 0,
                ("group_id", "lane") => 0,
                ("subgroup_id", "lane") => 0,
                (_, "group") => 1,
                (_, "row") => 4,
                (_, "column") => 5,
                ("lane_id" | "group_id" | "grid_id", "plane") => 7,
                ("grid_id", _) => 0,
                (_, "first") => 2,
                (_, "present") => 3,
                ("group_id" | "subgroup_id" | "lane_id", "size") => 6,
                (_, "size") => 3,
                (_, "count") => 3,
                (_, "total") => 3,
                _ => -1,
            };
            if slot >= 0 {
                let lt = f.cx.llty(&bt)?;
                let base = v_place.clone().unwrap_or_else(|| v.v.clone());
                let p = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 {slot}"));
                let r = f.ins(&format!("load i64, ptr {p}"));
                let cvt = super::bin::convert_val(f, Val::new(Arc::new(Tk::N("i64".into(), vec![], None, None)), r), ty, e.l)?;
                return Ok(cvt);
            }
        }
    }
    {
        let bt2 = match held(&plain(&v.ty)) {
            Some((inner, _)) => plain(&inner),
            None => deref_ty_pub(&plain(&v.ty)),
        };
        if ntype(&bt2) == "view" && name == "extents" {
            let rank = targs(&bt2).get(1).and_then(|x| const_of(&f.cx.p, &show(x))).unwrap_or(0);
            let lt = f.cx.llty(&bt2)?;
            let base = if ntype(&plain(&v.ty)) == "own" {
                super::ops::payload_ptr(f, &v)
            } else {
                v.v.clone()
            };
            let p = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 1"));
            let aty = Arc::new(Tk::A(rank.to_string().into(), Arc::new(Tk::N("usize".into(), vec![], None, None))));
            let lv = load_value(f, &aty, &p)?;
            return Ok(Val::new(ty.clone(), lv));
        }
    }
    // A coded union field of a byte-exact layout holds its code; reading it gives the case.
    {
        let stripped = deref_ty_pub(&plain(&v.ty));
        let bt = match held(&stripped) {
            Some((inner, _)) => plain(&inner),
            None => stripped,
        };
        if layout_offsets(&f.cx.p, &bt).is_some() {
            if let Some(fields) = field_types(&f.cx.p, &bt) {
                if let Some((_, fty)) = fields.iter().find(|x| x.0 == name) {
                    if let Some(code_ty) = coded_union_code(&f.cx.p, fty) {
                        let udi = tdecl(&plain(fty)).unwrap_or(usize::MAX);
                        let (fty2, fp) = field_place_of_value_pub(f, &v, name, e.l)?;
                        let _ = fty2;
                        let code_v = load_value(f, &code_ty, &fp)?;
                        let code_i = as_i64(f, &Val::new(code_ty.clone(), code_v))?;
                        let codes = if udi != usize::MAX { f.cx.p.d(udi).codes.clone() } else { vec![] };
                        let mut tag = "0".to_string();
                        for (idx, cd) in codes.iter().enumerate().skip(1) {
                            let eq = f.ins(&format!("icmp eq i64 {code_i}, {cd}"));
                            tag = f.ins(&format!("select i1 {eq}, i32 {idx}, i32 {tag}"));
                        }
                        if codes.is_empty() {
                            let z = f.ins(&format!("trunc i64 {code_i} to i32"));
                            tag = z;
                        }
                        let slot = temp(f, ty)?;
                        let ult = f.cx.llty(&plain(ty))?;
                        let tp = f.ins(&format!("getelementptr {ult}, ptr {slot}, i64 0, i32 0"));
                        f.emit(format!("store i32 {tag}, ptr {tp}"));
                        return Ok(Val::new(ty.clone(), slot));
                    }
                }
            }
        }
    }
    // A declared member of a platform interface (`board.console`): the
    // member stands for a zeroed global of the access's type.
    {
        let bt = deref_ty_pub(&plain(&v.ty));
        let bt = match held(&bt) {
            Some((inner, _)) => plain(&inner),
            None => bt,
        };
        let mdi = tdecl(&bt).and_then(|di| {
            let d = f.cx.p.d(di);
            if &*d.kind == "interface" {
                d.fns.iter().find(|(n, _)| &**n == name).map(|x| x.1)
            } else {
                None
            }
        });
        if let Some(mdi) = mdi {
            if matches!(&*f.cx.p.d(mdi).kind, "declare" | "role") {
                let g = super::expr::declare_global(f, mdi, ty);
                let lv = load_value(f, ty, &g)?;
                return Ok(Val::new(ty.clone(), lv));
            }
        }
    }
    let (fty, p) = field_place_of_value_pub(f, &v, name, e.l)?;
    let lv = load_value(f, &fty, &p)?;
    Ok(Val::new(ty.clone(), lv))
}

pub fn const_decl_place(f: &mut FnCtx, di: usize, e: &Ex) -> R<(Ty, String)> {
    let (dkind, dty, dval) = {
        let d = f.cx.p.d(di);
        (d.kind.clone(), d.ty.clone(), d.val.clone())
    };
    let t = dty.clone().unwrap_or_else(|| ty_of(&e.ty));
    if &*dkind == "static" {
        if !f.cx.statics_used.contains(&di) {
            f.cx.statics_used.push(di);
        }
        let gname = format!("@gab_static_{di}");
        if f.cx.global_seen.insert(format!("static{di}")) {
            let lt = f.cx.llty(&t).unwrap_or_else(|_| "i8".into());
            f.cx.globals.push(format!("{gname} = global {lt} zeroinitializer"));
        }
        return Ok((t, gname));
    }
    let slot = temp(f, &t)?;
    if let Some(val) = &dval {
        let v = value(f, val)?;
        store_value(f, &t, &slot, &v.v);
    }
    Ok((t, slot))
}

fn field_place_of_value_pub(f: &mut FnCtx, v: &Val, name: &str, line: i64) -> R<(Ty, String)> {
    super::expr::field_place_of_value(f, v, name, line)
}

fn idx_value(f: &mut FnCtx, e: &Ex, a: &Ex, x: &Ex, ty: &Ty) -> R<Val> {
    let base = value(f, a)?;
    if let K::Rng(op, lo, hi) = &x.k {
        let lov = value(f, lo)?;
        let hiv = value(f, hi)?;
        let (loi, hii) = (as_i64(f, &lov)?, as_i64(f, &hiv)?);
        let (et, ptr, blen) = slice_of(f, &base, e.l)?;
        let end = if &**op == "..<" {
            hii.clone()
        } else {
            f.ins(&format!("add i64 {hii}, 1"))
        };
        if f.cx.opts.check {
            let c1 = f.ins(&format!("icmp sge i64 {loi}, 0"));
            let c2 = f.ins(&format!("icmp sle i64 {loi}, {end}"));
            let c3 = f.ins(&format!("icmp sle i64 {end}, {blen}"));
            let ab = f.ins(&format!("and i1 {c1}, {c2}"));
            let ok = f.ins(&format!("and i1 {ab}, {c3}"));
            f.check_trap(&ok, e.l, "part in bounds");
        }
        let elt = f.cx.llty(&et)?;
        let bt = deref_ty_pub(&base.ty);
        let is_array = matches!(&*plain(&bt), Tk::A(..));
        let start_ptr = if is_array {
            let btlt = f.cx.llty(&bt)?;
            f.ins(&format!("getelementptr {btlt}, ptr {ptr}, i64 0, i64 {loi}"))
        } else {
            f.ins(&format!("getelementptr {elt}, ptr {ptr}, i64 {loi}"))
        };
        let len = f.ins(&format!("sub i64 {end}, {loi}"));
        let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {start_ptr}, 0"));
        let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1"));
        return Ok(Val::new(ty.clone(), s2));
    }
    let iv = value(f, x)?;
    if let Some(fl) = iv.fail.clone() {
        return Ok(Val::new(ty.clone(), zero_of(f, ty)?).with_fail(fl.0, fl.1));
    }
    let idx = as_i64(f, &iv)?;
    check_index(f, &base, &idx, e.l)?;
    let (et, p) = elem_place(f, &base, &idx, e.l)?;
    let lv = load_value(f, &et, &p)?;
    Ok(Val::new(ty.clone(), lv))
}

pub fn deref_ty_pub(t: &Ty) -> Ty {
    let mut x = plain(t);
    while let Tk::R(_, y) = &*x {
        x = plain(y);
    }
    x
}

fn quant_value(f: &mut FnCtx, e: &Ex, ty: &Ty) -> R<Val> {
    // A bounded loop evaluating the body, for clauses.
    let (is_quant, names, range, body) = match &e.k {
        K::Quant(w, ns, r, b) => (*w, ns.clone(), Some(r.clone()), b.clone()),
        K::Sum(n, r, b) => (false, vec![n.clone()], Some(r.clone()), b.clone()),
        _ => unreachable!(),
    };
    let is_sum = matches!(&e.k, K::Sum(..));
    // A sum in a clause is mathematical: its accumulator is i128 there.
    let acc_ty = if is_sum {
        if f.in_clause { Arc::new(Tk::N("i128".into(), vec![], None, None)) } else { ty.clone() }
    } else {
        Arc::new(Tk::N("bool".into(), vec![], None, None))
    };

    // Range bounds.
    let (lo, hi_exclusive) = if let Some(K::Rng(op, a, b)) = range.as_ref().map(|x| &x.k) {
        let lov = value(f, a)?;
        let hiv = value(f, b)?;
        let lo = as_i64(f, &lov)?;
        let hi = if &**op == "..<" {
            as_i64(f, &hiv)?
        } else {
            let h = as_i64(f, &hiv)?;
            f.ins(&format!("add i64 {h}, 1"))
        };
        (Some(lo), Some(hi))
    } else if let Some(r) = &range {
        let v = value(f, r)?;
        let (_, _, len) = slice_of(f, &v, e.l)?;
        (Some("0".into()), Some(len))
    } else {
        (None, None)
    };
    let (lo, hi) = (lo.unwrap_or_else(|| "0".into()), hi_exclusive.unwrap_or_else(|| "0".into()));
    let acc = temp(f, &acc_ty)?;
    if is_sum {
        let acc_lt0 = f.cx.llty(&acc_ty)?;
        f.emit(format!("store {acc_lt0} 0, ptr {acc}"));
    } else {
        f.emit(format!("store i1 {}, ptr {acc}", if is_quant { "true" } else { "false" }));
    }
    let counter = f.alloca(&Arc::new(Tk::N("usize".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 {lo}, ptr {counter}"));
    let head = f.new_bb("quant");
    let body_bb = f.new_bb("quantbody");
    let done = f.new_bb("quantdone");
    f.br(&head);
    f.start_bb(&head);
    let cur = f.ins(&format!("load i64, ptr {counter}"));
    let cont = f.ins(&format!("icmp slt i64 {cur}, {hi}"));
    f.cbr(&cont, &body_bb, &done);
    f.start_bb(&body_bb);
    f.push_scope();
    for n in &names {
        let slot = temp(f, &Arc::new(Tk::N("usize".into(), vec![], None, None)))?;
        f.emit(format!("store i64 {cur}, ptr {slot}"));
        f.bind_var(n, Binding { ty: Arc::new(Tk::N("usize".into(), vec![], None, None)), place: slot });
    }
    let bv = value(f, &body)?;
    f.pop_scope();
    if is_sum {
        let lt = f.cx.llty(&acc_ty)?;
        let bv = super::bin::convert_val(f, bv, &acc_ty, e.l)?;
        let cur_acc = f.ins(&format!("load {lt}, ptr {acc}"));
        let sum = f.ins(&format!("add {lt} {cur_acc}, {}", bv.v));
        f.emit(format!("store {lt} {sum}, ptr {acc}"));
    } else {
        let cur_acc = f.ins(&format!("load i1, ptr {acc}"));
        let combined = if is_quant {
            f.ins(&format!("and i1 {cur_acc}, {}", bv.v))
        } else {
            f.ins(&format!("or i1 {cur_acc}, {}", bv.v))
        };
        f.emit(format!("store i1 {combined}, ptr {acc}"));
    }
    let nxt = f.ins(&format!("add i64 {cur}, 1"));
    f.emit(format!("store i64 {nxt}, ptr {counter}"));
    f.br(&head);
    f.start_bb(&done);
    let r = load_value(f, &acc_ty, &acc)?;
    Ok(Val::new(if is_sum && f.in_clause { acc_ty.clone() } else { ty.clone() }, r))
}

pub fn check_clause(f: &mut FnCtx, e: &Ex, what: &str) -> R<()> {
    if !f.cx.opts.check {
        return Ok(());
    }
    fn has_written(e: &Ex) -> bool {
        match &e.k {
            K::Call(c) => {
                matches!(&c.f.k, K::Id(n) if &**n == "written")
                    || has_written(&c.f)
                    || c.a.iter().any(|x| has_written(&x.1))
                    || c.recv.as_ref().is_some_and(has_written)
            }
            K::Bin(_, a, b) | K::Rng(_, a, b) => has_written(a) || has_written(b),
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => has_written(a),
            K::Arr(v) => v.iter().any(has_written),
            _ => false,
        }
    }
    if has_written(e) {
        f.cx.notes.push(format!("check not translated: written() in {what} at line {}", e.l));
        return Ok(());
    }
    // A clause this emitter cannot evaluate (a generic type in an invariant of a
    // parameterized record, a quantifier over a place it cannot name) is noted and
    // skipped, with the partial emission rolled back, rather than refusing the
    // whole program: --check is a watcher, not a gate.
    let saved_loops = std::mem::take(&mut f.loops);
    let saved_defers = std::mem::take(&mut f.defers);
    let saved = (
        f.lines.len(),
        f.bb,
        f.n,
        f.dead,
        f.cur_bb.clone(),
        f.scopes.clone(),
        f.bind.clone(),
        f.depth,
        f.field_index.clone(),
        f.olds.clone(),
        f.entry_allocas.len(),
        f.pending.clone(),
    );
    let was_clause = f.in_clause;
    f.in_clause = true;
    match value(f, e) {
        Ok(v) => {
            f.loops = saved_loops;
            f.defers = saved_defers;
            f.in_clause = was_clause;
            f.check_trap(&v.v, e.l, what);
            Ok(())
        }
        Err(err) => {
            let (nlines, bb, n, dead, cur_bb, scopes, bind, depth, field_index, olds, nallocas, pending) = saved;
            f.lines.truncate(nlines);
            f.entry_allocas.truncate(nallocas);
            f.bb = bb;
            f.n = n;
            f.dead = dead;
            f.cur_bb = cur_bb;
            f.scopes = scopes;
            f.pending = pending;
            f.bind = bind;
            f.loops = saved_loops;
            f.defers = saved_defers;
            f.depth = depth;
            f.field_index = field_index;
            f.olds = olds;
            f.in_clause = was_clause;
            f.cx.notes.push(format!("check not translated: {err} in {what} at line {}", e.l));
            Ok(())
        }
    }
}

// `field_place_of_value` is private to expr.rs; the wrapper above reaches it through a
// re-export added there. (See `pub use` in expr.rs.)


pub fn agg_elem_count(f: &FnCtx, ty: &Ty) -> Option<(Ty, u64)> {
    let t = plain(ty);
    match &*t {
        Tk::A(n, x) => array_len(&f.cx.p, n).map(|l| (x.clone(), l)),
        Tk::N(n, a, ..) if &**n == "vec" && a.len() >= 2 => {
            const_of(&f.cx.p, &show(&a[1])).map(|l| (a[0].clone(), l as u64))
        }
        Tk::N(n, a, ..) if &**n == "tile" && a.len() >= 3 => {
            let r = const_of(&f.cx.p, &show(&a[1]))?;
            let c = const_of(&f.cx.p, &show(&a[2]))?;
            Some((a[0].clone(), (r * c) as u64))
        }
        Tk::Tup(v) => {
            if v.len() == 1 {
                agg_elem_count(f, &v[0].1)
            } else {
                None
            }
        }
        // Through a type alias (`type Quad = vec[f32, 4]`).
        Tk::N(_, a, ..) => {
            let di = tdecl(&t)?;
            let inner = f.cx.p.d(di).ty.clone()?;
            let mut b: Bind = std::collections::HashMap::new();
            for ((g, _), arg) in f.cx.p.d(di).gens.iter().zip(a.iter()) {
                b.insert(g.to_string(), arg.clone());
            }
            let resolved = subst(&f.cx.p, &inner, &b);
            agg_elem_count(f, &resolved)
        }
        _ => None,
    }
}
