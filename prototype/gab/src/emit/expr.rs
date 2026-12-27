//! Expression values and places.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::val::value;
use super::types::*;
use crate::vc::prog::*;

/// Under `--check`, a load or store of a heap place meets the shadow: reading
/// a byte no store wrote, or touching a freed block, traps. Stack and static
/// places miss the heap range in the runtime and cost one range test each.
pub fn shadow_access(f: &mut FnCtx, t: &Ty, place: &str, write: bool) {
    if !f.cx.opts.check {
        return;
    }
    let Some((sz, _)) = size_align(&f.cx.p, &plain(t), 0) else { return };
    if sz == 0 {
        return;
    }
    let name = if write { "gab_shadow_write" } else { "gab_shadow_check" };
    f.emit(format!("call void @{name}(ptr {place}, i64 {sz})"));
}

/// The stored form of a `stored[V]` wrapper the language brings itself: `be` swaps the
/// bytes, `inverted` flips a bool, `less_one` stores one less. Nothing else is rewritten.
fn stored_adjust(f: &mut FnCtx, t: &Ty, v: String, storing: bool) -> String {
    let t = plain(t);
    let n = ntype(&t).to_string();
    let good = |f: &mut FnCtx, v: String, lt: &str| -> String {
        match lt {
            "i16" | "i32" | "i64" | "i128" => f.ins(&format!("call {lt} @llvm.bswap.{lt}({lt} {v})")),
            _ => v,
        }
    };
    match n.as_str() {
        "be" if !targs(&t).is_empty() => {
            let lt = f.cx.llty(&plain(&targs(&t)[0])).unwrap_or_default();
            good(f, v, &lt)
        }
        "inverted" => f.ins(&format!("xor i1 {v}, true")),
        "less_one" if !targs(&t).is_empty() => {
            let lt = f.cx.llty(&plain(&targs(&t)[0])).unwrap_or_else(|_| "i64".into());
            let (op, rhs) = if storing { ("sub", "1") } else { ("add", "1") };
            f.ins(&format!("{op} {lt} {v}, {rhs}"))
        }
        _ => v,
    }
}

pub fn load_value(f: &mut FnCtx, t: &Ty, place: &str) -> R<String> {
    let orig = t.clone();
    let t = plain(t);
    // A function value travels as the {ptr, ptr} pair itself, never as storage.
    let fn_pair = f.cx.llty(&t).map_or(false, |l| l == "{ ptr, ptr }") || declared_fn_ty(&f.cx.p, &t);
    if (is_storage(&t) || lock_kind(&t).is_some() || atomic_inner(&t).is_some()) && !fn_pair {
        return Ok(place.to_string());
    }
    shadow_access(f, &t, place, false);
    let lt = f.cx.llty(&t)?;
    // Plant skip-load: the load is skipped and a fresh zeroed temporary
    // is read instead of the place (a wrong variant of eliding a load
    // whose value is thought known). Every field read then reads 0.
    if super::cx::gab_plant("skip-load") {
        let slot = temp(f, &t)?;
        let v = f.ins(&format!("load {lt}, ptr {slot}"));
        return Ok(stored_adjust(f, &orig, v, false));
    }
    let meta = f.access_meta(place, true);
    let v = f.ins(&format!("load {lt}, ptr {place}{meta}"));
    f.track_derived(place, &v.clone());
    Ok(stored_adjust(f, &orig, v, false))
}

pub fn store_value(f: &mut FnCtx, t: &Ty, place: &str, v: &str) {
    let orig = t.clone();
    let t = plain(t);
    let fn_pair = f.cx.llty(&t).map_or(false, |l| l == "{ ptr, ptr }") || declared_fn_ty(&f.cx.p, &t);
    if (is_storage(&t) || lock_kind(&t).is_some() || atomic_inner(&t).is_some()) && !fn_pair {
        f.copy_mem(&t, place, v);
        return;
    }
    if f.inv_places.contains(v) {
        f.inv_places.insert(place.to_string());
    }
    if let Some(sd) = f.mut_places.get(v).copied() {
        f.mut_places.insert(place.to_string(), sd);
    }
    if let Some(sd) = f.inv_scopes.get(v).copied() {
        f.inv_scopes.insert(place.to_string(), sd);
    }
    shadow_access(f, &t, place, true);
    if let Ok(lt) = f.cx.llty(&t) {
        let v = stored_adjust(f, &orig, v.to_string(), true);
        let meta = f.access_meta(place, false);
        f.emit(format!("store {lt} {v}, ptr {place}{meta}"));
    }
}

/// A temporary holding a value of this type; returns its place. Always
/// zeroed: a temporary is read as a whole in places where not every byte
/// was written (padding of a record, the unwritten arm of a variant,
/// bytes of an array nobody filled, a buffer a runtime function reads
/// past the bytes its caller stored), and the checker refusing a read
/// before a write on a named place says nothing about those bytes.
pub fn temp(f: &mut FnCtx, t: &Ty) -> R<String> {
    f.alloca(t, false)
}

/// A temporary whose bytes the caller writes before any read (an `uninit`
/// let, a wide constructor's target place): hoisted like `temp`, not zeroed.
pub fn temp_uninit(f: &mut FnCtx, t: &Ty) -> R<String> {
    f.alloca_uninit(t, false)
}

/// The storage of a value of an aggregate type, from its value (already a pointer) or place expr.
pub fn as_place_of_value(f: &mut FnCtx, v: &Val) -> String {
    v.v.clone()
}

fn deref_ty(t: &Ty) -> Ty {
    let mut x = plain(t);
    while let Tk::R(_, y) = &*x {
        x = plain(y);
    }
    x
}

/// The element type and length value of a slice-like expression value.
pub fn slice_of(f: &mut FnCtx, v: &Val, line: i64) -> R<(Ty, String, String)> {
    // Returns (element type, data pointer register, length register).
    let t = plain(&v.ty);
    if let Tk::R(_, x) = &*t {
        if let Tk::R(_, y) = &*plain(x) {
            // A double borrow of a slice-like value travels as a pointer to a
            // slot holding the slice; load it once here. A single borrow
            // travels as the slice value itself and must not be loaded again
            // (that was the `load %gab.slice, ptr %v` through a slice value).
            if is_slice_like(&plain(y)) {
                let loaded = f.ins(&format!("load %gab.slice, ptr {}{}", v.v, f.access_meta(&v.v.clone(), true)));
                f.track_derived(&v.v.clone(), &loaded.clone());
                return slice_of(f, &Val::new(plain(y), loaded), line);
            }
        }
    }
    match &*t {
        Tk::S(x) => {
            let p = f.ins(&format!("extractvalue %gab.slice {}, 0", v.v));
            let n = f.ins(&format!("extractvalue %gab.slice {}, 1", v.v));
            f.track_derived(&v.v.clone(), &p.clone());
            Ok((x.clone(), p, n))
        }
        Tk::R(_, x) => {
            let inner = plain(x);
            slice_of(f, &Val::new(inner.clone(), v.v.clone()), line)
        }
        Tk::A(n, x) => {
            let len = array_len(&f.cx.p, n).ok_or_else(|| notr(&format!("array length {n} in {}", show(&v.ty)), line))?;
            Ok((x.clone(), v.v.clone(), len.to_string()))
        }
        Tk::N(..) if ntype(&t) == "batch_of" => {
            // `batch_of.finish` yields the drain of the batch; the simulated
            // batch holds nothing, so the drain is empty.
            let et = targs(&t).get(1).cloned().unwrap_or_else(|| Arc::new(Tk::Any));
            Ok((et, "null".into(), "0".into()))
        }
        Tk::N(..) if ntype(&t) == "drain" => {
            let et = targs(&t).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
            let p = f.ins(&format!("extractvalue %gab.slice {}, 0", v.v));
            let n = f.ins(&format!("extractvalue %gab.slice {}, 1", v.v));
            Ok((et, p, n))
        }
        Tk::N(..) if held(&t).is_some() => {
            let (inner, _) = held(&t).unwrap();
            if ntype(&plain(&inner)) == "unwritten" {
                let et = targs(&plain(&inner)).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                let p = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 0", v.v));
                let n = f.ins(&format!("extractvalue {{ ptr, i64, i64 }} {}, 2", v.v));
                return Ok((et, p, n));
            }
            if is_pages(&inner) {
                let p = f.ins(&format!("extractvalue %gab.slice {}, 0", v.v));
                let n = f.ins(&format!("extractvalue %gab.slice {}, 1", v.v));
                return Ok((Arc::new(Tk::N("u8".into(), vec![], None, None)), p, n));
            }
            // A non-fat lent of an array travels as {ptr}; the array behind it is that pointer.
            if f.cx.llty(&t).map_or(false, |l| l == "{ ptr }") {
                let p = f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v));
                return slice_of(f, &Val::new(inner, p), line);
            }
            slice_of(f, &Val::new(inner, v.v.clone()), line)
        }
        Tk::N(..) if ntype(&t) == "pages" => {
            let p = f.ins(&format!("extractvalue %gab.slice {}, 0", v.v));
            let n = f.ins(&format!("extractvalue %gab.slice {}, 1", v.v));
            Ok((Arc::new(Tk::N("u8".into(), vec![], None, None)), p, n))
        }
        Tk::N(..) if ntype(&t) == "group_memory" => {
            let a = targs(&t);
            let len = const_of(&f.cx.p, &show(&a[1])).ok_or_else(|| notr("group memory", line))?;
            Ok((a[0].clone(), v.v.clone(), len.to_string()))
        }
        Tk::N(..) if ntype(&t) == "exposed" && !targs(&t).is_empty() => {
            slice_of(f, &Val::new(targs(&t)[0].clone(), v.v.clone()), line)
        }
        Tk::N(..) if ntype(&t) == "secret" && !targs(&t).is_empty() => {
            slice_of(f, &Val::new(targs(&t)[0].clone(), v.v.clone()), line)
        }
        Tk::N(..) if ntype(&t) == "vec" => {
            let a = targs(&t);
            let len = const_of(&f.cx.p, &show(&a[1])).ok_or_else(|| notr("vec", line))?;
            Ok((a[0].clone(), v.v.clone(), len.to_string()))
        }
        _ => Err(notr(&format!("slice of {}", show(&t)), line)),
    }
}

pub fn len_of_place(f: &mut FnCtx, t: &Ty, place: &str, line: i64) -> R<String> {
    let v = Val::new(t.clone(), place.to_string());
    let (_, _, n) = slice_of(f, &v, line)?;
    Ok(n)
}

/// The field place of a record value whose storage pointer (or borrow) is `base_v`.
pub fn field_place_of(f: &mut FnCtx, base_ty: &Ty, base_place: &str, name: &str) -> R<String> {
    let bt = deref_ty(base_ty);
    let fields = field_types(&f.cx.p, &bt).ok_or_else(|| notr(&format!("fields of {}", show(&bt)), 0))?;
    let mut idx = fields.iter().position(|x| x.0 == name).ok_or_else(|| notr(&format!("field {name}"), 0))?;
    if let Some(di) = tdecl(&bt) {
        if &*f.cx.p.d(di).kind == "layout" {
            idx = f.cx.layout_index(di, idx);
        }
    }
    let lt = f.cx.llty(&bt)?;
    // `base_place` may be a borrow place (holding a pointer) or the storage itself.
    let ptr = if matches!(&*plain(base_ty), Tk::R(..)) {
        let lt2 = f.cx.llty(base_ty)?;
        f.ins(&format!("load {lt2}, ptr {base_place}"))
    } else if held(base_ty).is_some() {
        let v = load_value(f, base_ty, base_place)?;
        f.ins(&format!("extractvalue {{ ptr }} {}, 0", v))
    } else {
        base_place.to_string()
    };
    f.track_derived(base_place, &ptr);
    let p = f.ins(&format!("getelementptr {lt}, ptr {ptr}, i64 0, i32 {idx}"));
    f.track_derived(&ptr, &p);
    Ok(p)
}

pub fn field_place_of_value(f: &mut FnCtx, v: &Val, name: &str, line: i64) -> R<(Ty, String)> {
    let stripped = deref_ty(&v.ty);
    let bt = match held(&stripped) {
        Some((inner, _)) => super::val::deref_ty_pub(&plain(&inner)),
        None => stripped,
    };
    if std::env::var("GAB_DEBUG").is_ok() && has_g(&bt) {
        eprintln!("generic field base {} for .{name} ty={}", show(&bt), show(&v.ty));
    }
    if let Tk::Tup(fs) = &*bt {
        let idx = fs.iter().position(|x| &*x.0 == name).ok_or_else(|| notr(&format!("field {name} of a tuple"), line))?;
        let fty = fs[idx].1.clone();
        let lt = f.cx.llty(&bt)?;
        let p = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i32 {idx}", v.v));
        f.track_derived(&v.v.clone(), &p.clone());
        return Ok((fty, p));
    }
    let bt = {
        let mut b = bt.clone();
        while let Some((inner, _)) = held(&b) {
            b = plain(&inner);
        }
        // Wrapper types stand for their inner type (`exposed[Sector]` from
        // an `as_layout` stands for the layout itself).
        if matches!(ntype(&plain(&b)), "exposed" | "platform" | "secret" | "le" | "be") {
            if let Some(inner) = targs(&plain(&b)).first().cloned() {
                b = plain(&inner).clone();
            }
        }
        b
    };
    let fields = field_types(&f.cx.p, &bt).ok_or_else(|| notr(&format!("field {name} of {}", show(&bt)), line))?;
    let mut idx = fields.iter().position(|x| x.0 == name).ok_or_else(|| notr(&format!("field {name}"), line))?;
    let mut fty = fields[idx].1.clone();
    if name == "arguments" && ntype(&bt) == "NotStarted" {
        if let Some(tup) = super::types::started_arguments_ty(&f.cx.p, &bt) {
            fty = tup;
        }
    }
    let raw_idx = idx;
    if let Some(di) = tdecl(&bt) {
        if &*f.cx.p.d(di).kind == "layout" {
            idx = f.cx.layout_index(di, idx);
        }
    }
    let base_ptr = if is_pages(&v.ty) {
        return Err(notr("field of pages", line));
    } else {
        let mut base_ptr = v.v.clone();
        let mut cur_ty = plain(&v.ty);
        let mut is_reg = !matches!(&*cur_ty, Tk::R(..)) && held(&cur_ty).is_some();
        loop {
            if let Tk::R(_, x) = &*cur_ty.clone() {
                let inner = plain(x);
                if held(&cur_ty).is_none() && held(&inner).is_none() && !matches!(&*plain(&v.ty), Tk::R(..)) {
                    break;
                }
                if is_reg {
                    base_ptr = f.ins(&format!("extractvalue {{ ptr }} {base_ptr}, 0"));
                    is_reg = false;
                }
                cur_ty = inner;
                continue;
            }
            match held(&cur_ty) {
                Some((inner, _)) => {
                    if is_reg {
                        base_ptr = f.ins(&format!("extractvalue {{ ptr }} {base_ptr}, 0"));
                    } else {
                        let loaded = f.ins(&format!("load {{ ptr }}, ptr {base_ptr}"));
                        base_ptr = f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0"));
                    }
                    is_reg = false;
                    cur_ty = plain(&inner);
                }
                None => break,
            }
        }
        base_ptr
    };
    // An owner in a block (`own[T, .block]`) holds T behind the 32-byte block
    // header, where block.make put it.
    let base_ptr = {
        let t0 = deref_ty(&plain(&v.ty));
        let in_block = ntype(&t0) == "own" && targs(&t0).get(1).map_or(false, |a| show(&plain(a)) == ".block");
        if in_block {
            f.ins(&format!("getelementptr i8, ptr {base_ptr}, i64 32"))
        } else {
            base_ptr
        }
    };
    // A byte-exact layout: the field stands at its written offset (by raw field position).
    if let Some(offsets) = layout_offsets(&f.cx.p, &bt) {
        let p = f.ins(&format!("getelementptr i8, ptr {base_ptr}, i64 {}", offsets[raw_idx]));
        f.track_derived(&v.v.clone(), &base_ptr.clone());
        f.track_derived(&base_ptr.clone(), &p.clone());
        return Ok((fty, p));
    }
    let lt = f.cx.llty(&bt)?;
    let p = f.ins(&format!("getelementptr {lt}, ptr {base_ptr}, i64 0, i32 {idx}"));
    f.track_derived(&v.v.clone(), &base_ptr.clone());
    f.track_derived(&base_ptr.clone(), &p.clone());
    Ok((fty, p))
}

pub fn elem_place(f: &mut FnCtx, base: &Val, idxv: &str, line: i64) -> R<(Ty, String)> {
    let (et, ptr, _len) = slice_of(f, base, line)?;
    // For an array the pointer is to the array; for a slice it is to the first element.
    let bt = deref_ty(&base.ty);
    let is_array_place = matches!(&*plain(&bt), Tk::A(..))
        || (matches!(&*plain(&bt), Tk::N(..)) && matches!(ntype(&bt), "group_memory" | "vec"));
    // In checked mode the checker has decided every index in bounds before
    // emission, so the pointer arithmetic may promise it; unchecked, an
    // index can leave the object and inbounds would be poison.
    let ib = if f.cx.opts.unchecked { "" } else { " inbounds" };
    let p = if is_array_place {
        let lt = f.cx.llty(&bt)?;
        f.ins(&format!("getelementptr{ib} {lt}, ptr {ptr}, i64 0, i64 {idxv}"))
    } else {
        let elt = f.cx.llty(&et)?;
        f.ins(&format!("getelementptr{ib} {elt}, ptr {ptr}, i64 {idxv}"))
    };
    f.track_derived(&ptr.clone(), &p.clone());
    Ok((et, p))
}

pub fn place(f: &mut FnCtx, e: &Ex) -> R<(Ty, String)> {
    match &e.k {
        K::Id(n) => {
            super::call::materialize(f, n)?;
            if let Some(b) = f.lookup(n) {
                return Ok((b.ty.clone(), b.place));
            }
            if let Some(r) = const_value(f, n, e.l) {
                return r;
            }
            // A declared device stands in a slot holding its simulated cells.
            {
                let dt = ty_of(&e.ty);
                if ntype(&plain(&dt)) == "device" {
                    if let Some(Ent::D(di)) = f.cx.p.find(f.decl_module(), n) {
                        let v = super::val::declared_device_value(f, di, &dt)?;
                        let slot = temp(f, &dt)?;
                        store_value(f, &dt, &slot, &v.v);
                        return Ok((dt, slot));
                    }
                }
            }
            if matches!(&**n, "lane" | "group" | "grid" | "subgroup") {
                let vals = lane_values(f, n);
                return Ok(vals);
            }
            Err(notr(&format!("place of {n}"), e.l))
        }
        K::Fld(a, name) => {
            let v = value(f, a)?;
            // A record field named len or count is a place like any other; the
            // pseudo-fields only refuse where no such field stands.
            let has_field = field_types(&f.cx.p, &deref_ty(&v.ty)).map_or(false, |fs| fs.iter().any(|x| &x.0 == &**name));
            if !has_field && matches!(&**name, "len" | "count") {
                return Err(notr("place of len", e.l));
            }
            field_place_of_value(f, &v, name, e.l)
        }
        K::Idx(a, x) => {
            let base = value(f, a)?;
            if let K::Rng(_, lo, hi) = &x.k {
                let _ = (lo, hi);
                return Err(notr("place of a part", e.l));
            }
            let iv = value(f, x)?;
            let idx = as_i64(f, &iv)?;
            check_index(f, &base, &idx, e.l)?;
            elem_place(f, &base, &idx, e.l)
        }
        K::Un(o, a) if &**o == "*" => {
            let v = value(f, a)?;
            deref_place(f, &v, e.l)
        }
        K::Idxn(a, idxs) => {
            let base = value(f, a)?;
            // A tile element place `t[i, j] = v`: the [0, i, j] cell of the
            // tile slot (reads in val.rs address it the same way).
            {
                let bt = super::val::deref_ty_pub(&plain(&base.ty));
                if ntype(&bt) == "tile" && idxs.len() == 2 && idxs.iter().all(|x| !matches!(&x.k, K::Rng(..))) {
                    let (elem, _r, _c) = super::ops::tile_dims_of(f, &base.ty)?;
                    let i0v = value(f, &idxs[0])?;
                    let i0 = as_i64(f, &i0v)?;
                    let i1v = value(f, &idxs[1])?;
                    let i1 = as_i64(f, &i1v)?;
                    let cell = super::ops::tile_cell(f, &base.v, &base.ty, &i0, &i1)?;
                    return Ok((elem, cell));
                }
            }
            let (et, data, _exts, strides, _rank) = view_parts(f, &base, e.l)?;
            let mut flat_regs: Vec<String> = vec![];
            for ix in idxs {
                if matches!(&ix.k, K::Rng(..)) {
                    return Err(notr("place of a view part", e.l));
                }
                let iv = value(f, ix)?;
                flat_regs.push(as_i64(f, &iv)?);
            }
            let flat = view_flat(f, &strides, &flat_regs);
            let elt = f.cx.llty(&et)?;
            let p = f.ins(&format!("getelementptr {elt}, ptr {data}, i64 {flat}"));
            Ok((et, p))
        }
        K::Gen(a, _) => place(f, a),
        K::Lend(a, _, _) => place(f, a),
        K::Call(_) => {
            let v = value(f, e)?;
            if matches!(&*plain(&v.ty), Tk::R(..)) {
                deref_place(f, &v, e.l)
            } else {
                Err(notr("place of a value", e.l))
            }
        }
        _ => Err(notr("place", e.l)),
    }
}

pub fn deref_place(f: &mut FnCtx, v: &Val, line: i64) -> R<(Ty, String)> {
    let t = plain(&v.ty);
    match &*t {
        Tk::R(_, x) => {
            let inner = plain(x);
            if is_slice_like(&inner) {
                let slot = temp(f, &inner)?;
                f.emit(format!("store %gab.slice {}, ptr {slot}", v.v));
                Ok((inner.clone(), slot))
            } else {
                Ok((inner.clone(), v.v.clone()))
            }
        }
        Tk::N(..) if held(&t).is_some() => {
            let (inner, fat) = held(&t).unwrap();
            if fat {
                let slot = temp(f, &inner)?;
                f.emit(format!("store %gab.slice {}, ptr {slot}", v.v));
                Ok((inner, slot))
            } else {
                let p = f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v));
                Ok((inner, p))
            }
        }
        _ => Ok((v.ty.clone(), v.v.clone())),
    }
}

pub fn as_i64(f: &mut FnCtx, v: &Val) -> R<String> {
    let t = plain(&v.ty);
    let lt = f.cx.llty(&t)?;
    if lt == "i64" {
        return Ok(v.v.clone());
    }
    if lt == "i1" {
        return Ok(f.ins(&format!("zext i1 {} to i64", v.v)));
    }
    if let Tk::N(n, ..) = &*t {
        if is_int(n) {
            if width(n) > 64 {
                return Ok(f.ins(&format!("trunc {lt} {} to i64", v.v)));
            }
            let ext = if n.starts_with('i') || &**n == "isize" { "sext" } else { "zext" };
            return Ok(f.ins(&format!("{ext} {lt} {} to i64", v.v)));
        }
    }
    Err(notr(&format!("integer {}", show(&t)), 0))
}

pub fn check_index(f: &mut FnCtx, base: &Val, idx: &str, line: i64) -> R<()> {
    if !f.cx.opts.check {
        return Ok(());
    }
    let (_, _, len) = slice_of(f, base, line)?;
    let ge = f.ins(&format!("icmp sge i64 {idx}, 0"));
    let lt = f.ins(&format!("icmp slt i64 {idx}, {len}"));
    let ok = f.ins(&format!("and i1 {ge}, {lt}"));
    f.check_trap(&ok, line, "index in bounds");
    Ok(())
}

pub fn lane_values(f: &mut FnCtx, n: &str) -> (Ty, String) {
    let (place, tname) = match n {
        "lane" => (f.lane_place.clone(), "lane_id"),
        "group" => (f.group_place.clone(), "group_id"),
        "grid" => (f.grid_place.clone(), "grid_id"),
        _ => (f.subgroup_place.clone(), "subgroup_id"),
    };
    let t = Arc::new(Tk::N(tname.into(), vec![], None, None));
    match place {
        Some(p) => (t, p),
        None => {
            super::func::ensure_kernel_globals(f.cx);
            let p = f.alloca(&t, false).unwrap_or_else(|_| "%null".into());
            (t, p)
        }
    }
}

/// The LLVM constant text of a literal array value, or None when the value
/// is not built from literals alone. Elements carry their types, as LLVM
/// array constants require.
fn const_array_text(f: &mut FnCtx, t: &Ty, val: &Ex) -> Option<String> {
    let t = plain(t);
    let Tk::A(len, elem) = &*t else { return None };
    let n = array_len(&f.cx.p, len)?;
    if n == 0 || n > 1_000_000 {
        return None;
    }
    let parts: Vec<String> = match &val.k {
        K::Arr(v) => {
            if v.len() as u64 != n {
                return None;
            }
            v.iter().map(|e| const_elem_text(f, elem, e)).collect::<Option<Vec<_>>>()?
        }
        K::Rep(e, count) => {
            let K::Lit(kind, s, _) = &count.k else { return None };
            if &**kind != "INT" || s.replace('_', "").parse::<u64>().ok()? != n {
                return None;
            }
            let one = const_elem_text(f, elem, e)?;
            (0..n).map(|_| one.clone()).collect()
        }
        _ => return None,
    };
    let mut parts = parts;
    // The planted wrong variant of the constant-table shortcut
    // (GAB_PLANT=const-table): the table stands, with its entries turned.
    if parts.len() > 1 && gab_plant("const-table") {
        parts.rotate_left(1);
    }
    Some(format!("[{}]", parts.join(", ")))
}

/// One typed literal element of a constant array: a scalar literal, or a
/// nested literal array. Anything todays readers would compute stays None.
fn const_elem_text(f: &mut FnCtx, t: &Ty, e: &Ex) -> Option<String> {
    let t = plain(t);
    if matches!(&*t, Tk::A(..)) {
        let lt = f.cx.llty(&t).ok()?;
        return Some(format!("{lt} {}", const_array_text(f, &t, e)?));
    }
    if matches!(&*t, Tk::R(..)) || tdecl(&t).is_some_and(|di| matches!(&*f.cx.p.d(di).kind, "record" | "layout")) {
        let lt = f.cx.llty(&t).ok()?;
        return Some(format!("{lt} {}", const_record_text(f, &t, e)?));
    }
    let lt = f.cx.llty(&t).ok()?;
    let negated = |s: &str, w: u64| -> String {
        let mask: u128 = if w >= 128 { u128::MAX } else { (1u128 << w) - 1 };
        let v: u128 = s.replace('_', "").parse().unwrap_or(0);
        ((0u128.wrapping_sub(v)) & mask).to_string()
    };
    match &e.k {
        K::Lit(kind, s, _) if &**kind == "INT" || &**kind == "CHAR" => {
            let w = int_of(&Some(t.clone())).map(|x| width(&x) as u64).unwrap_or(64);
            if !lt.starts_with('i') {
                return None;
            }
            Some(format!("{lt} {}", super::val::int_bits(s, w)))
        }
        K::Un(op, inner) if &**op == "-" => {
            let K::Lit(kind, s, _) = &inner.k else { return None };
            if &**kind != "INT" && &**kind != "CHAR" {
                return None;
            }
            let w = int_of(&Some(t.clone())).map(|x| width(&x) as u64).unwrap_or(64);
            if !lt.starts_with('i') {
                return None;
            }
            Some(format!("{lt} {}", negated(s, w)))
        }
        K::Lit(kind, s, _) if &**kind == "FLOAT" => {
            let v: f64 = s.replace('_', "").parse().ok()?;
            match lt.as_str() {
                "float" => Some(format!("float bitcast (i32 {} to float)", (v as f32).to_bits())),
                "double" => Some(format!("double bitcast (i64 {} to double)", v.to_bits() as i64)),
                _ => None,
            }
        }
        K::Lit(kind, s, _) if matches!(&**kind, "true" | "false" | "bool") => {
            if lt == "i1" {
                Some(format!("i1 {}", if &**s == "true" { "true" } else { "false" }))
            } else {
                None
            }
        }
        K::Id(n) => {
            // A function standing by its name: the code pointer of its
            // instance is itself a constant (the fn_value shape in call.rs,
            // without building the pair at run time for a bare fn type).
            let module = f.cx.p.d(f.info.decl).m;
            let Ent::D(di) = f.cx.p.find(module, n)? else { return None };
            if &*f.cx.p.d(di).kind != "fn" {
                return None;
            }
            let mut bind: Bind = Bind::new();
            if let Some(tdi) = tdecl(&t) {
                for ((g, _), a) in f.cx.p.d(di).gens.iter().zip(targs(&t).iter()) {
                    bind.insert(g.to_string(), f.subst(a));
                }
                let _ = tdi;
            }
            let inst = f.cx.instance_env(di, &bind, &Arc::new(Tk::Tup(vec![])), None);
            if inst == usize::MAX {
                return None;
            }
            let name = f.cx.fns[inst].name.clone();
            if declared_fn_ty(&f.cx.p, &t) {
                Some(format!("ptr @{name}"))
            } else if lt == "{ ptr, ptr }" {
                Some(format!("{{ ptr, ptr }} {{ ptr @{name}, ptr null }}"))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// The LLVM constant text of a record literal built from constant fields
/// alone, or None when it is not built from such fields. A field the literal
/// leaves to its default keeps the run-time path, and so does a layout: its
/// place is bytes at declared offsets in a declared byte order.
fn const_record_text(f: &mut FnCtx, t: &Ty, val: &Ex) -> Option<String> {
    let t = plain(t);
    let K::Call(c) = &val.k else { return None };
    let ctor = c.ctor?;
    if &*f.cx.p.d(ctor).kind != "record" {
        return None;
    }
    let fields = field_types(&f.cx.p, &t)?;
    let names: Vec<String> = fields.iter().map(|x| x.0.clone()).collect();
    let args = super::call::field_args(c, &names);
    let mut parts: Vec<String> = Vec::new();
    for (i, fty) in fields.iter().map(|x| x.1.clone()).enumerate() {
        parts.push(const_elem_text(f, &fty, args[i]?)?);
    }
    Some(format!("{{{}}}", parts.join(", ")))
}

/// The full typed LLVM constant text of an array or record literal built
/// from constants alone (the general rule of speed13 point 4, beside the
/// declared-const path in `const_value`).
pub fn const_literal_text(f: &mut FnCtx, t: &Ty, val: &Ex) -> Option<String> {
    let t = plain(t);
    let lt = f.cx.llty(&t).ok()?;
    if matches!(&*t, Tk::A(..)) {
        return Some(format!("{lt} {}", const_array_text(f, &t, val)?));
    }
    const_elem_text(f, &t, val)
}

pub fn const_value(f: &mut FnCtx, n: &str, line: i64) -> Option<R<(Ty, String)>> {
    let m = f.info.decl;
    let module = f.cx.p.d(m).m;
    let ent = f.cx.p.find(module, n)?;
    let Ent::D(di) = ent else { return None };
    let d = f.cx.p.d(di);
    if &*d.kind == "const" {
        let val = d.val.clone()?;
        let t = d.ty.clone().unwrap_or_else(|| ty_of(&val.ty));
        // A literal array constant stands as one read-only global, not a
        // fresh stack copy stored at every reference: a table read inside a
        // loop (the SHA-256 round constants) otherwise re-stores every
        // element on every pass. Only literal elements are folded this way;
        // anything else keeps the evaluated-temporary path below.
        if !f.cx.is_ptx() {
            if let Some(text) = const_array_text(f, &t, &val) {
                let gname = format!("@gab_const_{di}");
                if f.cx.global_seen.insert(format!("const{di}")) {
                    let lt = f.cx.llty(&t).unwrap_or_else(|_| "i8".into());
                    f.cx.globals.push(format!("{gname} = private unnamed_addr constant {lt} {text}"));
                }
                return Some(Ok((t, gname)));
            }
        }
        return Some((|| {
            let slot = temp(f, &t)?;
            let v = value(f, &val)?;
            // A clause evaluates a constant's body mathematically (i128); the
            // constant's own place holds its declared type.
            let v = super::bin::convert_val(f, v, &t, line)?;
            store_value(f, &t, &slot, &v.v);
            Ok((t, slot))
        })());
    }
    if &*d.kind == "static" {
        let t = d.ty.clone()?;
        if !f.cx.statics_used.contains(&di) {
            f.cx.statics_used.push(di);
        }
        let gname = format!("@gab_static_{di}");
        if f.cx.global_seen.insert(format!("static{di}")) {
            let lt = f.cx.llty(&t).unwrap_or_else(|_| "i8".into());
            f.cx.globals.push(format!("{gname} = global {lt} zeroinitializer"));
        }
        return Some(Ok((t, gname)));
    }
    if &*d.kind == "declare" {
        // A declared value of the environment (a platform board, a channel,
        // a question): a zeroed global of its type, as a static without an
        // initializer. A declared function stands as a value by its name
        // instead (the fn branch of the caller).
        let t = d.ty.clone()?;
        if ntype(&plain(&t)) == "fn" {
            return None;
        }
        let g = declare_global(f, di, &t);
        return Some(Ok((t, g)));
    }
    let _ = line;
    None
}

/// The global standing for a declared value of the environment, created
/// once as a zeroed global of its type (a platform type by its inner type).
pub fn declare_global(f: &mut FnCtx, di: usize, t: &Ty) -> String {
    let gname = format!("@gab_static_{di}");
    if f.cx.global_seen.insert(format!("static{di}")) {
        let pt = plain(t);
        let inner = if ntype(&pt) == "platform" {
            targs(&pt).first().cloned().unwrap_or_else(|| t.clone())
        } else {
            t.clone()
        };
        let lt = f.cx.llty(&inner).unwrap_or_else(|_| "i8".into());
        f.cx.globals.push(format!("{gname} = global {lt} zeroinitializer"));
    }
    gname
}

pub fn const_eval_temp(f: &mut FnCtx, e: &Ex) -> R<Val> {
    value(f, e)
}

/// The parts of a view value: element type, data pointer, extent registers, rank.
pub fn view_parts(f: &mut FnCtx, v: &Val, line: i64) -> R<(Ty, String, Vec<String>, Vec<String>, usize)> {
    let t = plain(&v.ty);
    let bt = match held(&deref_ty(&t)) {

        Some((inner, _)) => plain(&inner),
        None => deref_ty(&t),
    };
    if ntype(&bt) != "view" {
        return Err(notr("view parts", line));
    }
    let a = targs(&bt);
    let et = a.first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
    let rank = a.get(1).and_then(|x| const_of(&f.cx.p, &show(x))).unwrap_or(0) as usize;
    let lt = f.cx.llty(&bt)?;
    let base = if held(&t).is_some() {
        f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v))

    } else {
        v.v.clone()
    };
    let pp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 0"));
    let data = f.ins(&format!("load ptr, ptr {pp}"));
    let ep = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 1"));
    let mut exts = vec![];
    for i in 0..rank {
        let xi = f.ins(&format!("getelementptr [{} x i64], ptr {ep}, i64 0, i64 {i}", rank));
        exts.push(f.ins(&format!("load i64, ptr {xi}")));
    }
    let sp = f.ins(&format!("getelementptr {lt}, ptr {base}, i64 0, i32 2"));
    let mut strides = vec![];
    for i in 0..rank {
        let xi = f.ins(&format!("getelementptr [{} x i64], ptr {sp}, i64 0, i64 {i}", rank));
        strides.push(f.ins(&format!("load i64, ptr {xi}")));
    }
    Ok((et, data, exts, strides, rank))
}

/// Row-major strides for a contiguous view over `exts`: stride[k] is the
/// product of the extents behind k.
pub fn suffix_strides(f: &mut FnCtx, exts: &[String]) -> Vec<String> {
    let mut out = vec!["1".to_string(); exts.len()];
    let mut s = "1".to_string();
    for i in (0..exts.len()).rev() {
        out[i] = s.clone();
        s = f.ins(&format!("mul i64 {s}, {}", exts[i]));
    }
    out
}

/// The flat element offset of `idxs` at the given `strides`: the sum of
/// index times stride. (For a contiguous view the strides are the suffix
/// products of its extents, which is Horner over the extents.)
pub fn view_flat(f: &mut FnCtx, strides: &[String], idxs: &[String]) -> String {
    let mut acc = "0".to_string();
    for (i, ix) in idxs.iter().enumerate() {
        let st = strides.get(i).cloned().unwrap_or_else(|| "1".into());
        if st == "1" {
            acc = f.ins(&format!("add i64 {acc}, {ix}"));
        } else {
            let m = f.ins(&format!("mul i64 {ix}, {st}"));
            acc = f.ins(&format!("add i64 {acc}, {m}"));
        }
    }
    acc
}
