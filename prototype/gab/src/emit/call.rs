//! Calls: constructors, direct and indirect calls, dyn, derived operations, runtime operations.
use std::sync::Arc;
use super::types::Bind;
use super::bin::*;
use super::cx::*;
use super::func::param_by_ptr;
use super::expr::*;
use super::types::*;
use super::val::*;
use crate::vc::prog::*;
use crate::vc::prog::has_g as has_gen;

pub fn call_value(f: &mut FnCtx, e: &Ex, ty: &Ty) -> R<Val> {
    let K::Call(c) = &e.k else { return Err(notr("call", e.l)) };
    // `old(e)` in a clause.
    if let K::Id(n) = &c.f.k {
        if &**n == "old" {
            if let Some(a) = c.a.first() {
                let key = (Arc::as_ptr(&a.1) as usize).to_string();
                if let Some((t, slot)) = f.olds.get(&key).cloned() {
                    if !slot.is_empty() {
                        let v = load_value(f, &t, &slot)?;
                        return Ok(Val::new(ty.clone(), v));
                    }
                }
            }
            return Err(notr("old outside a clause entry", e.l));
        }
    }
    if let Some(drv) = &c.drv {
        match &**drv {
            "start" => return super::ops::start_worker(f, e, c, ty),
            "run" => return super::ops::run_kernel(f, e, c, ty),
            "spawn" => return super::ops::start_worker(f, e, c, ty),
            "prepare" => return Ok(super::ops::prepare_op(f, e, c, ty)?),
            _ => {
                if let Some(r) = super::ops::derived_op(f, e, c, ty, drv)? {
                    return Ok(r);
                }
            }
        }
    }
    if let Some(di) = c.ctor {
        return construct(f, e, c, di, ty, None);
    }
    // A case constructor `.some(x)` / `Type.case(x)` written as a call.
    if let Some(v) = try_case_ctor(f, e, c, ty, None)? {
        return Ok(v);
    }
    // A named function, a method, or a local function value.
    match resolve_call(f, e, c) {
        Ok(CallTarget::Direct(di, bind)) => direct_call(f, e, c, di, &bind, ty),
        Ok(CallTarget::Dyn(di, bind)) => dyn_call(f, e, c, di, &bind, ty),
        Ok(CallTarget::Value) => indirect_call(f, e, c, ty),
        Ok(CallTarget::Runtime(di)) => super::ops::runtime_op(f, e, c, di, ty),
        Err(err) => Err(err),
    }
}

pub enum CallTarget {
    Direct(usize, Bind),
    Dyn(usize, Bind),
    Value,
    Runtime(usize),
}

pub fn bind_of(f: &FnCtx, c: &Call) -> Bind {
    let mut b: Bind = Bind::new();
    for (k, v) in &c.b {
        b.insert(k.to_string(), f.subst(v));
    }
    if let Some(recv) = &c.recv {
        if let Some(rt) = recv.ty.clone() {
            let st = f.subst(&rt);
            let d = deref_ty_pub(&st);
            b.entry("Self".to_string()).or_insert(d);
        }
        if let Some(rt) = c.f.ty.clone() {
            let _ = rt;
        }
    }
    b
}

pub fn resolve_call(f: &mut FnCtx, e: &Ex, c: &Call) -> R<CallTarget> {
    // A call through a function-typed field whose sem function is the type's synthetic decl.
    if let K::Fld(recv, name) = &c.f.k {
        if let Some(rt) = recv.ty.clone() {
            let st = f.subst(&rt);
            let d = deref_ty_pub(&st);
            if let Some(fields) = field_types(&f.cx.p, &d) {
                if let Some((_, fty)) = fields.iter().find(|x| &x.0 == &**name) {
                    let ft = plain(fty);
                    let is_fn = matches!(&*ft, Tk::X(k, _) if &**k == "fn")
                        || tdecl(&ft).map_or(false, |di| {
                            let dk = &f.cx.p.d(di).kind;
                            &**dk == "type" || &**dk == "fn"
                        })
                        || f.cx.p.decls_all().iter().any(|d| &*d.name == ntype(&ft) && &*d.kind == "fn")
                        || matches!(&*ft, Tk::C(s) if f.cx.p.decls_all().iter().any(|d| &*d.name == &**s && &*d.kind == "fn"));
                    if std::env::var("GAB_DEBUG").is_ok() {
                        eprintln!("field call {name} ty={} is_fn={is_fn}", show(&ft));
                    }
                    if is_fn {
                        return Ok(CallTarget::Value);
                    }
                }
            }
        }
    }
    // A call through a local function value (a generic parameter bound by a
    // function type) goes through the value, whatever signature sem recorded.
    if let K::Id(n) = &c.f.k {
        if f.lookup(n).is_some() {
            return Ok(CallTarget::Value);
        }
    }
    if let Some(di) = c.fun {
        let d = f.cx.p.d(di);
        let mut bind = bind_of(f, c);
        // Generic arguments written at the call (`f::[T](...)`).
        if let K::Gen(_, gs) = &c.f.k {
            for ((g, _), ga) in d.gens.iter().zip(gs.iter()) {
                if let Some(t) = ga {
                    bind.insert(g.to_string(), f.subst(t));
                }
            }
        }
        if d.body.is_some() {
            return Ok(CallTarget::Direct(di, bind));
        }
        // An interface function: dispatch on the receiver.
        if &*d.owner == "Self" && d.imp.is_none() && d.body.is_none() {
            return Ok(CallTarget::Dyn(di, bind));
        }
        if is_outside_decl(f, di) {
            return Ok(CallTarget::Runtime(di));
        }
        return Ok(CallTarget::Runtime(di));
    }
    // A call through a function-typed field: `self.turn(x)`.
    if let K::Fld(recv, name) = &c.f.k {
        if let Some(rt) = recv.ty.clone() {
            let st = f.subst(&rt);
            let d = deref_ty_pub(&st);
            if let Some(fields) = field_types(&f.cx.p, &d) {
                if let Some((_, fty)) = fields.iter().find(|x| &x.0 == &**name) {
                    let ft = plain(fty);
                    let is_fn = matches!(&*ft, Tk::X(k, _) if &**k == "fn")
                        || tdecl(&ft).map_or(false, |di| {
                            let dk = &f.cx.p.d(di).kind;
                            &**dk == "type" || &**dk == "fn"
                        })
                        || f.cx.p.decls_all().iter().any(|d| &*d.name == ntype(&ft) && &*d.kind == "fn")
                        || matches!(&*ft, Tk::C(s) if f.cx.p.decls_all().iter().any(|d| &*d.name == &**s && &*d.kind == "fn"));
                    if std::env::var("GAB_DEBUG").is_ok() {
                        eprintln!("field call {name} ty={} is_fn={is_fn}", show(&ft));
                    }
                    if is_fn {
                        return Ok(CallTarget::Value);
                    }
                }
            }
        }
    }
    // Written method call `recv.name(args)` that sem did not resolve to a declaration.
    if let K::Fld(recv, name) = &c.f.k {
        if let Some(rt) = recv.ty.clone() {
            let st = f.subst(&rt);
            let d = deref_ty_pub(&st);
            if matches!(&*plain(&st), Tk::D(_)) {
                let iface = match &*plain(&st) {
                    Tk::D(x) => plain(x),
                    _ => unreachable!(),
                };
                if let Some(di) = tdecl(&iface) {
                    let id = f.cx.p.d(di);
                    if let Some((_, fd)) = id.fns.iter().find(|x| &*x.0 == &**name) {
                        return Ok(CallTarget::Dyn(*fd, bind_of(f, c)));
                    }
                }
                return Err(notr(&format!("dyn method {name}"), e.l));
            }
            if let Some(di) = f.cx.p.method(&d, name) {
                let mut bind = bind_of(f, c);
                bind.entry("Self".to_string()).or_insert(d);
                if f.cx.p.d(di).body.is_some() {
                    return Ok(CallTarget::Direct(di, bind));
                }
                return Ok(CallTarget::Runtime(di));
            }
            // A runtime operation by its method name on a core type.
            if let Some(di) = f.cx.p.method(&d, name) {
                return Ok(CallTarget::Runtime(di));
            }
            // A method of a platform interface, reached through its
            // driver or directly: the interface member stands as a
            // runtime operation here.
            {
                let mut cand = vec![d.clone()];
                if ntype(&d) == "driver" {
                    if let Some(inner) = targs(&d).first() {
                        cand.push(plain(inner));
                    }
                }
                for ct in &cand {
                    let fd = tdecl(ct).and_then(|di2| {
                        let dd = f.cx.p.d(di2);
                        if &*dd.kind == "interface" {
                            dd.fns.iter().find(|x| &*x.0 == &**name).map(|x| x.1)
                        } else {
                            None
                        }
                    });
                    if let Some(fd) = fd {
                        let mut bind = bind_of(f, c);
                        bind.entry("Self".to_string()).or_insert(ct.clone());
                        return Ok(CallTarget::Runtime(fd));
                    }
                }
            }
            // `e.arguments.x` stands typed `any` in the typed program: the
            // field's true type is the entry parameter's, named by the
            // failure type. Resolve the method on that type.
            if matches!(&*plain(&st), Tk::Any) {
                if let K::Fld(args_e, fname) = &recv.k {
                    let mut root_ty = args_e.ty.clone();
                    if let K::Fld(rb, _) = &args_e.k {
                        root_ty = rb.ty.clone();
                    }
                    if let Some(at) = root_ty {
                        let at = f.subst(&at);
                        if let Some(tup) = super::types::started_arguments_ty(&f.cx.p, &at) {
                            if let Tk::Tup(parts) = &*plain(&tup) {
                                if let Some((_, fty)) = parts.iter().find(|x| &*x.0 == &**fname) {
                                    if let Some(di) = f.cx.p.method(fty, name) {
                                        let mut bind = bind_of(f, c);
                                        bind.entry("Self".to_string()).or_insert(plain(fty));
                                        if f.cx.p.d(di).body.is_some() {
                                            return Ok(CallTarget::Direct(di, bind));
                                        }
                                        return Ok(CallTarget::Runtime(di));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            return Err(notr(&format!("method {name} of {}", show(&d)), e.l));
        }
    }
    // `module.name(...)`, `Type.name(...)`, a free function by name.
    let name = match &c.f.k {
        K::Id(n) => Some(n.to_string()),
        K::Fld(_, n) => Some(n.to_string()),
        K::Gen(inner, _) => match &inner.k {
            K::Id(n) => Some(n.to_string()),
            K::Fld(_, n) => Some(n.to_string()),
            _ => None,
        },
        _ => None,
    };
    if let Some(name) = name {
        if let K::Id(n) = &c.f.k {
            if f.lookup(n).is_some() {
                return Ok(CallTarget::Value);
            }
        }
        let module = f.decl_module();
        if let Some(Ent::D(di)) = f.cx.p.find(module, &name) {
            let mut bind = bind_of(f, c);
            if let K::Gen(_, gs) = &c.f.k {
                for ((g, _), ga) in f.cx.p.d(di).gens.iter().zip(gs.iter()) {
                    if let Some(t) = ga {
                        bind.insert(g.to_string(), f.subst(t));
                    }
                }
            }
            if f.cx.p.d(di).body.is_some() {
                return Ok(CallTarget::Direct(di, bind));
            }
            return Ok(CallTarget::Runtime(di));
        }
    }
    Ok(CallTarget::Value)
}

pub fn is_outside_decl(f: &FnCtx, di: usize) -> bool {
    // A `declare x: outside_call[...]` has no body and its kind is not `fn`.
    &*f.cx.p.d(di).kind == "declare"
}

/// The syscall name and signature text of an outside declaration, from the sem program.
pub fn outside_name(f: &FnCtx, di: usize) -> Option<String> {
    let d = f.cx.sem.d(crate::sem::ty::Di(di as u32));
    let node_text = d.text();
    if let Some(cap) = crate::base::rx::rx(r#"outside_call\[[^\]]*\]\(name: "(\w+)""#).cap(&node_text) {
        return Some(cap.g(1).to_string());
    }
    let module_text = f.cx.sem.m(d.m).text.clone();
    let short = d.name;
    let pat = format!(r#"(?s)declare {}\b.*?outside_call\[[^\]]*\]\(name: "(\w+)""#, regex_escape(short));
    crate::base::rx::rx(&pat).cap(&module_text).map(|c| c.g(1).to_string())
}

fn regex_escape(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if matches!(c, '.' | '[' | ']' | '(' | ')' | '*' | '+' | '?' | '^' | '$' | '{' | '}' | '|' | '\\') {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

pub fn field_value(f: &mut FnCtx, v: Val, fty: &Ty, line: i64) -> R<Val> {
    if matches!(&*plain(fty), Tk::R(..)) {
        let cv = coerce_arg(f, v, fty, line)?;
        return Ok(Val::new(fty.clone(), cv));
    }
    super::bin::convert_val(f, v, fty, line)
}

pub fn construct(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, ty: &Ty, dest: Option<String>) -> R<Val> {
    let d = f.cx.p.d(di).clone_decl();
    let bind = bind_of(f, c);
    if &*d.kind == "record" || &*d.kind == "layout" {
        let fields = field_types(&f.cx.p, &plain(ty)).unwrap_or_else(|| {
            d.fields
                .iter()
                .map(|(n, t)| (n.to_string(), subst(&f.cx.p, t, &bind)))
                .collect()
        });
        let slot = match dest.clone() {
            Some(s) => s,
            None => temp(f, ty)?,
        };
        let lt = f.cx.llty(&plain(ty))?;
        if &*d.kind == "layout" {
            // The bytes between the fields are written as zero (6.3).
            f.emit(format!("store {lt} zeroinitializer, ptr {slot}, align 1"));
        }
        let names: Vec<String> = fields.iter().map(|x| x.0.clone()).collect();
        let assigned = field_args(c, &names);
        // A layout fixes every byte: fields are written at their offsets, gaps stay zero,
        // and a coded union field holds its code.
        if &*d.kind == "layout" {
            if let Some(offsets) = layout_offsets(&f.cx.p, &plain(ty)) {
                for (i, (_fname, fty)) in fields.iter().enumerate() {
                    let Some(ae) = assigned[i] else { continue };
                    let fp = f.ins(&format!("getelementptr i8, ptr {slot}, i64 {}", offsets[i]));
                    if let Some(code_ty) = coded_union_code(&f.cx.p, fty) {
                        let v = value(f, ae)?;
                        let udi = tdecl(&plain(fty)).unwrap_or(usize::MAX);
                        let codes = if udi != usize::MAX { f.cx.p.d(udi).codes.clone() } else { vec![] };
                        let ult = f.cx.llty(&plain(fty))?;
                        let tp = f.ins(&format!("getelementptr {ult}, ptr {}, i64 0, i32 0", v.v));
                        let tag = f.ins(&format!("load i32, ptr {tp}"));
                        let mut code = codes.first().copied().unwrap_or(0).to_string();
                        for (idx, cd) in codes.iter().enumerate().skip(1) {
                            let eq = f.ins(&format!("icmp eq i32 {tag}, {idx}"));
                            code = f.ins(&format!("select i1 {eq}, i32 {cd}, i32 {code}"));
                        }
                        let i32ty = Arc::new(Tk::N("i32".into(), vec![], None, None));
                        let cv = super::bin::convert_val(f, Val::new(i32ty, code), &code_ty, e.l)?;
                        store_value(f, &code_ty, &fp, &cv.v);
                    } else if dest.is_some() {
                        let _ = value_into(f, ae, &fp, fty)?;
                    } else {
                        let v = value(f, ae)?;
                        let cv = field_value(f, v, fty, e.l)?;
                        store_value(f, fty, &fp, &cv.v);
                    }
                }
                return Ok(Val::new(ty.clone(), slot));
            }
        }
        let lt = f.cx.llty(&plain(ty))?;
        for (i, (fname, fty)) in fields.iter().enumerate() {
            let arg = assigned[i];
            let sidx = if &*d.kind == "layout" { f.cx.layout_index(di, i) } else { i };
            let fp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 {sidx}"));
            if let Some(ae) = arg {
                if !matches!(&*plain(fty), Tk::R(..)) {
                    super::stmt::note_move(f, ae);
                }
                // Built into the field: a pending let or a nested wide
                // construction written straight there, one place with the
                // record either way.
                let _ = value_into(f, ae, &fp, fty)?;
            }
        }
        return Ok(Val::new(ty.clone(), slot));
    }
    if &*d.kind == "union" {
        return construct_union(f, e, c, di, ty, &case_name_of(c), dest);
    }
    Err(notr(&format!("constructor of {}", d.kind), e.l))
}

pub fn case_name_of(c: &Call) -> String {
    match &c.f.k {
        K::Dot(n) => n.to_string(),
        K::Fld(_, n) => n.to_string(),
        K::Gen(inner, _) => match &inner.k {
            K::Dot(n) => n.to_string(),
            K::Fld(_, n) => n.to_string(),
            _ => String::new(),
        },
        _ => String::new(),
    }
}

pub fn try_case_ctor(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, dest: Option<String>) -> R<Option<Val>> {
    let t = plain(ty);
    let Some(di) = tdecl(&t) else { return Ok(None) };
    if &*f.cx.p.d(di).kind != "union" {
        return Ok(None);
    }
    let name = case_name_of(c);
    if name.is_empty() {
        return Ok(None);
    }
    // Only when the callee is a case, not a method of the union type.
    let is_case = f.cx.p.d(di).cases.iter().any(|x| &*x.0 == name);
    if !is_case {
        return Ok(None);
    }
    if let K::Fld(recv, _) = &c.f.k {
        if recv.ty.is_some() && !matches!(&*plain(&ty_of(&recv.ty)), Tk::X(..)) {
            // `value.case(...)` is a method, not a constructor, unless the receiver is the type.
            if let K::Id(n) = &recv.k {
                if f.lookup(n).is_some() {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some(construct_union(f, e, c, di, ty, &name, dest)?))
}

pub fn construct_union(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, ty: &Ty, case: &str, dest: Option<String>) -> R<Val> {
    let cases = case_types(&f.cx.p, &plain(ty)).unwrap_or_default();
    let idx = cases.iter().position(|x| x.0 == case).ok_or_else(|| notr(&format!("case {case}"), e.l))?;
    let slot = match dest {
        Some(s) => s,
        None => temp(f, ty)?,
    };
    // The optional of a held value stands as the value itself: `.some`
    // stores at the slot, `.none` is the zeroed slot (null). No tag.
    let nullable = nullable_optional(ty);
    let pp = if nullable {
        slot.clone()
    } else {
        let lt = f.cx.llty(&plain(ty))?;
        let tp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
        f.emit(format!("store i32 {idx}, ptr {tp}"));
        f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"))
    };
    let fields = &cases[idx].1;
    let mut tys = vec![];
    for (_, fty) in fields {
        tys.push(f.cx.llty(fty)?);
    }
    let payload_ty = if tys.is_empty() { "i8".into() } else { format!("{{ {} }}", tys.join(", ")) };
    let fnames: Vec<String> = fields.iter().map(|x| x.0.clone()).collect();
    let assigned = field_args(c, &fnames);
    for (i, (fname, fty)) in fields.iter().enumerate() {
        let arg = assigned[i];
        let fp = f.ins(&format!("getelementptr {payload_ty}, ptr {pp}, i64 0, i32 {i}"));
        if let Some(ae) = arg {
            super::stmt::note_move(f, ae);
            let _ = value_into(f, ae, &fp, fty)?;
        }
    }
    let _ = e;
    Ok(Val::new(ty.clone(), slot))
}

/// Build a pending let's value into its own slot, at its first use that
/// needs the place itself. The binding it held stands in the scope that
/// declared it, so a later use in an outer scope still finds the place.
pub fn materialize(f: &mut FnCtx, n: &str) -> R<bool> {
    let Some((at, rhs)) = f.pending_get(n) else { return Ok(false) };
    let ty = f.lookup(n).map(|b| b.ty).unwrap_or_else(|| f.subst(&ty_of(&rhs.ty)));
    f.pending[at].remove(n);
    let slot = temp(f, &ty)?;
    let _ = value_into(f, &rhs, &slot, &ty)?;
    f.scopes[at].insert(n.to_string(), Binding { ty, place: slot });
    Ok(true)
}

/// Build `e` straight into the place `dest` (of type `dty`) instead of
/// evaluating it into a temporary and copying: a wide call, constructor,
/// array or repeat writes where it lands — a let's slot, a record field,
/// the result place of the caller — and a pending let so handed on is
/// built there and never stands as a place of its own. Anything else is
/// evaluated and stored, as before. The failure of the root expression,
/// where the old path handed one on, is returned.
pub fn value_into(f: &mut FnCtx, e: &Ex, dest: &str, dty: &Ty) -> R<Option<Val>> {
    if let K::Id(n) = &e.k {
        if let Some((at, rhs)) = f.pending_get(n) {
            f.pending[at].remove(&**n);
            f.scopes[at].remove(&**n);
            let src = super::stmt::move_root(f, &rhs);
            let r = value_into(f, &rhs, dest, dty);
            if !matches!(&*plain(dty), Tk::R(..)) {
                if let Ok(_) = &r {
                    super::stmt::scrub_after_move(f, &src, dest);
                }
            }
            return r;
        }
    }
    let ety = f.subst(&ty_of(&e.ty));
    let wide = size_align(&f.cx.p, &plain(&ety), 0).map_or(false, |(s, _)| s > 16);
    let same_ty = f.cx.llty(&plain(&ety)).ok() == f.cx.llty(&plain(dty)).ok();
    if wide && same_ty {
        match &e.k {
            K::Call(c) => {
                if let Some(di) = c.ctor {
                    let v = construct(f, e, c, di, &ety, Some(dest.to_string()))?;
                    return Ok(Some(v));
                }
                if let Some(v) = try_case_ctor(f, e, c, &ety, Some(dest.to_string()))? {
                    return Ok(Some(v));
                }
                // Only a plain call reaches `emit_call_values` with this very
                // expression and takes its result place from `dests`: a derived
                // or runtime operation builds its own place and hands that
                // back, leaving the destination unwritten.
                let plain_call = c.drv.is_none()
                    && !matches!(&c.f.k, K::Id(n) if &**n == "old")
                    && matches!(resolve_call(f, e, c), Ok(CallTarget::Direct(..) | CallTarget::Dyn(..) | CallTarget::Value));
                if plain_call {
                    let mine = Arc::as_ptr(e) as usize;
                    f.dests.push((mine, dest.to_string()));
                    let got = call_value(f, e, &ety);
                    f.dests.retain(|(id, _)| *id != mine);
                    let v = got?;
                    return Ok(Some(v));
                }
            }
            K::Arr(elems) => {
                let v = super::val::arr_value(f, e, elems, &ety, Some(dest.to_string()))?;
                return Ok(Some(v));
            }
            K::Rep(a, cnt) => {
                let v = super::val::rep_value(f, e, a, cnt, &ety, Some(dest.to_string()))?;
                return Ok(Some(v));
            }
            _ => {}
        }
    }
    let src = super::stmt::move_root(f, e);
    let v = value(f, e)?;
    let keep = v.clone();
    if matches!(&*plain(dty), Tk::R(..)) {
        let cv = coerce_arg(f, v, dty, e.l)?;
        store_value(f, dty, dest, &cv);
    } else {
        let cv = super::bin::convert_val(f, v, dty, e.l)?;
        store_value(f, dty, dest, &cv.v);
        super::stmt::scrub_after_move(f, &src, dest);
    }
    Ok(Some(keep))
}

/// Map written arguments onto fields: named by name, positional to the next unfilled field.
pub fn field_args<'x>(c: &'x Call, names: &[String]) -> Vec<Option<&'x Ex>> {
    let mut out: Vec<Option<&'x Ex>> = vec![None; names.len()];
    let mut next_unfilled = |out: &Vec<Option<&Ex>>| -> Option<usize> {
        out.iter().position(|x| x.is_none())
    };
    for (n, ex) in &c.a {
        match n {
            Some(name) => {
                if let Some(i) = names.iter().position(|x| x == &**name) {
                    out[i] = Some(ex);
                }
            }
            None => {
                if let Some(i) = next_unfilled(&out) {
                    out[i] = Some(ex);
                }
            }
        }
    }
    out
}

/// Bind free generic names of a signature from the types they are used at:
/// a declaration can carry no generic list for names its parameters use.
fn unify_ty(pat: &Ty, act: &Ty, bind: &mut Bind) {
    let pat = plain(pat);
    let act = plain(act);
    match (&*pat, &*act) {
        (Tk::G(n) | Tk::C(n), _) => {
            if &**n != "Self" {
                bind.entry(n.to_string()).or_insert_with(|| act.clone());
            }
        }
        (Tk::N(_, pa, _, _), Tk::N(_, aa, _, _)) => {
            for (x, y) in pa.iter().zip(aa.iter()) {
                unify_ty(x, y, bind);
            }
        }
        (Tk::R(_, x), Tk::R(_, y)) => unify_ty(x, y, bind),
        (Tk::S(x), Tk::S(y)) => unify_ty(x, y, bind),
        (Tk::A(_, x), Tk::A(_, y)) => unify_ty(x, y, bind),
        (Tk::Tup(v), Tk::Tup(w)) => {
            for ((_, x), (_, y)) in v.iter().zip(w.iter()) {
                unify_ty(x, y, bind);
            }
        }
        (Tk::D(x), Tk::D(y)) => unify_ty(x, y, bind),
        _ => {}
    }
}

pub fn direct_call(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, bind: &Bind, ty: &Ty) -> R<Val> {
    let mut bind = bind.clone();
    if let Some(sig) = &f.cx.p.d(di).sig {
        let skip = if c.recv.is_some() { 1 } else { 0 };
        let names: Vec<String> = sig.0.iter().skip(skip).map(|(n, _)| n.to_string()).collect();
        let mapped = field_args(c, &names);
        for ((_, pty), arg) in sig.0.iter().skip(skip).zip(mapped.iter()) {
            if let Some(ae) = arg {
                unify_ty(pty, &f.subst(&ae.ty.clone().unwrap_or_else(|| Arc::new(Tk::Any))), &mut bind);
            }
        }
        if let Some(recv) = &c.recv {
            if let Some((_, pty)) = sig.0.first() {
                if let Some(rt) = &recv.ty {
                    unify_ty(pty, &f.subst(rt), &mut bind);
                }
            }
        }
        unify_ty(&sig.1, ty, &mut bind);
    }
    let ii = f.cx.instance(di, &bind);
    if ii == usize::MAX {
        return Err(notr("call signature", e.l));
    }
    let info = f.cx.fns[ii].clone();
    emit_call(f, e, c, &info, ty, None)
}

pub fn emit_call(f: &mut FnCtx, e: &Ex, c: &Call, info: &FnInfo, ty: &Ty, dyn_ptr: Option<String>) -> R<Val> {
    emit_call_env(f, e, c, info, ty, dyn_ptr, None, None)
}

/// `pre_recv` is the receiver, already evaluated by a dispatch that had to
/// read its type first (`dyn_call`): the call takes that value, and the
/// receiver expression is not evaluated a second time.
pub fn emit_call_env(f: &mut FnCtx, e: &Ex, c: &Call, info: &FnInfo, ty: &Ty, dyn_ptr: Option<String>, env_arg: Option<String>, pre_recv: Option<Val>) -> R<Val> {
    f.cx.edges.entry(f.info.decl).or_default().insert(info.decl);
    // Map written arguments onto parameters.
    let params = &info.params;
    let mut used: Vec<bool> = vec![false; c.a.len()];
    let mut values: Vec<Option<String>> = vec![None; params.len()];
    // The places arguments move out of, scrubbed once the call has run:
    // a labelled value's end erases it (13.1).
    let mut moved: Vec<(Ty, String, bool)> = vec![];
    if let Some(recv) = &c.recv {
        if !params.is_empty() && params[0].0 == "self" {
            let pty = &params[0].1;
            values[0] = Some(match pre_recv {
                Some(pv) => {
                    if !matches!(&*plain(pty), Tk::R(..)) {
                        super::stmt::note_move(f, recv);
                        if let Some(s) = super::stmt::move_root(f, recv) {
                            moved.push(s);
                        }
                    }
                    match coerce_arg(f, pv.clone(), pty, e.l) {
                        Ok(v) => v,
                        // A word that stands in no place, for a parameter that borrows: it gets one.
                        Err(_) if matches!(&*plain(pty), Tk::R(..)) => {
                            let slot = temp(f, &pv.ty)?;
                            store_value(f, &pv.ty, &slot, &pv.v);
                            slot
                        }
                        Err(err) => return Err(err),
                    }
                }
                None => {
                    let borrowed = if matches!(&*plain(pty), Tk::R(..)) {
                        match super::val::borrow_value(f, recv, recv, pty) {
                            Ok(bv) => Some(bv),
                            Err(err) => {
                                if std::env::var("GAB_DEBUG").is_ok() { eprintln!("borrow self to {} failed: {err}", show(pty)); }
                                None
                            }
                        }
                    } else {
                        None
                    };
                    match borrowed {
                        Some(bv) => bv.v,
                        None => {
                            super::stmt::note_move(f, recv);
                            if let Some(s) = super::stmt::move_root(f, recv) {
                                moved.push(s);
                            }
                            let rv = value(f, recv)?;
                            coerce_arg(f, rv, pty, e.l)?
                        }
                    }
                }
            });
        }
    }
    for (pi, (pname, pty)) in params.iter().enumerate() {
        if values[pi].is_some() {
            continue;
        }
        let found = c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.as_ref().map(|x| &**x) == Some(pname.as_str()));
        let found = found.or_else(|| c.a.iter().enumerate().find(|(i, (n, _))| !used[*i] && n.is_none()));
        if let Some((ai, (_, ae))) = found {
            used[ai] = true;
            // A closure literal stands as `uninit` of the generic function type; the
            // parameter type (through this call's binding) names the closure.
            let av = if matches!(&ae.k, K::Uninit) {
                match super::ops::closure_value(f, ae, pty) {
                    Ok(v) => v,
                    Err(err) => {
                        // A declared fn type never has captures (point 3):
                        // refuse here instead of falling back to a value
                        // that silently loses the environment.
                        if declared_fn_ty(&f.cx.p, pty) {
                            return Err(err);
                        }
                        if std::env::var("GAB_DEBUG").is_ok() {
                            eprintln!("closure arg to {pname} ty={} failed: {err}", show(pty));
                        }
                        value(f, ae)?
                    }
                }
            } else {
                if !matches!(&*plain(pty), Tk::R(..)) {
                    super::stmt::note_move(f, ae);
                    if let Some(s) = super::stmt::move_root(f, ae) {
                        moved.push(s);
                    }
                }
                value(f, ae)?
            };
            match coerce_arg(f, av.clone(), pty, e.l) {
                Ok(cv) => values[pi] = Some(cv),
                Err(_) => {
                    if matches!(&*plain(pty), Tk::R(..)) {
                        if let Ok(bv) = super::val::borrow_value(f, ae, ae, pty) {
                            values[pi] = Some(bv.v);
                            continue;
                        }
                    }
                    return Err(notr(&format!("argument {} to {}", pname, show(&pty)), e.l));
                }
            }
        } else {
            values[pi] = Some(zero_arg(f, pty)?);
        }
    }
    let vals: Vec<String> = values.into_iter().map(|v| v.unwrap_or_else(|| "0".into())).collect();
    let r = emit_call_values(f, e, info, vals, ty, dyn_ptr, env_arg);
    if !matches!(&*plain(ty), Tk::N(n, ..) if &**n == "never") {
        for s in &moved {
            super::stmt::scrub_after_move(f, &Some(s.clone()), "");
        }
    }
    r
}

pub fn emit_call_values(f: &mut FnCtx, e: &Ex, info: &FnInfo, vals: Vec<String>, ty: &Ty, dyn_ptr: Option<String>, env_arg: Option<String>) -> R<Val> {
    let result_ty = info.result.clone();
    let reg_lt = super::func::reg_result_lt(f.cx, info);
    // A destination set by `value_into` for this call: the result is built
    // there, in the caller's place, with no temporary besides it.
    let mine = Arc::as_ptr(e) as usize;
    let out_res = match f.dests.iter().position(|(id, _)| *id == mine) {
        Some(at) => f.dests.remove(at).1,
        None => temp(f, &result_ty)?,
    };
    let mut out_fail: Option<String> = None;
    let mut out_err: Option<String> = None;
    let mut args: Vec<String> = vec![];
    if reg_lt.is_none() {
        let of = temp(f, &Arc::new(Tk::N("i8".into(), vec![], None, None)))?;
        f.emit(format!("store i8 0, ptr {of}"));
        out_fail = Some(of.clone());
        out_err = match &info.error {
            Some(et) => Some(temp(f, et)?),
            None => None,
        };
        args.push(format!("ptr {out_res}"));
        args.push(format!("ptr {of}"));
        if let Some(oe) = &out_err {
            args.push(format!("ptr {oe}"));
        }
    }
    for (v, (_, pt)) in vals.iter().zip(info.params.iter()) {
        let lt = super::func::abi_param_type(f.cx, pt)?;
        args.push(format!("{lt} {v}"));
    }
    // Any extra values (none in the current ABI) follow untyped for want of a better place.
    if vals.len() > info.params.len() {
        args.extend(vals.iter().skip(info.params.len()).cloned());
    }
    if let Some(env) = env_arg {
        args.push(format!("ptr {env}"));
    }
    if matches!(&*plain(&result_ty), Tk::N(n, ..) if &**n == "never") {
        // Before a call that never returns, every labelled place still in
        // scope is overwritten (13.1); places handed over as arguments are
        // the callee's to end.
        let except: std::collections::HashSet<String> = vals.iter().cloned().collect();
        super::stmt::scrub_labelled_locals(f, &except);
    }
    // A call that is seldom reached works on a copy of a small record behind a `&mut`: the record itself is never seen
    // by a call and may stay in registers. The borrow is the only one, so nobody meets the difference.
    let mut lent: Vec<(String, String, String)> = vec![];
    let callee = f.cx.p.d(info.decl);
    if dyn_ptr.is_none() && callee.from.is_empty() && callee.takes.is_empty() && callee.attrs.iter().any(|a| &**a == "inline.rare") {
        let first = args.len() - vals.len();
        for (i, (_, pt)) in info.params.iter().enumerate().take(vals.len()) {
            let Tk::R(m, x) = &*plain(pt) else { continue };
            let small = super::types::size_align(&f.cx.p, x, 0).is_some_and(|(n, _)| n > 0 && n <= 128);
            if &**m == "mut" && small && !is_slice_like(x) && super::types::still(&f.cx.p, x, 0) {
                let slot = super::expr::temp_uninit(f, x)?;
                let lt = f.cx.llty(x)?;
                let was = f.ins(&format!("load {lt}, ptr {}", vals[i]));
                f.emit(format!("store {lt} {was}, ptr {slot}"));
                let at = args[first + i].rfind(' ').map_or(0, |k| k + 1);
                args[first + i].replace_range(at.., &slot);
                lent.push((lt, vals[i].clone(), slot));
            }
        }
    }
    match &reg_lt {
        Some(lt) => {
            let call = match &dyn_ptr {
                Some(dp) => format!("call {{ {lt}, i1 }} {dp}({})", args.join(", ")),
                None => format!("call {{ {lt}, i1 }} @{}({})", info.name, args.join(", ")),
            };
            let r = f.ins(&call);
            let rv = f.ins(&format!("extractvalue {{ {lt}, i1 }} {r}, 0"));
            let pt = plain(&result_ty);
            let fn_pair = f.cx.llty(&pt).map_or(false, |l| l == "{ ptr, ptr }") || declared_fn_ty(&f.cx.p, &pt);
            if (is_storage(&pt) || lock_kind(&pt).is_some() || atomic_inner(&pt).is_some()) && !fn_pair {
                f.emit(format!("store {lt} {rv}, ptr {out_res}"));
            } else {
                store_value(f, &result_ty, &out_res, &rv);
            }
        }
        None => {
            if let Some(dp) = dyn_ptr {
                f.emit(format!("call void {dp}({})", args.join(", ")));
            } else {
                f.emit(format!("call void @{}({})", info.name, args.join(", ")));
            }
        }
    }
    for (lt, place, slot) in lent {
        let now = f.ins(&format!("load {lt}, ptr {slot}"));
        f.emit(format!("store {lt} {now}, ptr {place}"));
    }
    let rv = load_value(f, &result_ty, &out_res)?;
    // The value loaded is of the instance's result type, which is concrete where
    // the call's own type still stands symbolic (`[A.KEY + 8]u8` at `Opener.wrap`).
    let mut out = Val::new(result_ty, rv);
    if let Some(et) = &info.error {
        let ev = load_value(f, et, &out_err.unwrap())?;
        out.fail = Some((et.clone(), ev));
        out.fail_flag = out_fail;
    }
    Ok(out)
}

pub fn zero_arg(f: &mut FnCtx, t: &Ty) -> R<String> {
    let t = plain(t);
    if let Tk::R(_, x) = &*t {
        if is_slice_like(x) {
            let s = f.ins("insertvalue %gab.slice undef, ptr null, 0");
            return Ok(f.ins(&format!("insertvalue %gab.slice {s}, i64 0, 1")));
        }
    }
    if super::func::abi_by_ptr(f.cx, &t) {
        let slot = temp(f, &t)?;
        return Ok(slot);
    }
    let lt = f.cx.llty(&t)?;
    Ok(match lt.as_str() {
        "float" => "0.000000e+00".into(),
        "double" => "0.000000e+00".into(),
        "half" | "bfloat" => format!("bitcast (i16 0 to {lt})"),
        "i1" => "false".into(),
        _ => {
            if is_agg(&t) {
                let slot = temp(f, &t)?;
                f.ins(&format!("load {lt}, ptr {slot}"))
            } else if lt.starts_with('{') || lt == "%gab.slice" {
                let slot = temp(f, &t)?;
                let v = load_value(f, &t, &slot)?;
                v
            } else {
                "0".into()
            }
        }
    })
}

/// Bring an argument value to the ABI form of its parameter.
fn is_fn_pair(f: &mut FnCtx, t: &Ty) -> bool {
    let Ok(l) = f.cx.llty(t) else { return false };
    if l == "{ ptr, ptr }" {
        return true;
    }
    let prefix = format!("{l} = type ");
    f.cx.typedefs.iter().any(|td| td.starts_with(&prefix) && td[prefix.len()..].starts_with("{ ptr, ptr }"))
}

pub fn coerce_arg(f: &mut FnCtx, v: Val, pty: &Ty, line: i64) -> R<String> {
    let pty = plain(pty);
    let at = plain(&v.ty);
    // A declared fn type travels as the single code pointer (point 3);
    // the bare `function` type as {ptr, ptr}. Convert between the two
    // shapes at the boundary: pair -> pointer drops the environment
    // (only a captureless value may cross into a declared fn type; the
    // checker refuses captures there), pointer -> pair attaches a null
    // environment.
    if declared_fn_ty(&f.cx.p, &pty) && is_fn_pair(f, &at) {
        if super::func::abi_by_ptr(f.cx, &pty) {
            let fp = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", v.v));
            let slot = temp(f, &pty)?;
            f.emit(format!("store ptr {fp}, ptr {slot}"));
            return Ok(slot);
        }
        return Ok(f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", v.v)));
    }
    if is_fn_pair(f, &pty) && declared_fn_ty(&f.cx.p, &at) {
        let s1 = f.ins(&format!("insertvalue {{ ptr, ptr }} undef, ptr {}, 0", v.v));
        let s2 = f.ins(&format!("insertvalue {{ ptr, ptr }} {s1}, ptr null, 1"));
        if super::func::abi_by_ptr(f.cx, &pty) {
            let slot = temp(f, &pty)?;
            store_value(f, &pty, &slot, &s2);
            return Ok(slot);
        }
        return Ok(s2);
    }
    if declared_fn_ty(&f.cx.p, &pty) && declared_fn_ty(&f.cx.p, &at) {
        if super::func::abi_by_ptr(f.cx, &pty) {
            let slot = temp(f, &pty)?;
            f.emit(format!("store ptr {}, ptr {slot}", v.v));
            return Ok(slot);
        }
        return Ok(v.v.clone());
    }
    // A function value for a function-typed parameter: both sides travel as
    // {ptr, ptr} (function, environment), whatever the value's stated type.
    if is_fn_pair(f, &pty) && is_fn_pair(f, &at) {
        if param_by_ptr(&pty) {
            let slot = temp(f, &pty)?;
            store_value(f, &pty, &slot, &v.v);
            return Ok(slot);
        }
        return Ok(v.v.clone());
    }
    if let Some((et, ev)) = v.fail.clone() {
        // Evaluating the argument already failed; the failure is handed on by the caller of
        // the whole expression only for Try forms. Record it in the value and let the call
        // sequence propagate through `apply_end` at the statement: we keep the value.
        let _ = (et, ev);
    }
    // dyn from a concrete borrow or place.
    if let Tk::D(iface) = &*pty {
        let concrete = deref_ty_pub(&at);
        let data = if matches!(&*at, Tk::R(..)) {
            v.v.clone()
        } else if held(&at).is_some() {
            f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v))
        } else if is_agg(&at) {
            v.v.clone()
        } else {
            return Err(notr("dyn value", line));
        };
        let vt = vtable_for(f, &concrete, iface)?;
        let s1 = f.ins(&format!("insertvalue {{ ptr, ptr }} undef, ptr {data}, 0"));
        let s2 = f.ins(&format!("insertvalue {{ ptr, ptr }} {s1}, ptr {vt}, 1"));
        return Ok(s2);
    }
    // A borrow parameter.
    if let Tk::R(_, inner) = &*pty {
        let inner = plain(inner);
        if is_slice_like(&inner) {
            // A slice borrow: from a slice value, an array place, or an owner of a slice.
            if is_slice_like(&at) || held(&at).is_some() {
                return Ok(v.v);
            }
            let (_, ptr, len) = slice_of(f, &v, line)?;
            let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ptr}, 0"));
            return Ok(f.ins(&format!("insertvalue %gab.slice {s1}, i64 {len}, 1")));
        }
        if matches!(&*inner, Tk::R(..)) {
            if let Tk::R(_, ia) = &*at {
                if !matches!(&*plain(ia), Tk::R(..)) {
                    // Double-borrow parameter, single-borrow argument: the ABI
                    // value is the address of a slot holding the borrow.
                    let slot = temp(f, &at)?;
                    store_value(f, &at, &slot, &v.v);
                    return Ok(slot);
                }
            }
        }
        if matches!(&*at, Tk::R(..)) {
            // A double borrow: the value is the address of the slice struct.
            if let Tk::R(_, ia) = &*at {
                if matches!(&*plain(ia), Tk::R(..)) {
                    if matches!(&*inner, Tk::R(..)) {
                        // Both sides borrow twice: the address travels as it is.
                        return Ok(v.v);
                    }
                    let lt = f.cx.llty(&plain(ia))?;
                    return Ok(f.ins(&format!("load {lt}, ptr {}", v.v)));
                }
            }
            return Ok(v.v);
        }
        if held(&at).is_some() {
            let h = held(&at).unwrap();
            if is_slice_like(&h.0) {
                return Ok(v.v);
            }
            return Ok(f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v)));
        }
        // A place value: its storage is the pointer.
        if is_agg(&at) || matches!(&*at, Tk::A(..)) {
            return Ok(v.v);
        }
        // A scalar value standing for its own storage was already loaded; load through? The
        // argument expression was a place in the source, and `value` loaded it. Rebuild via
        // the pointer when the value register is itself a pointer (aggregate case above).
        if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!("borrow coerce: param={} arg={} line={line}", show(&pty), show(&at));
        }
        return Err(notr(&format!("borrow from {}", show(&at)), line));
    }
    // A by-value aggregate travels as a pointer to a copy, or, when small
    // enough for a register, as the loaded value itself.
    if super::func::abi_by_ptr(f.cx, &pty) {
        if held(&pty).is_some() {
            return Ok(v.v);
        }
        if matches!(&*pty, Tk::D(_)) {
            return Ok(v.v);
        }
        if is_agg(&pty) {
            if matches!(&*at, Tk::R(..)) {
                let slot = temp(f, &pty)?;
                f.copy_mem(&pty, &slot, &v.v);
                return Ok(slot);
            }
            if show(&at) == show(&pty) {
                let slot = temp(f, &pty)?;
                f.copy_mem(&pty, &slot, &v.v);
                return Ok(slot);
            }
            let cv = super::bin::convert_val(f, v, &pty, line)?;
            return Ok(cv.v);
        }
        return Ok(v.v);
    }
    if is_agg(&pty) {
        if matches!(&*at, Tk::R(..)) || is_agg(&at) || show(&at) == show(&pty) {
            let lt = f.cx.llty(&pty)?;
            return Ok(f.ins(&format!("load {lt}, ptr {}", v.v)));
        }
        let cv = super::bin::convert_val(f, v, &pty, line)?;
        return Ok(cv.v);
    }
    if matches!(&*pty, Tk::S(_)) {
        return Ok(v.v);
    }
    // Scalars and fat structs: convert when widths differ.
    let cv = super::bin::convert_val(f, v, &pty, line)?;
    Ok(cv.v)
}

pub fn vtable_for(f: &mut FnCtx, concrete: &Ty, iface: &Ty) -> R<String> {
    let idi = tdecl(&plain(iface)).ok_or_else(|| notr("interface", 0))?;
    let key = format!("{}|{}", show(&plain(concrete)), show(&plain(iface)));
    let gname = format!("@gab_vt_{}", mangle(&key));
    if f.cx.vtable_seen.contains(&key) {
        return Ok(gname);
    }
    f.cx.vtable_seen.insert(key.clone());
    let fns = f.cx.p.d(idi).fns.clone();
    let mut entries = vec![];
    for (mname, _) in &fns {
        let di = f.cx.p.method(&plain(concrete), mname).ok_or_else(|| notr(&format!("method {mname} for dyn"), 0))?;
        let mut bind: Bind = Bind::new();
        bind.insert("Self".to_string(), plain(concrete).clone());
        // The implementation's own generics bind from the concrete type's arguments.
        let decl = f.cx.p.d(di);
        let concrete_plain = plain(concrete);
        let cargs = targs(&concrete_plain);
        for (gi, ((g, _), a)) in decl.gens.iter().zip(cargs.iter()).enumerate() {
            if &**g != "Self" && !(gi == 0 && self_is_gen0(decl)) {
                bind.insert(g.to_string(), a.clone());
            }
        }
        if self_is_gen0(decl) {
            if let Some((g0, _)) = decl.gens.first() {
                bind.entry(g0.to_string()).or_insert_with(|| plain(concrete).clone());
            }
        }
        let ii = f.cx.instance(di, &bind);
        if ii == usize::MAX {
            return Err(notr("dyn method instance", 0));
        }
        entries.push(format!("ptr @{}", f.cx.fns[ii].name));
    }
    let tyname = format!("%gab_vt_{}", mangle(&key));
    let fields = vec!["ptr"; entries.len()].join(", ");
    f.cx.vtables.push(format!("{tyname} = type {{ {fields} }}"));
    let vals = entries.join(", ");
    f.cx.vtables.push(format!("{gname} = global {tyname} {{ {vals} }}"));
    Ok(gname)
}

pub fn iface_info(f: &FnCtx, di: usize, bind: &Bind) -> R<FnInfo> {
    let d = f.cx.p.d(di);
    let sig = d.sig.as_ref().ok_or_else(|| notr("interface signature", 0))?;
    Ok(FnInfo {
        decl: di,
        bind: bind.clone(),
        name: "__dyn".into(),
        params: sig.0.iter().map(|(n, t)| (n.to_string(), f.subst(t))).collect(),
        result: f.subst(&sig.1),
        error: sig.2.as_ref().map(|t| f.subst(t)),
        body: None,
        kernel: false,
        env_ty: None,
        frame_bytes: 0,
    })
}

/// Is this implementation a blanket for a generic self type (`implement[T] I for T`),
/// as opposed to an implementation for a named type with its own generics
/// (`implement[N] Key for Short[N]`)? The self parameter says which: `&T` against `&Short[N]`.
fn self_is_gen0(d: &Decl) -> bool {
    let Some((g0, _)) = d.gens.first() else { return false };
    let Some(sig) = &d.sig else { return false };
    let Some((_, pt)) = sig.0.first() else { return false };
    match &*plain(pt) {
        Tk::R(_, x) => matches!(&*plain(x), Tk::G(g) if g == g0),
        Tk::G(g) => g == g0,
        _ => false,
    }
}

/// Does the concrete type `t` meet one written bound, for choosing between blanket
/// implementations (`implement[T: register_word] Packed for T` against
/// `implement[T: fields[Packed]] Packed for T`)? The checker has already refused a call
/// whose bound fails; here the bound only chooses which implementation a concrete
/// receiver takes, so an approximation errs only between two such implementations.
fn bound_meets(p: &Prog, t: &Ty, bound: &str, depth: usize) -> bool {
    if depth > 8 || has_gen(t) {
        return false;
    }
    let t = plain(t);
    if let Some(inner) = bound.strip_prefix("fields[").and_then(|x| x.strip_suffix(']')) {
        let mut parts: Vec<Ty> = field_types(p, &t).map(|fs| fs.into_iter().map(|x| x.1).collect()).unwrap_or_default();
        match &*t {
            Tk::A(_, x) | Tk::S(x) => parts.push(x.clone()),
            _ => {}
        }
        return !parts.is_empty() && parts.iter().all(|x| bound_meets(p, x, inner, depth + 1));
    }
    let head = bound.split('[').next().unwrap_or(bound).trim();
    let n = ntype(&t).to_string();
    match head {
        "type" => true,
        "register_word" | "integer" | "word" | "atomic_word" => is_int(&n) && width(&n) >= 8,
        "number" | "scalar" => is_int(&n) || is_float(&n),
        "floating" => is_float(&n),
        "readable" | "plain" | "copied" | "wire" | "zeroable" => {
            if held(&t).is_some() || matches!(&*t, Tk::D(_)) {
                return false;
            }
            if is_int(&n) || is_float(&n) || n == "bool" {
                return true;
            }
            let mut parts: Vec<Ty> = field_types(p, &t).map(|fs| fs.into_iter().map(|x| x.1).collect()).unwrap_or_default();
            match &*t {
                Tk::A(_, x) | Tk::S(x) => parts.push(x.clone()),
                _ => {}
            }
            !parts.is_empty() && parts.iter().all(|x| bound_meets(p, x, head, depth + 1))
        }
        _ => {
            // An interface by name: some implementation of it stands for this type,
            // by its own name or by a blanket whose bounds this type meets.
            let Some(idi) = p.decls_all().iter().position(|d| &*d.kind == "interface" && &*d.name == head) else {
                return true; // a bound this compiler does not know decides nothing here
            };
            p.decls_all().iter().any(|d| {
                d.imp == Some(idi)
                    && d.body.is_some()
                    && ((!n.is_empty() && &*d.owner == n) || (d.owner.is_empty() && gens_satisfied(p, d, &t, depth + 1)))
            }) || p.d(idi).fns.iter().any(|(_, fd)| {
                let fdcl = p.d(*fd);
                p.decls_all().iter().any(|d| d.imp == Some(idi) && &*d.name == &*fdcl.name && d.body.is_some()
                    && ((!n.is_empty() && &*d.owner == n) || (d.owner.is_empty() && gens_satisfied(p, d, &t, depth + 1))))
            })
        }
    }
}

fn gens_satisfied(p: &Prog, d: &Decl, t: &Ty, depth: usize) -> bool {
    let t = plain(t);
    let args = targs(&t);
    d.gens.iter().enumerate().all(|(i, (_, bounds))| {
        let arg = if i == 0 { Some(t.clone()) } else { args.get(i).cloned() };
        match arg {
            Some(a) => bounds.iter().all(|b| bound_meets(p, &a, b, depth)),
            None => true,
        }
    })
}

pub fn dyn_call(f: &mut FnCtx, e: &Ex, c: &Call, di: usize, bind: &Bind, ty: &Ty) -> R<Val> {
    let recv = c.recv.clone().ok_or_else(|| notr("dyn receiver", e.l))?;
    let rv = value(f, &recv)?;
    let rt = plain(&rv.ty);
    // Concrete dispatch when the receiver's type is concrete.
    let concrete = deref_ty_pub(&rt);
    if !matches!(&*rt, Tk::D(_)) && !has_gen(&concrete) {
        // A blanket implementation for every type with a bound (for u32's Key, say) is not
        // in the method table under the concrete type; find it by its interface.
        // The method table may name a blanket implementation whose bound this type
        // does not meet (the first `Packed` for a record that only the fields one
        // fits); keep such an entry only when its bounds are met, and otherwise
        // choose the first implementation of this interface whose bounds are met.
        let cn = ntype(&concrete).to_string();
        let m0 = f.cx.p.method(&concrete, &f.cx.p.d(di).name).filter(|&mi| {
            let d = f.cx.p.d(mi);
            (!cn.is_empty() && &*d.owner == cn.as_str()) || &*d.owner == "Self" || gens_satisfied(&f.cx.p, d, &concrete, 0)
        });
        let blanket = if m0.is_none() {
            let mname = &f.cx.p.d(di).name;
            let iface_di = f
                .cx
                .p
                .decls_all()
                .iter()
                .position(|d| &*d.kind == "interface" && d.fns.iter().any(|x| x.1 == di));
            iface_di.and_then(|idi| {
                let mut fallback: Option<usize> = None;
                for (i, d) in f.cx.p.decls_all().iter().enumerate() {
                    if &*d.name == &**mname && d.imp == Some(idi) && d.body.is_some() {
                        if !cn.is_empty() && &*d.owner == cn.as_str() {
                            return Some(i);
                        }
                        if d.owner.is_empty() && fallback.is_none() && gens_satisfied(&f.cx.p, d, &concrete, 0) {
                            fallback = Some(i);
                        }
                    }
                }
                fallback
            })
        } else {
            None
        };
        if ntype(&concrete) == "passes" && &*f.cx.p.d(di).name == "next" {
            return super::ops::passes_next(f, e, c, ty);
        }
        if std::env::var("GAB_DEBUG").is_ok() && &*f.cx.p.d(di).name == "hash" {
            eprintln!("hashdispatch concrete={} m0={:?} blanket={:?} m0owner={:?} m0gens={:?}", show(&concrete), m0, blanket, m0.map(|i| f.cx.p.d(i).owner.to_string()), m0.map(|i| f.cx.p.d(i).gens.iter().map(|g| format!("{}:{:?}", g.0, g.1)).collect::<Vec<_>>()));
        }
        if let Some(mi) = m0.or(blanket) {
            let mut b = bind.clone();
            b.insert("Self".to_string(), concrete.clone());
            // Bind the implementation's generics from the concrete type arguments.
            let decl = f.cx.p.d(mi);
            for (gi, ((g, _), a)) in decl.gens.iter().zip(targs(&concrete).iter()).enumerate() {
                // A blanket implementation binds its first generic to the concrete
                // type itself, not to its first type argument. Bindings derived
                // from the concrete type overwrite names the generic caller bound.
                if gi == 0 && self_is_gen0(decl) {
                    continue;
                }
                b.insert(g.to_string(), a.clone());
            }
            if self_is_gen0(decl) {
                if let Some((g0, _)) = decl.gens.first() {
                    b.insert(g0.to_string(), concrete.clone());
                }
            }
            if f.cx.p.d(mi).body.is_some() {
                // Rebuild the call with the receiver as the self argument.
                let mut c2 = Call {
                    f: c.f.clone(),
                    a: c.a.clone(),
                    fun: Some(mi),
                    ctor: None,
                    recv: c.recv.clone(),
                    drv: None,
                    failt: c.failt.clone(),
                    never: c.never,
                    b: c.b.clone(),
                };
                let info_i = f.cx.instance(mi, &b);
                if info_i == usize::MAX {
                    return Err(notr("method instance", e.l));
                }
                let info = f.cx.fns[info_i].clone();
                c2.fun = Some(mi);
                return emit_call_env(f, e, &c2, &info, ty, None, None, Some(rv));
            }
            return super::ops::runtime_op(f, e, c, mi, ty);
        }
        if ntype(&concrete) == "driver" {
            // A driver's interface method is the platform's to provide:
            // here it stands as a runtime operation on the interface.
            return super::ops::runtime_op(f, e, c, di, ty);
        }
        return Err(notr(&format!("method {} of {}", f.cx.p.d(di).name, show(&concrete)), e.l));
    }
    // through the vtable
    let iface = match &*rt {
        Tk::D(x) => plain(x),
        _ => return Err(notr("dyn dispatch", e.l)),
    };
    let idi = tdecl(&iface).ok_or_else(|| notr("interface", e.l))?;
    let mname = &f.cx.p.d(di).name;
    let slot = f.cx.p.d(idi).fns.iter().position(|x| &*x.0 == &**mname).ok_or_else(|| notr("dyn method", e.l))?;
    let data = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", rv.v));
    let vtp = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 1", rv.v));
    let fp_slot = f.ins(&format!("getelementptr {{ ptr }}, ptr {vtp}, i64 0, i32 {slot}"));
    let fp = f.ins(&format!("load ptr, ptr {fp_slot}"));
    // The interface signature is the ABI, with Self as the concrete borrow (a pointer).
    let mut b = bind.clone();
    b.insert("Self".to_string(), iface.clone());
    let info = iface_info(f, di, &b)?;
    emit_call_env(f, e, c, &info, ty, Some(format!("{fp}")), None, Some(rv))
}


/// Bind the generics named in `gens` from a pattern type and the type that meets it.
pub fn unify_gen(pat: &Ty, act: &Ty, bind: &mut Bind, gens: &[String]) {
    let pat = plain(pat);
    let act = plain(act);
    match &*pat {
        Tk::G(g) => {
            if gens.iter().any(|x| x == &**g) {
                bind.insert(g.to_string(), act.clone());
            }
        }
        Tk::R(_, p) => {
            if let Tk::R(_, a) = &*act {
                unify_gen(p, a, bind, gens);
            }
        }
        Tk::S(p) => {
            if let Tk::S(a) = &*act {
                unify_gen(p, a, bind, gens);
            }
        }
        Tk::D(p) => {
            if let Tk::D(a) = &*act {
                unify_gen(p, a, bind, gens);
            }
        }
        Tk::N(_, pa, _, _) => {
            if let Tk::N(_, aa, _, _) = &*act {
                for (p, a) in pa.iter().zip(aa.iter()) {
                    unify_gen(p, a, bind, gens);
                }
            }
        }
        _ => {}
    }
}

pub fn indirect_call(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let mut fv = value(f, &c.f)?;
    // A closure given for a generic parameter: the call's bindings name its declaration.
    let bound_decl: Option<(usize, String)> = c.b.values().find_map(|v| {
        let v = f.subst(v);
        let bn = match &*plain(&v) {
            Tk::C(s) => Some(s.to_string()),
            Tk::N(n, ..) => Some(n.to_string()),
            _ => None,
        }?;
        let cand = f.cx.p.decls_all().iter().position(|d| &*d.name == bn && (&*d.kind == "fn" || &*d.kind == "type"))?;
        find_fn_sig(f, cand).map(|_| (cand, bn))
    });
    // The closure's own generics are decided by the arguments it is called on.
    let mut gen_bind: Bind = Bind::new();
    if let Some((cand, _)) = &bound_decl {
        if let Some(sig_di0) = find_fn_sig(f, *cand) {
            let gens: Vec<String> = f.cx.p.d(sig_di0).gens.iter().map(|g| g.0.to_string()).collect();
            if let Some(sig) = &f.cx.p.d(sig_di0).sig {
                for ((_, pt), (_, ae)) in sig.0.iter().zip(c.a.iter()) {
                    let at = f.subst(&ty_of(&ae.ty));
                    unify_gen(pt, &at, &mut gen_bind, &gens);
                }
            }
        }
    }
    if tdecl(&plain(&fv.ty)).is_none() {
        if let Some((cand, bn)) = &bound_decl {
            let targs: Vec<Ty> = f.cx.p.d(*cand).gens.iter().map(|g| gen_bind.get(&*g.0).cloned().unwrap_or_else(|| Arc::new(Tk::Any))).collect();
            let bty = Arc::new(Tk::N(bn.clone().into(), targs, Some(*cand), None));
            fv = super::ops::closure_value(f, &c.f, &bty)?;
        }
    }
    let (fp, env) = if declared_fn_ty(&f.cx.p, &fv.ty) {
        (fv.v.clone(), "null".to_string())
    } else {
        let fp = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 0", fv.v));
        let env = f.ins(&format!("extractvalue {{ ptr, ptr }} {}, 1", fv.v));
        (fp, env)
    };
    // The signature comes from the function type of the value.
    let fty = plain(&fv.ty);
    let di = match tdecl(&fty) {
        Some(d) => d,
        None => match &bound_decl {
            Some((cand, _)) => *cand,
            None => {
                let nm = match &*fty {
                    Tk::C(s) => s.to_string(),
                    Tk::N(n, ..) => n.to_string(),
                    _ => String::new(),
                };
                f.cx.p.decls_all().iter().position(|d| &*d.name == nm.as_str()).ok_or_else(|| notr("function value type", e.l))?
            }
        },
    };
    let sig_di = find_fn_sig(f, di)
        .or_else(|| if f.cx.p.d(di).sig.is_some() { Some(di) } else { None })
        .ok_or_else(|| notr("function value signature", e.l))?;
    let mut bind: Bind = Bind::new();
    let args = targs(&fty);
    for ((g, _), a) in f.cx.p.d(sig_di).gens.iter().zip(args.iter()) {
        bind.insert(g.to_string(), f.subst(a));
    }
    for (k, v) in &c.b {
        bind.insert(k.to_string(), f.subst(v));
    }
    // The closure's own generics are decided by the arguments it is called on: unify the
    // signature's parameter types with the arguments' types for those names.
    {
        let gens: Vec<String> = f.cx.p.d(sig_di).gens.iter().map(|g| g.0.to_string()).collect();
        if let Some(sig) = &f.cx.p.d(sig_di).sig {
            for ((_, pt), (_, ae)) in sig.0.iter().zip(c.a.iter()) {
                let at = f.subst(&ty_of(&ae.ty));
                unify_gen(pt, &at, &mut bind, &gens);
            }
        }
    }
    // Every fn value in a {ptr, ptr} pair points at an env-shaped instance,
    // so the trailing env argument is always passed; only its type (the
    // capture count trimmed from the instance) varies.
    let env_ty = super::ops::env_ty_of(f, sig_di).or_else(|| Some(Arc::new(Tk::Tup(vec![]))));
    let mut info = if f.cx.p.d(sig_di).body.is_none() {
        // The signature of a function type whose value is already in hand:
        // no instance to emit (the call goes through the value's pointer).
        let sig = f.cx.p.d(sig_di).sig.clone().unwrap_or_else(|| (vec![], Arc::new(Tk::Any), None));
        FnInfo {
            decl: sig_di,
            bind: bind.clone(),
            name: "__indirect".into(),
            params: sig.0.iter().map(|(n, t)| (n.to_string(), t.clone())).collect(),
            result: sig.1,
            error: sig.2,
            body: None,
            kernel: false,
            env_ty: env_ty.clone(),
            frame_bytes: 0,
        }
    } else {
        let explicit = tdecl(&fty).and_then(|d| f.cx.p.d(d).sig.clone()).map(|s| s.0.len());
        let ii = match &env_ty {
            Some(et) => f.cx.instance_env(sig_di, &bind, et, explicit),
            None => f.cx.instance(sig_di, &bind),
        };
        if ii == usize::MAX {
            return Err(notr("function value instance", e.l));
        }
        let mut info = f.cx.fns[ii].clone();
        info.name = "__indirect".into();
        info
    };
    let env_arg = if info.env_ty.is_some() { Some(env) } else { None };
    emit_call_env(f, e, c, &info, ty, Some(fp.to_string()), env_arg, None)
}

pub fn find_fn_sig(f: &FnCtx, type_di: usize) -> Option<usize> {
    let td = f.cx.p.d(type_di);
    if &*td.kind == "fn" && td.sig.is_some() {
        return Some(type_di);
    }
    // The synthetic function declaration of the same name in the same module.
    f.cx
        .p
        .decls_all()
        .iter()
        .position(|d| &*d.kind == "fn" && d.name == td.name && d.m == td.m && d.sig.is_some())
}

pub fn fn_value(f: &mut FnCtx, di: usize, e: &Ex, ty: &Ty) -> R<Val> {
    // A named function standing as a value: no captures, null environment.
    let t = plain(ty);
    let mut bind: Bind = Bind::new();
    if let Some(tdi) = tdecl(&t) {
        for ((g, _), a) in f.cx.p.d(di).gens.iter().zip(targs(&t).iter()) {
            bind.insert(g.to_string(), f.subst(a));
        }
        let _ = tdi;
    }
    // The value points at the env-shaped instance (explicit parameters plus
    // a trailing env pointer, null here), the one shape every indirect call
    // through a {ptr, ptr} pair already supplies.
    let ii = f.cx.instance_env(di, &bind, &Arc::new(Tk::Tup(vec![])), None);
    if ii == usize::MAX {
        return Err(notr("function value", e.l));
    }
    let name = f.cx.fns[ii].name.clone();
    if declared_fn_ty(&f.cx.p, ty) {
        // Point 3: a declared fn type is the single code pointer.
        return Ok(Val::new(ty.clone(), format!("@{name}")));
    }
    let s1 = f.ins(&format!("insertvalue {{ ptr, ptr }} undef, ptr @{name}, 0"));
    let s2 = f.ins(&format!("insertvalue {{ ptr, ptr }} {s1}, ptr null, 1"));
    Ok(Val::new(ty.clone(), s2))
}

pub fn is_lock_call(f: &FnCtx, c: &Call) -> bool {
    let Some(di) = c.fun else { return false };
    let d = f.cx.p.d(di);
    let (owner, name) = d.known();
    matches!(name, "lock" | "try_lock" | "lock_until" | "write_until" | "readers" | "lock_when" | "read" | "write" | "read_until") && matches!(owner, "locked" | "spin_locked" | "rw_locked")
}

/// `readers.enter()`: opens a grace-period section for `published` cells.
pub fn is_reader_enter(f: &FnCtx, c: &Call) -> bool {
    let Some(di) = c.fun else { return false };
    let d = f.cx.p.d(di);
    let (owner, name) = d.known();
    (owner == "readers" && name == "enter")
        || (name == "enter" && f.cx.p.m(d.m).name.rsplit('.').next() == Some("readers"))
}
