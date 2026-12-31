//! LLVM types for Gabbro types, sizes and constant values.
//! A value of an aggregate type is a pointer to its storage; scalars and fat values are registers.
use std::sync::Arc;
use crate::vc::prog::*;
use std::collections::HashMap;

pub type Bind = HashMap<String, Ty>;

/// Does the type hold a labelled value anywhere (13.1)? A `secret` at any
/// depth, a key with its sealer or opener, or a session secret. The
/// converted program strips `secret` itself; `Cx::binding_labelled` reads
/// that label from the checked types.
pub fn is_labelled(t: &Ty) -> bool {
    match &**t {
        Tk::N(n, a, ..) => matches!(&**n, "secret" | "key" | "Sealer" | "Opener" | "session_secret") || a.iter().any(is_labelled),
        Tk::R(_, x) | Tk::S(x) | Tk::A(_, x) | Tk::D(x) => is_labelled(x),
        Tk::Tup(v) => v.iter().any(|x| is_labelled(&x.1)),
        _ => false,
    }
}

pub fn subst(p: &Prog, t: &Ty, b: &Bind) -> Ty {
    if b.is_empty() {
        return resolve_assoc(p, &plain(t), 0);
    }
    let bb: crate::vc::prog::Bind = b.iter().map(|(k, v)| (Arc::<str>::from(k.as_str()), v.clone())).collect();
    let pre = pre_resolve_assoc(p, t, b, 0);
    let done = resolve_assoc(p, &plain(&p.subst(&pre, &bb)), 0);
    fill_bare(p, &done, b, 0)
}

/// A method's own type stands bare in the typed program (`self: Pool`); under an instance
/// binding it takes the declaration's arguments, from `Self` or by the parameters' names.
fn fill_bare(p: &Prog, t: &Ty, b: &Bind, depth: usize) -> Ty {
    if depth > 8 {
        return t.clone();
    }
    match &**t {
        Tk::N(n, a, d, r) => {
            let mut args: Vec<Ty> = a.iter().map(|x| fill_bare(p, x, b, depth + 1)).collect();
            if let Some(di) = d {
                let gens = &p.d(*di).gens;
                if args.len() < gens.len() {
                    let from_self: Option<Vec<Ty>> = b.get("Self").and_then(|s| {
                        let s = plain(s);
                        if tdecl(&s) == Some(*di) && targs(&s).len() == gens.len() {
                            Some(targs(&s).to_vec())
                        } else {
                            None
                        }
                    });
                    if let Some(full) = from_self {
                        args = full.iter().map(|x| fill_bare(p, x, b, depth + 1)).collect();
                    } else {
                        let mut filled: Vec<Ty> = Vec::with_capacity(gens.len());
                        let mut whole = true;
                        for (i, (g, _)) in gens.iter().enumerate() {
                            if i < a.len() {
                                filled.push(args[i].clone());
                            } else if let Some(v) = b.get(&**g) {
                                filled.push(fill_bare(p, v, b, depth + 1));
                            } else {
                                whole = false;
                                break;
                            }
                        }
                        if whole {
                            args = filled;
                        }
                    }
                }
            }
            Arc::new(Tk::N(n.clone(), args, *d, r.clone()))
        }
        Tk::R(m, x) => Arc::new(Tk::R(m.clone(), fill_bare(p, x, b, depth + 1))),
        Tk::S(x) => Arc::new(Tk::S(fill_bare(p, x, b, depth + 1))),
        Tk::D(x) => Arc::new(Tk::D(fill_bare(p, x, b, depth + 1))),
        Tk::A(n, x) => Arc::new(Tk::A(n.clone(), fill_bare(p, x, b, depth + 1))),
        Tk::Tup(v) => Arc::new(Tk::Tup(v.iter().map(|(n, x)| (n.clone(), fill_bare(p, x, b, depth + 1))).collect())),
        _ => t.clone(),
    }
}

/// An associated type stands in the typed program as a generic named `S.T`: resolve it
/// through the implementation for the concrete S the binding gives.
fn pre_resolve_assoc(p: &Prog, t: &Ty, b: &Bind, depth: usize) -> Ty {
    if depth > 8 {
        return t.clone();
    }
    let t = plain(t);
    if let Tk::G(name) = &*t {
        if let Some((head, assoc)) = name.split_once('.') {
            if let Some(concrete) = b.get(head) {
                let dummy_lo = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: 0, ty: None, steps: 0 });
                let rt = Rt {
                    lo: dummy_lo.clone(),
                    op: "".into(),
                    hi: dummy_lo,
                    m: 0,
                    bnd: vec![(head.into(), Some((*concrete).clone()))],
                };
                if let Some(v) = assoc_value(p, assoc, &rt) {
                    return pre_resolve_assoc(p, &v, b, depth + 1);
                }
            }
        }
        return t.clone();
    }
    match &*t {
        Tk::N(n, a, d, r) => Arc::new(Tk::N(
            n.clone(),
            a.iter().map(|x| pre_resolve_assoc(p, x, b, depth + 1)).collect(),
            *d,
            r.clone(),
        )),
        Tk::R(m, x) => Arc::new(Tk::R(m.clone(), pre_resolve_assoc(p, x, b, depth + 1))),
        Tk::S(x) => Arc::new(Tk::S(pre_resolve_assoc(p, x, b, depth + 1))),
        Tk::D(x) => Arc::new(Tk::D(pre_resolve_assoc(p, x, b, depth + 1))),
        Tk::A(n, x) => Arc::new(Tk::A(n.clone(), pre_resolve_assoc(p, x, b, depth + 1))),
        Tk::Tup(v) => Arc::new(Tk::Tup(v.iter().map(|(n, x)| (n.clone(), pre_resolve_assoc(p, x, b, depth + 1))).collect())),
        _ => t.clone(),
    }
}

/// Resolve an associated type (`S.T`, `K.N`) through the implementation for the
/// concrete type its bound names, when the typed program still carries it symbolic.
pub fn resolve_assoc(p: &Prog, t: &Ty, depth: usize) -> Ty {
    if depth > 8 {
        return t.clone();
    }
    let t = plain(t);
    if std::env::var("GAB_DEBUG").is_ok() {
        if let Tk::N(name, _, d, r) = &*t {
            if name.contains('.') || r.is_some() {
                let has = match &*t {
                    Tk::N(_, _, _, Some(rt2)) => format!("rt{bnd:?}", bnd = rt2.bnd.len()),
                    _ => "nort".into(),
                };
                eprintln!("assoc check {name} decl={d:?} {has}");
            }
        }
    }
    if let Tk::N(name, a, _d, Some(rt)) = &*t {
        if let Some(v) = assoc_value(p, name, rt) {
            return resolve_assoc(p, &v, depth + 1);
        }
        let _ = a;
    }
    match &*t {
        Tk::N(n, a, d, r) => Arc::new(Tk::N(
            n.clone(),
            a.iter().map(|x| resolve_assoc(p, x, depth + 1)).collect(),
            *d,
            r.clone(),
        )),
        Tk::R(m, x) => Arc::new(Tk::R(m.clone(), resolve_assoc(p, x, depth + 1))),
        Tk::S(x) => Arc::new(Tk::S(resolve_assoc(p, x, depth + 1))),
        Tk::D(x) => Arc::new(Tk::D(resolve_assoc(p, x, depth + 1))),
        Tk::A(n, x) => Arc::new(Tk::A(n.clone(), resolve_assoc(p, x, depth + 1))),
        Tk::Tup(v) => Arc::new(Tk::Tup(v.iter().map(|(n, x)| (n.clone(), resolve_assoc(p, x, depth + 1))).collect())),
        _ => t.clone(),
    }
}

fn assoc_value(p: &Prog, name: &str, rt: &Rt) -> Option<Ty> {
    if std::env::var("GAB_DEBUG").is_ok() {
        eprintln!(
            "assoc {name} bnd={:?}",
            rt.bnd.iter().map(|(k, v)| format!("{k}={}", v.as_ref().map(show).unwrap_or_default())).collect::<Vec<_>>()
        );
    }
    let concretes: Vec<Ty> = rt.bnd.iter().filter_map(|x| x.1.clone()).collect();
    if concretes.is_empty() {
        return None;
    }
    // `passes[T]` is a walk of its T and has no implementation declaration to unify
    // against; its associated element type is its argument.
    if name == "T" {
        for concrete in &concretes {
            let c = plain(concrete);
            if ntype(&c) == "passes" {
                if let Some(elem) = targs(&c).first() {
                    return Some(elem.clone());
                }
            }
        }
    }
    for idecl in p.decls_all().iter().filter(|d| &*d.kind == "interface" && d.gens.iter().any(|g| &*g.0 == name)) {
        if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!("assoc try interface {} gens={:?}", idecl.name, idecl.gens.iter().map(|g| g.0.to_string()).collect::<Vec<_>>());
        }
        let idi = p.decls_all().iter().position(|d| std::ptr::eq(d, idecl))?;
        // An implementation for this very type before any blanket: its method
        // signatures carry the interface argument substituted (Key[&[]u8] for
        // Short[N] answers &[]u8, where the blanket Key[T] for T would answer
        // the type itself). Take the type at the place the interface signature
        // mentions the associated name.
        fn mentions(t: &Ty, name: &str) -> bool {
            match &*plain(t) {
                Tk::G(g) => &**g == name,
                Tk::N(n, a, ..) => &**n == name || a.iter().any(|x| mentions(x, name)),
                Tk::R(_, x) | Tk::S(x) | Tk::D(x) | Tk::A(_, x) => mentions(x, name),
                Tk::Tup(v) => v.iter().any(|x| mentions(&x.1, name)),
                _ => false,
            }
        }
        for concrete in &concretes {
            let cn = ntype(&plain(concrete)).to_string();
            if cn.is_empty() {
                continue;
            }
            let self_name = |d: &Decl| -> String {
                let Some(sig) = &d.sig else { return String::new() };
                let Some((_, pt)) = sig.0.first() else { return String::new() };
                let mut x = plain(pt);
                while let Tk::R(_, y) = &*x {
                    x = plain(y);
                }
                ntype(&x).to_string()
            };
            for impl_di in p.decls_all().iter().enumerate().filter(|(_, d)| d.imp == Some(idi) && (&*d.owner == cn.as_str() || self_name(d) == cn)).map(|x| x.0) {
                let impld = p.d(impl_di);
                let Some(isig) = &impld.sig else { continue };
                let Some(self_ty) = isig.0.first().map(|x| x.1.clone()) else { continue };
                let mut self_deref = plain(&self_ty);
                while let Tk::R(_, y) = &*self_deref {
                    self_deref = plain(y);
                }
                let mut ubind: crate::vc::prog::Bind = Default::default();
                p.unify(&self_deref, &plain(concrete), &mut ubind);
                let bmap = bind_to_map(&ubind);
                for (fname, ifd) in &idecl.fns {
                    let Some(fsigi) = p.d(*ifd).sig.as_ref() else { continue };
                    let Some(fimpl) = p.decls_all().iter().find(|d| d.imp == Some(idi) && (&*d.owner == cn.as_str() || self_name(d) == cn) && &*d.name == &**fname && d.sig.is_some()) else { continue };
                    let fsig = fimpl.sig.as_ref().unwrap();
                    if mentions(&fsigi.1, name) {
                        return Some(subst(p, &fsig.1, &bmap));
                    }
                    for (ipt, fpt) in fsigi.0.iter().zip(fsig.0.iter()) {
                        if mentions(&ipt.1, name) {
                            return Some(subst(p, &fpt.1, &bmap));
                        }
                    }
                }
            }
        }
        if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!(
                "assoc interface {} idi={idi} impls={}",
                idecl.name,
                p.decls_all().iter().filter(|d| d.imp == Some(idi)).count()
            );
        }
        for impl_di in p.decls_all().iter().enumerate().filter(|(_, d)| d.imp == Some(idi)).map(|x| x.0) {
            if std::env::var("GAB_DEBUG").is_ok() {
                eprintln!("assoc impl {} owner={} sig={:?}", p.d(impl_di).name, p.d(impl_di).owner, p.d(impl_di).sig.as_ref().map(|s| s.0.iter().map(|x| show(&x.1)).collect::<Vec<_>>()));
            }
            let impld = p.d(impl_di);
            let Some(sig) = impld.sig.as_ref() else { continue };
            let Some(self_ty) = sig.0.first().map(|x| x.1.clone()) else { continue };
            let self_plain = plain(&self_ty);
            let self_deref = {
                let mut x = plain(&self_plain);
                while let Tk::R(_, y) = &*x {
                    x = plain(y);
                }
                x
            };
            for concrete in &concretes {
                let mut bind: crate::vc::prog::Bind = Default::default();
                p.unify(&self_deref, &plain(concrete), &mut bind);
                if let Some(v) = bind.get(name) {
                    return Some(v.clone());
                }
                // A blanket implementation: the associated type is the self type itself.
                if matches!(&*self_deref, Tk::G(_)) {
                    return Some(plain(concrete));
                }
                // An implementation for this very type: its associated type is the
                // type it implements for, unless a generic of the implementation
                // already named it (handled by unify above).
                if show(&plain(&subst(p, &self_deref, &bind_to_map(&bind)))) == show(&plain(concrete)) {
                    return Some(plain(concrete));
                }
            }
        }
    }
    None
}

fn bind_to_map(b: &crate::vc::prog::Bind) -> Bind {
    b.iter().map(|(k, v)| (k.to_string(), v.clone())).collect()
}

/// A rendered type with no generic or constant name left.
pub fn concrete(t: &Ty) -> bool {
    match &**t {
        Tk::G(_) => false,
        Tk::C(s) => s.parse::<i128>().is_ok() || !s.starts_with(|c: char| c.is_ascii_uppercase()),
        Tk::N(n, a, _, _) => {
            // A constant argument may stand as a name the texts resolve; numbers are fine either way here,
            // the array length check below decides.
            let _ = n;
            a.iter().all(concrete)
        }
        Tk::R(_, x) | Tk::S(x) | Tk::D(x) => concrete(x),
        Tk::A(n, x) => concrete(x) && (n.parse::<i128>().is_ok() || !n.starts_with('.')),
        Tk::Tup(v) => v.iter().all(|x| concrete(&x.1)),
        _ => true,
    }
}

pub fn is_agg(t: &Ty) -> bool {
    let t = plain(t);
    match &*t {
        Tk::A(..) | Tk::Tup(_) => true,
        Tk::N(n, ..) => {
            if is_int(n)
                || is_float(n)
                || matches!(
                    &**n,
                    "bool" | "unit" | "never" | "own" | "lent" | "common" | "pages" | "atomic" | "locked"
                        | "spin_locked" | "rw_locked" | "deadline" | "Instant" | "secret" | "register" | "started"
                        | "task" | "job_scope" | "copying" | "queue" | "ticket" | "moving" | "handle" | "slot"
                        | "window" | "space" | "memory" | "unwritten" | "appender" | "lane_id" | "group_id"
                        | "grid_id" | "subgroup_id" | "rank" | "group_memory" | "vec" | "item" | "drain" | "passes"
                )
            {
                return false;
            }
            tdecl(&t).is_some()
        }
        _ => false,
    }
}

/// The type behind `own`/`lent`/`common`, and whether the owner also carries a length.
pub fn held(t: &Ty) -> Option<(Ty, bool)> {
    let t = plain(t);
    if matches!(&*t, Tk::N(n, a, ..) if matches!(&**n, "own" | "lent" | "common") && !a.is_empty()) {
        let inner = targs(&t)[0].clone();
        let fat = matches!(&*plain(&inner), Tk::S(_))
            || ntype(&plain(&inner)) == "pages"
            || ntype(&plain(&inner)) == "unwritten";
        return Some((inner, fat));
    }
    None
}

/// Does a value of this type hold a handle that must be ended exactly once
/// (an owner, a loan address, a page, a task, ...), itself or in a part?
/// Used to tell a move of a whole value, which hands its handle on, from a
/// copy of plain data, which does not.
pub fn contains_handle(p: &Prog, t: &Ty) -> bool {
    fn go(p: &Prog, t: &Ty, seen: &mut Vec<usize>, depth: usize) -> bool {
        if depth > 24 {
            return false;
        }
        let t = plain(t);
        match &*t {
            Tk::R(..) => false,
            Tk::D(_) => true,
            Tk::S(_) => false,
            Tk::A(_, x) => go(p, x, seen, depth + 1),
            Tk::Tup(v) => v.iter().any(|(_, x)| go(p, x, seen, depth + 1)),
            Tk::N(n, a, d, _) => {
                if matches!(&**n, "own" | "lent" | "common" | "pages" | "unwritten" | "moving" | "link" | "ticket" | "started" | "task" | "copying" | "session" | "channel" | "slot" | "handle" | "job_scope" | "published" | "writer" | "reader" | "cursor") {
                    return true;
                }
                if a.iter().any(|x| go(p, x, seen, depth + 1)) {
                    return true;
                }
                let Some(di) = *d else { return false };
                if seen.contains(&di) {
                    return false;
                }
                seen.push(di);
                let hit = match &*p.d(di).kind {
                    "record" | "layout" => field_types(p, &t).map_or(false, |fs| fs.iter().any(|(_, x)| go(p, x, seen, depth + 1))),
                    "union" => case_types(p, &t).map_or(false, |cs| cs.iter().any(|(_, fs)| fs.iter().any(|(_, x)| go(p, x, seen, depth + 1)))),
                    _ => false,
                };
                seen.pop();
                hit
            }
            _ => false,
        }
    }
    go(p, t, &mut vec![], 0)
}

/// The optional of a held value stands as the held value itself: an owner
/// (or lent/common) is one address and never null, so null is `.none` and
/// no tag is stored. An owner of a slice keeps its length and is wider.
/// The checker lays these out the same way (sem `layout`); the two must
/// agree, and `size-fuzz` holds them to it.
pub fn nullable_optional(t: &Ty) -> bool {
    let t = plain(t);
    ntype(&t) == "optional" && targs(&t).first().is_some_and(|x| held(x).is_some())
}

/// A value that lives in storage and travels as a pointer to it.
pub fn is_storage(t: &Ty) -> bool {
    is_agg(t) || matches!(ntype(&plain(t)), "vec" | "group_memory" | "tile" | "view" | "offsets" | "passes")
}

pub fn is_pages(t: &Ty) -> bool {
    ntype(&plain(t)) == "pages"
}

/// A slice type, or `pages`, which travels as a slice ({ptr, len}) everywhere a slice does.
pub fn is_slice_like(t: &Ty) -> bool {
    matches!(&*plain(t), Tk::S(_)) || is_pages(t)
}

pub fn lock_kind(t: &Ty) -> Option<String> {
    let tp = plain(t);
    let n = ntype(&tp);
    if matches!(n, "locked" | "spin_locked" | "rw_locked") {
        Some(n.to_string())
    } else {
        None
    }
}

pub fn atomic_inner(t: &Ty) -> Option<Ty> {
    let t = plain(t);
    if ntype(&t) == "atomic" && !targs(&t).is_empty() {
        Some(targs(&t)[0].clone())
    } else {
        None
    }
}

pub fn mangle(s: &str) -> String {
    let mut out = String::new();
    let mut h: u64 = 1469598103934665603;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211);
    }
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
        if out.len() > 90 {
            break;
        }
    }
    format!("{out}_{:x}", h & 0xfffff)
}

pub fn align_up(x: u64, a: u64) -> u64 {
    if a == 0 {
        x
    } else {
        x.div_ceil(a) * a
    }
}

/// The constant value of an integer expression of the typed program, if it has one.
pub fn const_int(p: &Prog, e: &Ex, seen: &mut Vec<usize>) -> Option<i128> {
    match &e.k {
        K::Lit(kind, s, _) => match &**kind {
            "INT" | "CHAR" => s.replace('_', "").parse::<i128>().ok().or_else(|| s.replace('_', "").parse::<u128>().ok().map(|v| v as i128)),
            "true" | "bool" => Some(if &**s == "true" { 1 } else { 0 }),
            _ => None,
        },
        K::Un(o, a) if &**o == "-" => const_int(p, a, seen).map(|v| -v),
        K::Un(o, a) if &**o == "~" => const_int(p, a, seen).map(|v| !v),
        K::As(a, _) => const_int(p, a, seen),
        K::Gen(a, _) => const_int(p, a, seen),
        K::Bin(o, a, b) => {
            let (x, y) = (const_int(p, a, seen)?, const_int(p, b, seen)?);
            Some(match &**o {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => x.checked_div(y)?,
                "%" => x.checked_rem(y)?,
                "<<" => x.checked_shl(y as u32)?,
                ">>" => x.checked_shr(y as u32)?,
                "&" => x & y,
                "|" => x | y,
                "^" => x ^ y,
                _ => return None,
            })
        }
        K::Id(n) => {
            for (i, d) in p.decls_all().iter().enumerate() {
                if &*d.name == &**n && matches!(&*d.kind, "const" | "static") {
                    if seen.contains(&i) {
                        return None;
                    }
                    seen.push(i);
                    let v = d.val.as_ref().and_then(|x| const_int(p, x, seen));
                    seen.pop();
                    if v.is_some() {
                        return v;
                    }
                }
            }
            None
        }
        K::Call(c) if c.drv.as_ref().map(|s| &**s) == Some("size_of") || matches!(&c.f.k, K::Id(n) if &**n == "size_of") => None,
        _ => None,
    }
}

/// The length an array type stands for.
pub fn array_len(p: &Prog, n: &str) -> Option<u64> {
    if let Ok(v) = n.parse::<u64>() {
        return Some(v);
    }
    if let Some(Some(e)) = p.text_of(n) {
        let mut seen = vec![];
        if let Some(v) = const_int(p, &e, &mut seen) {
            return v.try_into().ok();
        }
    }
    // A constant of the library or the program by its name.
    for d in p.decls_all() {
        if &*d.name == n && matches!(&*d.kind, "const" | "static") {
            if let Some(v) = &d.val {
                let mut seen = vec![];
                if let Some(x) = const_int(p, v, &mut seen) {
                    return x.try_into().ok();
                }
            }
        }
    }
    // `cpu.most` is a bound-only constant (1..=4096): the count of processors
    // is a catalogue row the checker keeps symbolic, and the simulated
    // processor count of this compiler is the 4 of its cpu.count.
    if n == "cpu.most" {
        return Some(4);
    }
    // `cpu.vector_state_bytes` is likewise bound-only: the simulated
    // vector-state area here is the 512 bytes of an FXSAVE image.
    if n == "cpu.vector_state_bytes" {
        return Some(512);
    }
    // `module.NAME`: the constant of each module that is called so, where they all say the same.
    if let Some((m, k)) = n.rsplit_once('.') {
        let m = m.rsplit('.').next().unwrap_or(m);
        let mut found: Option<i128> = None;
        let mut same = true;
        for d in p.decls_all().iter().filter(|d| &*d.name == k && &*d.kind == "const") {
            let own = p.m(d.m).name.to_string();
            if own.rsplit('.').next() != Some(m) {
                continue;
            }
            let Some(x) = d.val.as_ref().and_then(|v| const_int(p, v, &mut vec![])) else { continue };
            same &= found.is_none_or(|y| y == x);
            found = Some(x);
        }
        if let (Some(x), true) = (found, same) {
            return x.try_into().ok();
        }
    }
    // An implemented constant `T.NAME`.
    if let Some((t, k)) = n.split_once('.') {
        for (tn, kk, e, _) in p.implconst_all() {
            if &**tn == t && &**kk == k {
                let mut seen = vec![];
                if let Some(x) = const_int(p, &e, &mut seen) {
                    return x.try_into().ok();
                }
            }
        }
    }
    None
}

pub fn const_of(p: &Prog, s: &str) -> Option<i128> {
    if let Ok(v) = s.parse::<i128>() {
        return Some(v);
    }
    if s.contains("high()") || s.contains("wide()") || s.contains("deep()") {
        // The shape a family multiplies at once, as the checker reads it without a GPU row.
        return Some(std::env::var("SHAPE").ok().and_then(|x| x.parse().ok()).unwrap_or(16));
    }
    if let Some(Some(e)) = p.text_of(s) {
        let mut seen = vec![];
        if let Some(v) = const_int(p, &e, &mut seen) {
            return Some(v);
        }
    }
    for d in p.decls_all() {
        if &*d.name == s && matches!(&*d.kind, "const" | "static") {
            if let Some(v) = &d.val {
                let mut seen = vec![];
                if let Some(x) = const_int(p, v, &mut seen) {
                    return Some(x);
                }
            }
        }
    }
    None
}

/// Can nobody write behind a `&` to this type? Only what is known to be plain says yes: numbers, arrays, borrows and owners (the pointer
/// itself), and records, layouts and unions of these. An atomic, a lock, a cell or a type of the language inside says no.
/// Whether `t` is a declared function type (`type Op = fn(..)`, a
/// bodyless fn declaration standing as a type, or a function name used
/// as a type): by the language (SYNTAX 7.5) a value of such a type
/// carries no names around it, so it travels as the single code
/// pointer, 8 bytes. The bare `function` type of an argument closure
/// (which may capture) is not this type and keeps the pair.
/// (speed10 point 3)
pub fn declared_fn_ty(p: &Prog, t: &Ty) -> bool {
    let t = plain(t);
    match &*t {
        Tk::X(k, _) => &**k == "fn",
        Tk::C(s) => &**s != "function" && !s.starts_with("literal_") && p.decls_all().iter().any(|d| &*d.name == &**s && &*d.kind == "fn"),
        Tk::N(_, _, Some(di), _) => {
            let d = p.d(*di);
            // A parameterized fn-type alias (`type Turn[A, B] = fn(..)`) is a
            // bound for generic parameters (SYNTAX 7.5, function as argument):
            // values formed for it are the closure's own type, captures and
            // all. Only a closed alias is a declared fn type.
            (&*d.kind == "fn" && d.body.is_none() && d.sig.is_some())
                || (&*d.kind == "type"
                    && d.fields.is_empty()
                    && d.gens.is_empty()
                    && p.decls_all().iter().any(|x| &*x.kind == "fn" && &*x.name == &*d.name && x.m == d.m && x.sig.is_some()))
        }
        _ => false,
    }
}

pub fn still(p: &Prog, t: &Ty, depth: usize) -> bool {
    let t = plain(t);
    let all = |xs: &mut dyn Iterator<Item = Ty>| { let mut ok = true; for x in xs { ok = ok && still(p, &x, depth + 1); } ok };
    depth < 40
        && match &*t {
            Tk::R(..) => true,
            Tk::A(_, x) => still(p, x, depth + 1),
            Tk::N(n, a, d, _) => {
                if is_int(n) || matches!(&**n, "bool" | "unit" | "f16" | "bf16" | "f32" | "f64" | "own") {
                    return true;
                }
                if matches!(&**n, "be" | "le" | "secret" | "optional" | "vec") && !a.is_empty() {
                    return still(p, &a[0], depth + 1);
                }
                let Some(di) = d else { return false };
                let decl = p.d(*di);
                match &*decl.kind {
                    "record" | "layout" => all(&mut decl.fields.iter().map(|(_, f)| subst_field(p, *di, f, a))),
                    "union" => all(&mut decl.cases.iter().flat_map(|(_, fs)| fs.iter().map(|(_, f)| subst_field(p, *di, f, a)))),
                    _ => false,
                }
            }
            _ => false,
        }
}


/// The multiple of bytes at which `@align(n)` lets a value of the type begin; 1 where nothing is said.
pub fn stated_align(attrs: &[std::sync::Arc<str>]) -> u64 {
    attrs.iter().filter_map(|a| a.strip_prefix("align.")?.replace('_', "").parse().ok()).filter(|n: &u64| n.is_power_of_two()).max().unwrap_or(1)
}

/// Size and alignment of a type, when both are known at compile time.
pub fn size_align(p: &Prog, t: &Ty, depth: usize) -> Option<(u64, u64)> {
    if depth > 40 {
        return None;
    }
    let t = plain(t);
    let sa = |x: &Ty| size_align(p, x, depth + 1);
    Some(match &*t {
        Tk::N(n, a, d, _) => {
            let w = width(n);
            if is_int(n) {
                (w.div_ceil(8) as u64, (w.div_ceil(8) as u64).min(16))
            } else if &**n == "bool" || &**n == "unit" || &**n == "never" {
                (1, 1)
            } else if &**n == "f32" {
                (4, 4)
            } else if &**n == "f64" {
                (8, 8)
            } else if &**n == "f16" || &**n == "bf16" {
                (2, 2)
            } else if matches!(&**n, "own" | "lent" | "common") {
                let inner = &a[0];
                if ntype(&plain(inner)) == "unwritten" {
                    (24, 8)
                } else if matches!(&*plain(inner), Tk::S(_)) || ntype(&plain(inner)) == "pages" {
                    (16, 8)
                } else {
                    (8, 8)
                }
            } else if &**n == "device_part" {
                (16, 8)
            } else if &**n == "device_address" {
                (8, 8)
            } else if &**n == "pages" {
                (16, 8)
            } else if &**n == "optional" && a.first().is_some_and(|x| held(x).is_some()) {
                sa(&a[0])?
            } else if &**n == "atomic" {
                // A 16-byte element is accessed as one i128 word (a cmpxchg16b
                // on a plain machine), which faults unless the place is
                // 16-byte aligned: the atomic's alignment is 16 then, whatever
                // the element's own alignment is.
                sa(&a[0]).map(|(s, al)| {
                    let al = if s == 16 { 16 } else { al };
                    (align_up(s, al), al)
                })?
            } else if lock_kind(&t).is_some() {
                let (s, al) = sa(&a[0])?;
                let al = al.max(4);
                (align_up(4, al) + s, al)
            } else if matches!(&**n, "started" | "task" | "job_scope" | "copying" | "queue" | "ticket" | "moving" | "session" | "link" | "channel" | "handle" | "slot" | "published" | "writer" | "retired" | "reader" | "cursor" | "per_context" | "per_cpu" | "chain" | "linked" | "window" | "space" | "memory" | "party" | "level" | "key" | "sealer" | "Sealer" | "Opener" | "session_secret" | "device" | "register_file" | "code" | "fiber" | "execution" | "cpu" | "interrupt" | "timer" | "power" | "counter" | "debug" | "trace" | "firmware" | "bus" | "attest" | "protected") {
                (8, 8)
            } else if &**n == "deadline" || &**n == "Instant" {
                (8, 8)
            } else if &**n == "group_memory" {
                // An array of the element.
                let len = array_len(p, &show(&a[1]))?;
                let (s, al) = sa(&a[0])?;
                (len * s, al)
            } else if &**n == "vec" {
                let len = const_of(p, &show(&a[1]))?;
                let (s, al) = sa(&a[0])?;
                (len as u64 * s, al.max(1))
            } else if &**n == "appender" {
                (32, 8)
            } else if matches!(&**n, "lane_id" | "group_id" | "grid_id" | "subgroup_id") {
                (64, 8)
            } else if &**n == "rank" {
                (16, 8)
            } else if &**n == "unwritten" {
                (24, 8)
            } else if &**n == "view" {
                let r = a.get(1).and_then(|x| const_of(p, &show(x))).unwrap_or(0);
                (8 + 16 * r as u64, 8)
            } else if &**n == "tile" {
                if a.len() >= 3 {
                    let rows = const_of(p, &show(&a[1]))?;
                    let cols = const_of(p, &show(&a[2]))?;
                    let (s, al) = sa(&a[0])?;
                    (rows as u64 * cols as u64 * s, al)
                } else {
                    return None;
                }
            } else if &**n == "offsets" {
                (16, 8)
            } else if &**n == "passes" {
                (32, 8)
            } else if &**n == "item" {
                (8, 8)
            } else if &**n == "matrix" || &**n == "texture" {
                return None;
            } else if let Some(di) = d {
                let decl = p.d(*di);
                if &*decl.kind == "union" {
                    let mut best = (1u64, 1u64); // an empty case payload is i8
                    for (_, fs) in &decl.cases {
                        let mut off = 0u64;
                        let mut al = 1u64;
                        for (_, f) in fs {
                            let f = subst_field(p, *di, f, a);
                            let (s, a2) = sa(&f)?;
                            al = al.max(a2);
                            off = align_up(off, a2) + s;
                        }
                        if fs.is_empty() {
                            off = 1;
                        }
                        best.0 = best.0.max(align_up(off, al));
                        best.1 = best.1.max(al);
                    }
                    let al = best.1.max(4);
                    let total = align_up(4, al) + best.0;
                    (align_up(total, al), al)
                } else if &*decl.kind == "layout" {
                    if let Some(sz) = layout_byte_size(p, &t) {
                        (sz, 1)
                    } else if decl.fields.is_empty() {
                        (1, 1)
                    } else {
                        let mut off = 0u64;
                        let mut al = 1u64;
                        for (_, f) in &decl.fields {
                            let f = subst_field(p, *di, f, a);
                            let (s, a2) = sa(&f)?;
                            al = al.max(a2);
                            off = align_up(off, a2) + s;
                        }
                        (align_up(off, al), al)
                    }
                } else if &*decl.kind == "record" {
                    if decl.fields.is_empty() {
                        (1, 1)
                    } else {
                        let mut off = 0u64;
                        let mut al = stated_align(&decl.attrs);
                        let mut last_size = 0u64;
                        for (_, f) in &decl.fields {
                            let f = subst_field(p, *di, f, a);
                            let (s, a2) = sa(&f)?;
                            al = al.max(a2);
                            off = align_up(off, a2) + s;
                            last_size = s;
                        }
                        let total = match decl.last {
                            Some(last) => (last as u64) + last_size,
                            None => off,
                        };
                        (align_up(total, al), al)
                    }
                } else if &*decl.kind == "interface" {
                    (16, 8)
                } else if &*decl.kind == "type" {
                    // A parameterized fn-type alias is a generic bound: its
                    // values are the closure pair (16, 8), as in llty.
                    if !decl.gens.is_empty() {
                        if let Some(inner) = &decl.ty {
                            let inner = subst_field(p, *di, inner, a);
                            let ip = plain(&inner);
                            let fn_inner = matches!(&*ip, Tk::X(k, _) if &**k == "fn")
                                || matches!(&*ip, Tk::C(s) if &**s != "function" && !s.starts_with("literal_") && p.decls_all().iter().any(|x| &*x.name == &**s && &*x.kind == "fn"));
                            if fn_inner {
                                return Some((16, 8));
                            }
                        }
                    }
                    // A type alias stands for its type (`type Apply = fn(..)` is
                    // the {ptr, ptr} pair), as in llty; without this arm every
                    // record holding an aliased fn has no size and its copies
                    // silently vanish.
                    match &decl.ty {
                        Some(inner) => {
                            let inner = subst_field(p, *di, inner, a);
                            sa(&inner)?
                        }
                        None => {
                            let has_stub = p.decls_all().iter().any(|x| &*x.kind == "fn" && &*x.name == &*decl.name && x.m == decl.m && x.sig.is_some());
                            if has_stub {
                                (8, 8)
                            } else {
                                return None;
                            }
                        }
                    }
                } else {
                    return None;
                }
            } else if &**n == "secret" && !a.is_empty() {
                return size_align(p, &a[0], depth + 1);
            } else if matches!(&**n, "be" | "le") && !a.is_empty() {
                return size_align(p, &a[0], depth + 1);
            } else {
                return None;
            }
        }
        Tk::R(_, x) => {
            if is_slice_like(x) {
                (16, 8)
            } else {
                (8, 8)
            }
        }
        Tk::S(_) => (16, 8),
        Tk::D(_) => (16, 8),
        Tk::A(n, x) => {
            let len = array_len(p, n)?;
            let (s, al) = sa(x)?;
            (len * s, al)
        }
        Tk::Tup(v) => {
            let mut off = 0u64;
            let mut al = 1u64;
            for (_, f) in v {
                let (s, a2) = sa(f)?;
                al = al.max(a2);
                off = align_up(off, a2) + s;
            }
            (align_up(off, al.max(1)), al.max(1))
        }
        Tk::Lit => (8, 8),
        Tk::Any => (8, 8),
        Tk::C(s) => {
            // The bare `function` (a may-capture argument closure) is the
            // pair; a declared fn type standing by its name is one pointer.
            if &**s == "function" || s.starts_with("literal_") {
                return Some((16, 8));
            }
            if p.decls_all().iter().any(|d| &*d.name == &**s && &*d.kind == "fn") {
                return Some((8, 8));
            }
            let v = const_of(p, s)?;
            (16, 8).max((0, v as u64))
        }
        Tk::X(k, s) if &**k == "fn" => (8, 8),
        _ => return None,
    })
}

/// A record field with the declaration's parameters bound by the type's arguments.
pub fn subst_field(p: &Prog, di: usize, f: &Ty, args: &[Ty]) -> Ty {
    let decl = p.d(di);
    let mut b: Bind = HashMap::new();
    for ((g, _), a) in decl.gens.iter().zip(args) {
        b.insert(g.to_string(), a.clone());
    }
    subst(p, f, &b)
}

/// The argument tuple of a `NotStarted[F, ...]`: the entry's parameters in
/// order, a reference parameter taking the type the failure type stores for
/// it (the types behind the borrows, in order). The typed program types the
/// `arguments` field as `any`; this names what stands there.
pub fn started_arguments_ty(p: &Prog, t: &Ty) -> Option<Ty> {
    let t = plain(t);
    if ntype(&t) != "NotStarted" {
        return None;
    }
    let args = targs(&t);
    let ename = match &*plain(args.first()?) {
        Tk::C(s) | Tk::X(_, s) => s.to_string(),
        Tk::N(n, ..) => n.to_string(),
        _ => return None,
    };
    let di = p
        .decls_all()
        .iter()
        .position(|d| &*d.name == ename && &*d.kind == "fn")?;
    let sig = p.d(di).sig.as_ref()?;
    let mut behind = args.iter().skip(1);
    let mut parts: Vec<(Str, Ty)> = vec![];
    for (n, pt) in &sig.0 {
        let pt = if matches!(&*plain(pt), Tk::R(..)) {
            behind.next().cloned().unwrap_or_else(|| pt.clone())
        } else {
            pt.clone()
        };
        parts.push((n.clone(), pt));
    }
    Some(Arc::new(Tk::Tup(parts)))
}

pub fn field_types(p: &Prog, t: &Ty) -> Option<Vec<(String, Ty)>> {
    let t = plain(t);
    let di = tdecl(&t)?;
    let decl = p.d(di);
    if &*decl.kind == "record" || &*decl.kind == "layout" {
        Some(decl.fields.iter().map(|(n, f)| (n.to_string(), subst_field(p, di, f, targs(&t)))).collect())
    } else {
        None
    }
}

pub fn case_types(p: &Prog, t: &Ty) -> Option<Vec<(String, Vec<(String, Ty)>)>> {
    let t = plain(t);
    let di = tdecl(&t)?;
    let decl = p.d(di);
    if &*decl.kind == "union" {
        Some(
            decl.cases
                .iter()
                .map(|(n, fs)| {
                    (
                        n.to_string(),
                        fs.iter().map(|(fn_, f)| (fn_.to_string(), subst_field(p, di, f, targs(&t)))).collect(),
                    )
                })
                .collect(),
        )
    } else {
        None
    }
}

/// Evaluate a constant offset expression of a layout declaration.
fn eval_offset(p: &Prog, e: &Ex, bind: &Bind, module: usize, depth: usize) -> Option<i128> {
    if depth > 16 {
        return None;
    }
    match &e.k {
        K::Lit(kind, s, _) if &**kind == "INT" => s.replace('_', "").parse::<i128>().ok(),
        K::Id(n) => {
            if let Some(t) = bind.get(&**n) {
                let t = plain(t);
                if let Tk::C(s) = &*t {
                    if let Ok(v) = s.replace('_', "").parse::<i128>() {
                        return Some(v);
                    }
                    return const_of(p, s).map(|v| v as i128);
                }
            }
            // A constant of the declaration's own module first: names repeat across modules.
            if let Some(Ent::D(di)) = p.find(module, n) {
                if let Some(val) = &p.d(di).val {
                    if let Some(v) = eval_offset(p, val, bind, module, depth + 1) {
                        return Some(v);
                    }
                }
            }
            if let Some(v) = const_of(p, n) {
                return Some(v as i128);
            }
            // A constant of the program, through its own declaration.
            for d in p.decls_all() {
                if &*d.name == &**n && matches!(&*d.kind, "const" | "static") {
                    if let Some(val) = &d.val {
                        return eval_offset(p, val, bind, module, depth + 1);
                    }
                }
            }
            None
        }
        K::Bin(op, a, b) => {
            let x = eval_offset(p, a, bind, module, depth + 1)?;
            let y = eval_offset(p, b, bind, module, depth + 1)?;
            match &**op {
                "+" => x.checked_add(y),
                "-" => x.checked_sub(y),
                "*" => x.checked_mul(y),
                "/" => x.checked_div(y),
                "%" => x.checked_rem(y),
                "<<" => x.checked_shl(y as u32),
                ">>" => x.checked_shr(y as u32),
                "&" => Some(x & y),
                "|" => Some(x | y),
                "^" => Some(x ^ y),
                _ => None,
            }
        }
        K::Un(op, a) => {
            let x = eval_offset(p, a, bind, module, depth + 1)?;
            match &**op {
                "-" => x.checked_neg(),
                "~" => Some(!x),
                _ => None,
            }
        }
        K::As(a, _) => eval_offset(p, a, bind, module, depth + 1),
        K::Gen(a, _) => eval_offset(p, a, bind, module, depth + 1),
        K::Call(c) => {
            // `size_of::[T]()`
            if let K::Gen(inner, gs) = &c.f.k {
                if matches!(&inner.k, K::Id(n) if &**n == "size_of") {
                    if let Some(Some(gt)) = gs.first() {
                        let gt = subst(p, gt, bind);
                        return size_align(p, &gt, 0).map(|x| x.0 as i128);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

/// The byte offset of each field of a layout type, when every field writes one and each
/// evaluates under the type's arguments. A layout fixes every byte (SYNTAX 6.6).
pub fn layout_offsets(p: &Prog, t: &Ty) -> Option<Vec<i64>> {
    let t = plain(t);
    let di = tdecl(&t)?;
    let decl = &p.d(di);
    if &*decl.kind != "layout" || decl.field_at.len() != decl.fields.len() || decl.fields.is_empty() {
        return None;
    }
    let mut bind: Bind = Bind::new();
    for ((g, _), a) in decl.gens.iter().zip(targs(&t).iter()) {
        bind.insert(g.to_string(), a.clone());
    }
    let mut out = Vec::with_capacity(decl.field_at.len());
    for at in &decl.field_at {
        let e = at.as_ref()?;
        let v = eval_offset(p, e, &bind, decl.m, 0)?;
        out.push(i64::try_from(v).ok()?);
    }
    if std::env::var("GAB_DEBUG").is_ok() && &*decl.name == "Entry" {
        eprintln!("layout_offsets Entry = {out:?}");
    }
    Some(out)
}

/// The coded type of a union field in a layout, where its cases carry codes: the field
/// holds the code, of the code type's width.
pub fn coded_union_code(p: &Prog, t: &Ty) -> Option<Ty> {
    let t = plain(t);
    let di = tdecl(&t)?;
    let decl = &p.d(di);
    if &*decl.kind == "union" && decl.ty.is_some() && !decl.codes.is_empty() {
        return decl.ty.clone();
    }
    None
}

/// The size in bytes of one layout field as stored: a coded union by its code width, a
/// device part by its two words, anything else by its own size.
pub fn layout_field_size(p: &Prog, t: &Ty) -> Option<u64> {
    if let Some(code) = coded_union_code(p, t) {
        return size_align(p, &code, 0).map(|x| x.0);
    }
    size_align(p, t, 0).map(|x| x.0)
}

/// The total size of a byte-exact layout: `@size` where written, else the end of its
/// last field.
pub fn layout_byte_size(p: &Prog, t: &Ty) -> Option<u64> {
    let offsets = layout_offsets(p, t)?;
    let di = tdecl(&plain(t))?;
    let decl = &p.d(di);
    if let Some(stated) = decl.stated {
        return Some(stated as u64);
    }
    let fields = field_types(p, t)?;
    let mut end = 0u64;
    for (i, (_, fty)) in fields.iter().enumerate() {
        let sz = layout_field_size(p, fty)?;
        end = end.max(offsets[i] as u64 + sz);
    }
    Some(end)
}

/// Which field of a case each part of its pattern stands for. A name leads to its field; a part without one takes the
/// field of the name that it binds, else the next field that is still free.
pub fn case_places(fields: &[(String, Ty)], parts: &[(Option<Str>, Bd)]) -> Vec<Option<usize>> {
    let of = |n: &str| fields.iter().position(|(f, _)| f == n);
    let mut claimed = vec![false; fields.len()];
    for i in parts.iter().filter_map(|(n, _)| n.as_ref().and_then(|n| of(n))) {
        claimed[i] = true;
    }
    let mut all = vec![];
    for (pos, (n, bound)) in parts.iter().enumerate() {
        let i = match (n, bound) {
            (Some(n), _) => of(n),
            (None, Bd::V(n)) if of(n).is_some_and(|j| !claimed[j]) => of(n),
            _ => (pos..fields.len()).find(|&j| !claimed[j]).or_else(|| (0..fields.len()).find(|&j| !claimed[j])),
        };
        if let Some(i) = i {
            claimed[i] = true;
        }
        all.push(i);
    }
    all
}
