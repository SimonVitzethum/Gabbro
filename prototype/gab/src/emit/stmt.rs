//! Statements, exits, defers, loops, matches.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::expr::*;
use super::types::*;
use super::val::*;
use crate::vc::prog::*;

pub fn compile_block(f: &mut FnCtx, b: &Blk) -> R<()> {
    f.push_scope();
    let depth = f.depth;
    let r = compile_stmts(f, b);
    if !f.dead {
        let _ = r;
        run_defers_depth(f, depth, false);
    }
    f.pop_scope();
    r
}

fn compile_stmts(f: &mut FnCtx, b: &Blk) -> R<()> {
    let mut idx = 0usize;
    while idx < b.len() {
        if f.dead {
            break;
        }
        let s = &b[idx];
        // `let x = match ...` stands as a bare let followed by the match assigning x
        // in each arm; take x's type from the first such assignment.
        if let Sk::Let(bd, None, None, End::None) = &s.k {
            if let Bd::V(name) = bd {
                if let Some(next) = b.get(idx + 1) {
                    let found = match &next.k {
                        Sk::Match(_, arms) => arms.iter().find_map(|(_, blk)| assigned_ty(blk, name)),
                        Sk::If(_, a, e) => assigned_ty(a, name).or_else(|| e.as_ref().and_then(|e| assigned_ty(e, name))),
                        Sk::Assign(p, _, v, _) => {
                            if let K::Id(n) = &p.k {
                                if &**n == &**name { v.ty.clone() } else { None }
                            } else { None }
                        }
                        _ => None,
                    };
                    if let Some(t) = found {
                        let ty = Some(t);
                        stmt_let(f, s, bd, &ty, &None, &End::None)?;
                        idx += 1;
                        continue;
                    }
                }
            }
        }
        compile_stmt(f, s)?;
        idx += 1;
    }
    Ok(())
}

fn assigned_ty(b: &Blk, name: &str) -> Option<Ty> {
    for s in b.iter() {
        match &s.k {
            Sk::Assign(p, _, v, _) => {
                if let K::Id(n) = &p.k {
                    if &**n == name {
                        return v.ty.clone();
                    }
                }
            }
            Sk::Block(inner) => {
                if let Some(t) = assigned_ty(inner, name) {
                    return Some(t);
                }
            }
            Sk::If(_, a, e) => {
                if let Some(t) = assigned_ty(a, name) {
                    return Some(t);
                }
                if let Some(e) = e {
                    if let Some(t) = assigned_ty(e, name) {
                        return Some(t);
                    }
                }
            }
            Sk::Match(_, arms) => {
                for (_, blk) in arms {
                    if let Some(t) = assigned_ty(blk, name) {
                        return Some(t);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// The values a defer body names from outside itself, in the typed program
/// the emitter walks: every variable it uses, less the names it binds
/// itself. This mirrors `pass::bor::defer_roots` over the checker's trees
/// (the two tree shapes differ; the definition is the same), and the
/// decision at an exit is the borrow pass's `defer_else_decision` in both.
fn defer_roots_vc(b: &Blk) -> Vec<crate::base::name::Name> {
    use crate::base::name::name;
    fn binds(bd: &Bd, into: &mut Vec<crate::base::name::Name>) {
        match bd {
            Bd::V(n) => into.push(name(n)),
            Bd::Tup(ps) => ps.iter().for_each(|p| binds(p, into)),
            Bd::Skip => {}
        }
    }
    fn expr(e: &Ex, into: &mut Vec<crate::base::name::Name>) {
        match &e.k {
            K::Id(n) => into.push(name(n)),
            K::Lit(..) | K::Dot(_) | K::Uninit => {}
            K::Arr(es) => es.iter().for_each(|x| expr(x, into)),
            K::Rep(a, b) => { expr(a, into); expr(b, into); }
            K::Un(_, a) | K::As(a, _) | K::Try(a) => expr(a, into),
            K::Bin(_, a, b) | K::Rng(_, a, b) | K::Orelse(a, b) => { expr(a, into); expr(b, into); }
            K::Gen(a, _) => expr(a, into),
            K::Fld(a, _) => expr(a, into),
            K::Idx(a, b) => { expr(a, into); expr(b, into); }
            K::Idxn(a, bs) => { expr(a, into); bs.iter().for_each(|x| expr(x, into)); }
            K::Quant(_, _, a, b) | K::Sum(_, a, b) => { expr(a, into); expr(b, into); }
            K::Lend(a, b, c) => { expr(a, into); expr(b, into); expr(c, into); }
            K::Call(c) => {
                expr(&c.f, into);
                if let Some(r) = &c.recv { expr(r, into); }
                c.a.iter().for_each(|(_, x)| expr(x, into));
            }
        }
    }
    fn end(e: &End, into: &mut Vec<crate::base::name::Name>) {
        match e {
            End::None => {}
            End::Val(x) => expr(x, into),
            End::Block(_, b) => blk(b, into),
        }
    }
    fn blk(b: &Blk, into: &mut Vec<crate::base::name::Name>) {
        for s in b.iter() {
            stmt(s, into);
        }
    }
    fn stmt(s: &S, into: &mut Vec<crate::base::name::Name>) {
        match &s.k {
            Sk::Let(_, _, v, e) => {
                if let Some(x) = v { expr(x, into); }
                end(e, into);
            }
            Sk::Assign(p, _, v, e) => { expr(p, into); expr(v, into); end(e, into); }
            Sk::Expr(x, e) => { expr(x, into); end(e, into); }
            Sk::Assert(x) => expr(x, into),
            Sk::Defer(b, _) => blk(b, into),
            Sk::Block(b) => blk(b, into),
            Sk::Return(v, e, err, parts) => {
                if let Some(x) = v { expr(x, into); }
                end(e, into);
                if let Some(x) = err { expr(x, into); }
                if let Some(ps) = parts { ps.iter().for_each(|(_, x)| expr(x, into)); }
            }
            Sk::Break(_) | Sk::Continue(_) => {}
            Sk::If(c, a, e) | Sk::When(c, a, e) => {
                expr(c, into);
                blk(a, into);
                if let Some(x) = e { blk(x, into); }
            }
            Sk::Match(x, arms) => {
                expr(x, into);
                for (_, b) in arms { blk(b, into); }
            }
            Sk::With(guards, b, e) => {
                guards.iter().for_each(|(_, x)| expr(x, into));
                blk(b, into);
                if let Some(x) = e { blk(x, into); }
            }
            Sk::Loop(l) => {
                l.cl.iter().for_each(|(_, x)| expr(x, into));
                if let Some(x) = &l.c { expr(x, into); }
                if let Some(x) = &l.src { expr(x, into); }
                blk(&l.b, into);
                if let Some(x) = &l.e { blk(x, into); }
            }
        }
    }
    fn inner(s: &S, into: &mut Vec<crate::base::name::Name>) {
        match &s.k {
            Sk::Let(bd, ..) => binds(bd, into),
            Sk::Loop(l) => {
                if let Some(bd) = &l.v { binds(bd, into); }
                if let Some(n) = &l.n { into.push(name(n)); }
            }
            Sk::Match(_, arms) => {
                for (pats, _) in arms {
                    for p in pats {
                        if let Pat::Case(_, parts) = p {
                            parts.iter().for_each(|(_, bd)| binds(bd, into));
                        }
                    }
                }
            }
            Sk::With(guards, ..) => guards.iter().filter_map(|g| g.0.as_ref()).for_each(|n| into.push(name(n))),
            _ => {}
        }
    }
    let mut used = vec![];
    blk(b, &mut used);
    let mut bound = vec![];
    fn walk_inner(b: &Blk, into: &mut Vec<crate::base::name::Name>) {
        for s in b.iter() {
            inner(s, into);
            match &s.k {
                Sk::Block(x) | Sk::Defer(x, _) => walk_inner(x, into),
                Sk::If(_, a, e) | Sk::When(_, a, e) => {
                    walk_inner(a, into);
                    if let Some(x) = e { walk_inner(x, into); }
                }
                Sk::Match(_, arms) => arms.iter().for_each(|(_, x)| walk_inner(x, into)),
                Sk::With(_, x, e) => {
                    walk_inner(x, into);
                    if let Some(y) = e { walk_inner(y, into); }
                }
                Sk::Loop(l) => {
                    walk_inner(&l.b, into);
                    if let Some(x) = &l.e { walk_inner(x, into); }
                }
                Sk::Let(_, _, _, e) | Sk::Assign(_, _, _, e) | Sk::Expr(_, e) | Sk::Return(_, e, _, _) => {
                    if let End::Block(_, x) = e { walk_inner(x, into); }
                }
                _ => {}
            }
        }
    }
    walk_inner(b, &mut bound);
    let bound: std::collections::BTreeSet<_> = bound.into_iter().collect();
    used.into_iter().filter(|n| !bound.contains(n)).collect::<std::collections::BTreeSet<_>>().into_iter().collect()
}

/// A whole value stands in a by-value place: if it is a variable a standing
/// `defer else` names, and its type holds a handle, the value is handed on
/// here. Mark it, beside that defer, as handed on on this way. Borrows and
/// plain data are not handed on and mark nothing.
/// The place a move of `e` leaves, taken before `e` is evaluated: the
/// binding of its root name, with that binding's type and whether the
/// binding holds a labelled value (13.1).
pub fn move_root(f: &FnCtx, e: &Ex) -> Option<(Ty, String, bool)> {
    let root = match &e.k {
        K::Id(n) => Some(n.clone()),
        K::Gen(a, _) => match &a.k {
            K::Id(n) => Some(n.clone()),
            _ => None,
        },
        _ => None,
    }?;
    let b = f.lookup(&root)?;
    let labelled = f.cx.binding_labelled(f.info.decl, &root, &b.ty);
    Some((b.ty, b.place, labelled))
}

/// Overwrite a place its labelled value leaves: the end of a labelled value
/// erases it (13.1). Callers decide from the checked types that the place
/// is labelled, so a type without a label emits nothing and code without
/// labels stays byte for byte the same.
pub fn scrub_place(f: &mut FnCtx, ty: &Ty, place: &str) {
    if let Some((size, _)) = size_align(&f.cx.p, &plain(ty), 0) {
        if size > 0 {
            f.emit(format!("call void @llvm.memset.p0.i64(ptr {place}, i8 0, i64 {size}, i1 false)"));
        }
    }
}

/// Scrub the place a move left, when the moved binding is labelled, the
/// moved type holds a handle and so is moved rather than copied, and the
/// value did not land back in that place.
pub fn scrub_after_move(f: &mut FnCtx, src: &Option<(Ty, String, bool)>, dest: &str) {
    if let Some((ty, place, labelled)) = src {
        if *labelled && place != dest && contains_handle(&f.cx.p, &plain(ty)) {
            scrub_place(f, ty, place);
        }
    }
}

/// Overwrite every labelled place in scope, before a call that never
/// returns: no end of theirs runs after it. Places handed to the call as
/// arguments (`except`) are the callee's to end, not the caller's.
pub fn scrub_labelled_locals(f: &mut FnCtx, except: &std::collections::HashSet<String>) {
    let mut slots: Vec<(Ty, String)> = vec![];
    for s in &f.scopes {
        for (name, b) in s.iter() {
            if f.cx.binding_labelled(f.info.decl, name, &b.ty) && !except.contains(&b.place) && !slots.iter().any(|x| x.1 == b.place) {
                slots.push((b.ty.clone(), b.place.clone()));
            }
        }
    }
    for (ty, place) in slots {
        scrub_place(f, &ty, &place);
    }
}

pub fn note_move(f: &mut FnCtx, e: &Ex) {
    if f.defers.iter().all(|d| d.flags.is_empty()) {
        return;
    }
    let root = match &e.k {
        K::Id(n) => Some(n.clone()),
        K::Gen(a, _) => match &a.k {
            K::Id(n) => Some(n.clone()),
            _ => None,
        },
        _ => None,
    };
    let Some(root) = root else { return };
    let ty = e.ty.clone().map(|t| f.subst(&t)).or_else(|| f.lookup(&root.to_string()).map(|b| b.ty));
    let Some(ty) = ty else { return };
    let ty = plain(&ty);
    if matches!(&*ty, Tk::R(..)) || !contains_handle(&f.cx.p, &ty) {
        return;
    }
    let root = crate::base::name::name(&root);
    let slots: Vec<String> = f
        .defers
        .iter()
        .filter_map(|d| d.roots.iter().position(|r| *r == root).map(|i| d.flags[i].clone()))
        .collect();
    for slot in slots {
        f.emit(format!("store i8 1, ptr {slot}"));
    }
}

/// Run one defer at an exit, unless it is a `defer else` at a failing exit
/// on a way where one of its values was handed on since it stood. There the
/// body does not run: the borrow pass's decision for that exit is
/// `Skipped` where all its values were handed on (and `Refused` where only
/// some were, which an accepted program never reaches). The handed-on marks
/// are runtime bytes, one per value, so a way that handed a value on in one
/// arm and fails after the arms meet still skips the body on that way.
fn run_defer_maybe(f: &mut FnCtx, d: &Defer, failing: bool) {
    if d.on_error && !failing {
        return;
    }
    if d.on_error && failing && !d.roots.is_empty() {
        let mut still: Option<String> = None;
        for slot in &d.flags {
            let v = f.ins(&format!("load i8, ptr {slot}"));
            let z = f.ins(&format!("icmp eq i8 {v}, 0"));
            still = Some(match still {
                None => z,
                Some(a) => f.ins(&format!("and i1 {a}, {z}")),
            });
        }
        if let Some(still) = still {
            let run_bb = f.new_bb("deferelse");
            let done_bb = f.new_bb("deferelse-done");
            f.cbr(&still, &run_bb, &done_bb);
            f.start_bb(&run_bb);
            run_one_defer(f, d);
            if !f.dead {
                f.br(&done_bb);
            }
            f.start_bb(&done_bb);
            return;
        }
    }
    run_one_defer(f, d);
}

/// Run the defers registered at exactly `depth` (the fallthrough of their block).
pub fn run_defers_depth(f: &mut FnCtx, depth: usize, failing: bool) {
    let pending: Vec<Defer> = f.defers.iter().filter(|d| d.depth == depth).cloned().collect();
    f.defers.retain(|d| d.depth != depth);
    for d in pending.iter().rev() {
        run_defer_maybe(f, d, failing);
        if f.dead {
            break;
        }
    }
}

/// Run every defer deeper than `depth` (an exit crossing them).
pub fn run_defers(f: &mut FnCtx, depth: usize, failing: bool) {
    let pending: Vec<Defer> = f.defers.iter().filter(|d| d.depth > depth).cloned().collect();
    for d in pending.iter().rev() {
        run_defer_maybe(f, d, failing);
        if f.dead {
            break;
        }
    }
}

fn run_one_defer(f: &mut FnCtx, d: &Defer) {
    if d.reader_exit {
        f.emit("call void @gab_reader_exit()".into());
        return;
    }
    if let Some((place, _)) = &d.unlock {
        let fun = match d.rw_mode {
            1 => "@gab_rw_read_unlock",
            2 => "@gab_rw_write_unlock",
            _ => "@gab_unlock",
        };
        f.emit(format!("call void {fun}(ptr {place})"));
        return;
    }
    if let Some(b) = &d.block {
        let b = b.clone();
        let _ = compile_block(f, &b);
    }
}

pub fn fail_exit(f: &mut FnCtx, err_ty: Ty, err_val: String, _line: i64) -> R<()> {
    if f.dead {
        return Ok(());
    }
    let dst = f.error_ty.clone();
    let (dt, dv) = match &dst {
        Some(t) => super::ops::convert_error(f, &err_ty, &err_val, t)?,
        None => (err_ty.clone(), err_val.clone()),
    };
    run_defers(f, 0, true);
    if f.dead {
        return Ok(());
    }
    if let Some(out) = f.err_out.clone() {
        store_value(f, &dt, &out, &dv);
    }
    if let Some(slot) = f.failed_slot.clone() {
        f.emit(format!("store i8 1, ptr {slot}"));
    }
    f.life_end_from(0);
    super::func::emit_ret(f);
    f.dead = true;
    Ok(())
}

/// Branch on a value's failure to `on_fail` (a fresh block), if it can fail.
fn branch_fail(f: &mut FnCtx, v: &Val, on_fail: &str, on_ok: &str) -> bool {
    if v.fail.is_none() && v.fail_cond.is_none() {
        return false;
    }
    let cond = if let Some(c) = &v.fail_cond {
        c.clone()
    } else {
        f.ins("load i8, ptr %out.failed") // replaced below by the caller when needed
    };
    let _ = cond;
    let _ = (on_fail, on_ok);
    false
}

pub fn compile_stmt(f: &mut FnCtx, s: &S) -> R<()> {
    match &s.k {
        Sk::Let(b, ty, v, end) => stmt_let(f, s, b, ty, v, end),
        Sk::Assign(p, op, v, end) => stmt_assign(f, s, p, op, v, end),
        Sk::Expr(e, end) => stmt_expr(f, s, e, end),
        Sk::Assert(e) => {
            // An assert is a clause: mathematical integers, no width.
            super::val::check_clause(f, e, "assert")
        }
        Sk::Defer(b, on_error) => {
            let (roots, flags) = if *on_error {
                // The borrow pass counts the values this body ends; the
                // emitter keeps, beside each, a byte it sets when the value
                // is handed on while the defer stands, so at a failing exit
                // the body runs only on ways where its values are still
                // there (their decision is `defer_else_decision` there too).
                let roots = defer_roots_vc(b);
                let mut flags = vec![];
                for _ in &roots {
                    let slot = temp(f, &Arc::new(Tk::N("u8".into(), vec![], None, None)))?;
                    flags.push(slot);
                }
                (roots, flags)
            } else {
                (vec![], vec![])
            };
            f.defers.push(Defer { block: Some(b.clone()), on_error: *on_error, depth: f.depth, unlock: None, rw_mode: 0, reader_exit: false, roots, flags });
            Ok(())
        }
        Sk::Block(b) => compile_block(f, b),
        Sk::If(c, a, e) => stmt_if(f, s, c, a, e),
        Sk::When(c, a, e) => stmt_if(f, s, c, a, e),
        Sk::Match(e, arms) => stmt_match(f, s, e, arms),
        Sk::With(guards, b, e) => stmt_with(f, s, guards, b, e),
        Sk::Return(v, end, err, parts) => stmt_return(f, s, v, end, err, parts),
        Sk::Break(label) => exit_jump(f, label, true),
        Sk::Continue(label) => exit_jump(f, label, false),
        Sk::Loop(l) => stmt_loop(f, s, l),
    }
}

fn end_value(f: &mut FnCtx, end: &End, fail: &Option<(Ty, String)>, slot_ty: &Ty) -> R<Option<String>> {
    // Returns Some(place) when the else supplied the value into a fresh slot handled by caller.
    let _ = (end, fail, slot_ty, f);
    Ok(None)
}

/// Handle a failing value at a statement with an `else`. Returns the value to use.
fn apply_end(f: &mut FnCtx, end: &End, v: Val, line: i64) -> R<Val> {
    let Some((et, ev)) = v.fail.clone() else {
        return Ok(v);
    };
    let fail_bb = f.new_bb("elsefail");
    let ok_bb = f.new_bb("elseok");
    let done_bb = f.new_bb("elsedone");
    let slot = temp(f, &v.ty)?;
    store_value(f, &v.ty, &slot, &v.v);
    let handled_flag = if matches!(end, End::Block(..)) {
        Some(temp(f, &Arc::new(Tk::N("u8".into(), vec![], None, None)))?)
    } else {
        None
    };
    let fail_cond = match &v.fail_cond {
        Some(c) => c.clone(),
        None => {
            let flag = v.fail_flag.clone().ok_or_else(|| notr("failure flag", line))?;
            let b = f.ins(&format!("load i8, ptr {flag}"));
            f.ins(&format!("icmp ne i8 {b}, 0"))
        }
    };
    f.cbr(&fail_cond, &fail_bb, &ok_bb);
    f.start_bb(&ok_bb);
    f.br(&done_bb);
    f.start_bb(&fail_bb);
    match end {
        End::None => {
            // Unhandled failure propagates (the checker accepts it only where the function's
            // error is this one, or as a conversion the checker proved).
            fail_exit(f, et.clone(), ev.clone(), line)?;
        }
        End::Val(e) => {
            let v2 = value(f, e)?;
            store_value(f, &v.ty, &slot, &v2.v);
            if !f.dead {
                f.br(&done_bb);
            }
        }
        End::Block(name, b) => {
            f.push_scope();
            if let Some(n) = name {
                let eslot = temp(f, &et)?;
                f.life_start(&eslot, &et);
                store_value(f, &et, &eslot, &ev);
                f.bind_var(n, Binding { ty: et.clone(), place: eslot });
            }
            compile_block(f, b)?;
            // A fresh scope was already pushed by compile_block; the binding scope pops here.
            f.pop_scope();
            if !f.dead {
                if let Some(fl) = &handled_flag {
                    f.emit(format!("store i8 1, ptr {fl}"));
                }
                f.br(&done_bb);
            }
        }
    }
    // The ok path always branches to done above, so done is live even when the
    // failure handler returned (End::None): start it and continue on the ok path.
    f.start_bb(&done_bb);
    let lv = load_value(f, &v.ty, &slot)?;
    let mut out = Val::new(v.ty.clone(), lv);
    out.handled = handled_flag;
    Ok(out)
}

fn stmt_let(f: &mut FnCtx, s: &S, b: &Bd, ty: &Option<Ty>, v: &Option<Ex>, end: &End) -> R<()> {
    let declared = ty.as_ref().map(|t| f.subst(t));
    if let Some(ve) = v {
        // `let x: T = uninit` binds the unwritten slot itself: no zeroed
        // temporary beside it and no whole-value copy into it.
        if matches!(&ve.k, K::Uninit) {
            if let Some(d) = &declared {
                if is_storage(d) && !matches!(&*plain(d), Tk::R(..)) {
                    match b {
                        Bd::V(n) => {
                            let slot = temp_uninit(f, d)?;
                            f.life_start(&slot, d);
                            f.bind_var(n, Binding { ty: d.clone(), place: slot });
                        }
                        Bd::Tup(parts) => {
                            let slot = temp_uninit(f, d)?;
                            f.life_start(&slot, d);
                            bind_place_parts(f, parts, d, &slot)?;
                        }
                        Bd::Skip => {}
                    }
                    return Ok(());
                }
            }
        }
        // A literal of constants bound once and only read in this body
        // stands as a read-only global, never built at run time (speed13
        // point 4): `const_ok` is the whole-body walk of func.rs. A table
        // the program writes through keeps its stack place.
        if !f.cx.is_ptx() && matches!(end, End::None) {
            if let Bd::V(name) = b {
                // GAB_PLANT=const-table-write: the planted wrong variant
                // that globalizes written literals too (writes then land
                // in read-only storage).
                if f.const_ok.contains(&**name) || gab_plant("const-table-write") {
                    let vt0 = declared.clone().unwrap_or_else(|| f.subst(&ty_of(&ve.ty)));
                    let pt0 = plain(&vt0);
                    let shape_ok = matches!(&*pt0, Tk::A(..) | Tk::R(..))
                        || tdecl(&pt0).is_some_and(|di| matches!(&*f.cx.p.d(di).kind, "record" | "layout"));
                    if shape_ok && !contains_handle(&f.cx.p, &pt0) {
                        if let Some(text) = const_literal_text(f, &vt0, ve) {
                            // By the literal node, not the line: two lets on
                            // one line (both arms of an if) are two tables.
                            let id = Arc::as_ptr(ve) as usize;
                            let gname = format!("@gab_constlit_{id:x}");
                            if f.cx.global_seen.insert(format!("constlit{id:x}")) {
                                f.cx.globals.push(format!("{gname} = private unnamed_addr constant {text}"));
                            }
                            f.pending_ok.remove(&**name);
                            for sc in f.pending.iter_mut() {
                                sc.remove(&**name);
                            }
                            f.bind_var(name, Binding { ty: vt0, place: gname });
                            return Ok(());
                        }
                    }
                }
            }
        }
        let src = move_root(f, ve);
        if !declared.as_ref().is_some_and(|d| matches!(&*plain(d), Tk::R(..))) {
            note_move(f, ve);
        }
        // A wide let whose value is never read as a place of its own stands
        // pending (`pending_lets` in func.rs): nothing is built and no slot
        // is laid down here; the one move of it builds the value straight
        // into that move's place. A wide let that is read goes straight
        // into its own slot, with no temporary beside it.
        if matches!(end, End::None) && !declared.as_ref().is_some_and(|d| matches!(&*plain(d), Tk::R(..))) {
            if let Bd::V(name) = b {
                if f.pending_ok.contains(&name.to_string()) {
                    if let Some(s2) = f.pending.last_mut() {
                        s2.insert(name.to_string(), ve.clone());
                    }
                    return Ok(());
                }
                let vt0 = declared.clone().unwrap_or_else(|| f.subst(&ty_of(&ve.ty)));
                let ety0 = f.subst(&ty_of(&ve.ty));
                let wide = size_align(&f.cx.p, &plain(&vt0), 0).map_or(false, |(s, _)| s > 16);
                let same_ty = f.cx.llty(&plain(&ety0)).ok() == f.cx.llty(&plain(&vt0)).ok();
                let plain_vt = plain(&vt0);
                if wide
                    && same_ty
                    && matches!(&ve.k, K::Call(_) | K::Arr(_) | K::Rep(..))
                    && !matches!(ntype(&plain_vt), "vec" | "group_memory" | "tile" | "view" | "offsets" | "passes")
                    && lock_kind(&plain_vt).is_none()
                    && atomic_inner(&plain_vt).is_none()
                {
                    // The constructor writes into this slot (value_into), so
                    // it needs no zeroing first.
                    let slot = temp_uninit(f, &vt0)?;
                    f.life_start(&slot, &vt0);
                    let rootv = super::call::value_into(f, ve, &slot, &vt0)?;
                    if let Some(rv) = rootv {
                        if rv.fail.is_some() {
                            let v2 = apply_end(f, end, rv, s.l)?;
                            store_value(f, &vt0, &slot, &v2.v);
                        }
                    }
                    f.bind_var(name, Binding { ty: vt0, place: slot });
                    return Ok(());
                }
            }
        }
        let mut val = if declared.as_ref().is_some_and(|d| is_storage(d)) && matches!(&ve.k, K::Lit(..)) {
            super::val::lit_as(f, ve, declared.as_ref().unwrap())?
        } else {
            value(f, ve)?
        };
        val = apply_end(f, end, val, s.l)?;
        let mut vt = declared.clone().unwrap_or_else(|| f.subst(&val.ty.clone()));
        // An associated type the checker knows but the substitution leaves symbolic:
        // the value's own concrete type is the one to store by.
        if f.cx.llty(&plain(&vt)).ok().as_deref() == Some("ptr")
            && f.cx.llty(&plain(&val.ty)).ok().as_deref() == Some("%gab.slice")
        {
            vt = val.ty.clone();
        }
        // A literal's width comes from the declared type.
        if declared.is_some() {
            val = super::bin::convert_val(f, val, &vt, s.l)?;
        }
        bind_value(f, b, &vt, val.v)?;
        let dest = match b {
            Bd::V(n) => f.lookup(n).map_or_else(String::new, |x| x.place),
            _ => String::new(),
        };
        scrub_after_move(f, &src, &dest);
        return Ok(());
    }
    let vt = declared.ok_or_else(|| notr("let without a type or value", s.l))?;
    match b {
        Bd::V(n) => {
            let slot = temp(f, &vt)?;
            f.life_start(&slot, &vt);
            f.bind_var(n, Binding { ty: vt, place: slot });
        }
        Bd::Tup(parts) => {
            let slot = temp(f, &vt)?;
            f.life_start(&slot, &vt);
            bind_place_parts(f, parts, &vt, &slot)?;
        }
        Bd::Skip => {}
    }
    Ok(())
}

pub fn bind_value(f: &mut FnCtx, b: &Bd, ty: &Ty, v: String) -> R<()> {
    match b {
        Bd::Skip => Ok(()),
        Bd::V(n) => {
            if ntype(&plain(ty)) == "group_memory" {
                // Group memory is one place for the whole group: the binding aliases it.
                f.bind_var(n, Binding { ty: ty.clone(), place: v });
                return Ok(());
            }
            let fn_pair = f.cx.llty(&plain(ty)).map_or(false, |l| l == "{ ptr, ptr }") || declared_fn_ty(&f.cx.p, ty);
            if (is_storage(ty) || lock_kind(ty).is_some() || atomic_inner(ty).is_some()) && !fn_pair {
                // Plant skip-copy: the let binds the source place itself
                // instead of copying it, so a later write to the source
                // shows in the copy. The wide fuzzer mutates the source
                // after copying and checksums the copy.
                if gab_plant("skip-copy") {
                    f.bind_var(n, Binding { ty: ty.clone(), place: v.to_string() });
                    return Ok(());
                }
                // `v` is the storage itself; a local that aliases it is right for a move we own,
                // but a let copies: make our own storage and copy. A function-pair
                // type travels as the value itself ({ptr, ptr}), never through
                // copy_mem, whose size lookup has no size for it.
                let slot = temp(f, ty)?;
                f.life_start(&slot, ty);
                f.copy_mem(ty, &slot, &v);
                f.bind_var(n, Binding { ty: ty.clone(), place: slot });
            } else {
                let slot = temp(f, ty)?;
                f.life_start(&slot, ty);
                store_value(f, ty, &slot, &v);
                f.bind_var(n, Binding { ty: ty.clone(), place: slot });
            }
            Ok(())
        }
        Bd::Tup(parts) => {
            let slot = temp(f, ty)?;
            f.life_start(&slot, ty);
            if !is_storage(ty) {
                store_value(f, ty, &slot, &v);
            } else {
                f.copy_mem(ty, &slot, &v);
            }
            bind_place_parts(f, parts, ty, &slot)
        }
    }
}

pub fn bind_place_parts(f: &mut FnCtx, parts: &[Bd], ty: &Ty, place: &str) -> R<()> {
    let t = plain(ty);
    let sub_tys: Vec<Ty> = match &*t {
        Tk::Tup(v) => v.iter().map(|x| x.1.clone()).collect(),
        Tk::N(..) => field_types(&f.cx.p, &t)
            .map(|fs| fs.into_iter().map(|x| x.1).collect())
            .unwrap_or_default(),
        _ => vec![],
    };
    let lt = f.cx.llty(&t)?;
    for (i, (part, sty)) in parts.iter().zip(sub_tys.iter()).enumerate() {
        let fp = f.ins(&format!("getelementptr {lt}, ptr {place}, i64 0, i32 {i}"));
        match part {
            Bd::Skip => {}
            Bd::V(n) => {
                f.bind_var(n, Binding { ty: sty.clone(), place: fp });
            }
            Bd::Tup(inner) => bind_place_parts(f, inner, sty, &fp)?,
        }
    }
    Ok(())
}

/// Whether an expression reads the named place anywhere inside it. A wide
/// right-hand side built straight into that place would overwrite the place
/// it still has to read (an array rebuilt from its own elements). In the
/// typed program a closure's captures stand as explicit arguments, so
/// walking the arguments sees every read.
fn reads_name(e: &Ex, root: &str) -> bool {
    match &e.k {
        K::Id(n) => &**n == root,
        K::Call(c) => {
            reads_name(&c.f, root)
                || c.recv.as_ref().map_or(false, |r| reads_name(r, root))
                || c.a.iter().any(|(_, a)| reads_name(a, root))
        }
        K::Arr(v) => v.iter().any(|x| reads_name(x, root)),
        K::Gen(a, _) => reads_name(a, root),
        K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) | K::Orelse(a, b) => {
            reads_name(a, root) || reads_name(b, root)
        }
        K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Fld(a, _) => reads_name(a, root),
        K::Idx(a, b) => reads_name(a, root) || reads_name(b, root),
        K::Idxn(a, v) => reads_name(a, root) || v.iter().any(|x| reads_name(x, root)),
        K::Lend(a, b, c) => reads_name(a, root) || reads_name(b, root) || reads_name(c, root),
        K::Quant(_, _, r, b) | K::Sum(_, r, b) => reads_name(r, root) || reads_name(b, root),
        _ => false,
    }
}

fn stmt_assign(f: &mut FnCtx, s: &S, p: &Ex, op: &str, v: &Ex, end: &End) -> R<()> {
    let base_op = op.trim_end_matches('!').trim_end_matches('=');
    let src = if base_op.is_empty() {
        note_move(f, v);
        match &v.k {
            K::Id(n) => f.pending_get(n).map_or_else(|| move_root(f, v), |(_, rhs)| move_root(f, &rhs)),
            _ => move_root(f, v),
        }
    } else {
        None
    };
    // A plain assignment to a named place builds a wide right-hand side
    // straight into that place (the place's naming reads nothing, so the
    // order against the right-hand side changes nothing).
    if (base_op.is_empty() || op.starts_with('='))
        && matches!(end, End::None)
        && matches!(&p.k, K::Id(_))
    {
        let (pty, pplace) = place(f, p)?;
        let ety = f.subst(&ty_of(&v.ty));
        let wide = size_align(&f.cx.p, &plain(&pty), 0).map_or(false, |(s, _)| s > 16);
        let same_ty = f.cx.llty(&plain(&ety)).ok() == f.cx.llty(&plain(&pty)).ok();
        let is_pending = matches!(&v.k, K::Id(n) if f.pending_get(n).is_some());
        // Building into the place the right-hand side reads would clobber
        // what it still has to read; then the value is built apart and
        // stored, as before. A pending let's right-hand side is the value
        // that would be built in.
        let reads_place = match &p.k {
            K::Id(root) => {
                let eff: Ex = match &v.k {
                    K::Id(n) => f.pending_get(n).map_or_else(|| v.clone(), |(_, rhs)| rhs),
                    _ => v.clone(),
                };
                reads_name(&eff, root)
            }
            _ => true,
        };
        // Plant assign-self: the reads-place guard is skipped, so a wide
        // right-hand side that reads the place it assigns to is built
        // straight into it and clobbers what it still has to read.
        if wide && (same_ty || is_pending) && (!reads_place || gab_plant("assign-self")) {
            let rootv = super::call::value_into(f, v, &pplace, &pty)?;
            if let Some(rv) = rootv {
                if rv.fail.is_some() {
                    let v2 = apply_end(f, end, rv, s.l)?;
                    store_value(f, &pty, &pplace, &v2.v);
                    return Ok(());
                }
                return check_checked(f, &rv, s.l);
            }
            return Ok(());
        }
    }
    let mut val = value(f, v)?;
    val = apply_end(f, end, val, s.l)?;
    let (pty, pplace) = place(f, p)?;
    if base_op.is_empty() || op.starts_with('=') {
        if let Some(fl) = val.handled.clone() {
            // The handler fell through: its arms assigned the place
            // themselves (`else e => ...`), so the failed call's dummy
            // result in the slot must not overwrite them.
            let fv = f.ins(&format!("load i8, ptr {fl}"));
            let cond = f.ins(&format!("icmp ne i8 {fv}, 0"));
            let store_bb = f.new_bb("assignstore");
            let after_bb = f.new_bb("assignafter");
            f.cbr(&cond, &after_bb, &store_bb);
            f.start_bb(&store_bb);
            let cv = super::bin::convert_val(f, val.clone(), &pty, s.l)?;
            store_value(f, &pty, &pplace, &cv.v);
            f.br(&after_bb);
            f.start_bb(&after_bb);
            return check_checked(f, &val, s.l);
        }
        let cv = super::bin::convert_val(f, val.clone(), &pty, s.l)?;
        store_value(f, &pty, &pplace, &cv.v);
        scrub_after_move(f, &src, &pplace);
        return check_checked(f, &val, s.l);
    }
    // Compound: operate on the place's current value, then store. A vector
    // place goes through the elementwise binary operation like any operand.
    let cur = load_value(f, &pty, &pplace)?;
    let r = super::bin::bin_value_ops(f, v, base_op, Val::new(pty.clone(), cur), val, &pty, pty.clone(), pty.clone())?;
    let cv = super::bin::convert_val(f, r.clone(), &pty, s.l)?;
    store_value(f, &pty, &pplace, &cv.v);

    check_checked(f, &r, s.l)
}

fn check_checked(f: &mut FnCtx, v: &Val, line: i64) -> R<()> {
    if let Some((et, ev)) = v.fail.clone() {
        // A checked operation used as a value: failure propagates after the store above would
        // have happened in the caller's order; the checker proved the program handles it, and
        // the value path is taken below. Branch to the failing exit when there is a condition.
        if let Some(cond) = &v.fail_cond {
            let fb = f.new_bb("checkedfail");
            let okb = f.new_bb("checkedok");
            let cond = cond.clone();
            f.cbr(&cond, &fb, &okb);
            f.start_bb(&fb);
            fail_exit(f, et, ev, line)?;
            f.start_bb(&okb);
        }
    }
    Ok(())
}

fn stmt_expr(f: &mut FnCtx, s: &S, e: &Ex, end: &End) -> R<()> {
    let v = value(f, e)?;
    let v = apply_end(f, end, v, s.l)?;
    check_checked(f, &v, s.l)
}

fn stmt_if(f: &mut FnCtx, s: &S, c: &Ex, a: &Blk, e: &Option<Blk>) -> R<()> {
    if s.check && f.cx.proved_checks.contains(&(f.cx.p.d(f.info.decl).at.0.to_string(), s.l)) {
        return Ok(());
    }
    let cv = value(f, c)?;
    if let Some((et, ev)) = cv.fail.clone() {
        fail_exit(f, et, ev, c.l)?;
        return Ok(());
    }
    let then_bb = f.new_bb("then");
    let else_bb = f.new_bb("else");
    let done_bb = f.new_bb("ifdone");
    f.cbr(&cv.v, &then_bb, &else_bb);
    f.start_bb(&then_bb);
    compile_block(f, a)?;
    if !f.dead {
        f.br(&done_bb);
    }
    f.start_bb(&else_bb);
    if let Some(e) = e {
        compile_block(f, e)?;
    }
    if !f.dead {
        f.br(&done_bb);
    }
    f.start_bb(&done_bb);
    Ok(())
}

fn stmt_return(f: &mut FnCtx, s: &S, v: &Option<Ex>, end: &End, err: &Option<Ex>, parts: &Option<Vec<(Str, Ex)>>) -> R<()> {
    if let Some(ev) = err {
        note_move(f, ev);
        let val = value(f, ev)?;
        let rt = f.error_ty.clone().unwrap_or_else(|| val.ty.clone());
        let cv = super::bin::convert_val(f, val, &rt, s.l)?;
        return super::func::finish_return(f, None, Some((rt, cv.v)), false);
    }
    let mut result: Option<Val> = None;
    if let Some(parts) = parts {
        let rt = f.result_ty.clone();
        let slot = temp(f, &rt)?;
        let t = plain(&rt);
        if let Tk::Tup(fields) = &*t {
            for (i, (fname, fty)) in fields.iter().enumerate() {
                if let Some((_, pe)) = parts.iter().find(|x| x.0.to_string() == fname.to_string()) {
                    note_move(f, pe);
                    let lt = f.cx.llty(&t)?;
                    let fp = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 {i}"));
                    let _ = super::call::value_into(f, pe, &fp, fty)?;
                }
            }
        }
        result = Some(Val::new(rt, slot));
    } else if let Some(ve) = v {
        note_move(f, ve);
        // A wide result with no defer standing is built straight into the
        // caller's out place: no local place of its own beside it. (With a
        // defer standing the value is built after the defers run, as
        // before, which the finish step below keeps.)
        let rty = f.result_ty.clone();
        let ety = f.subst(&ty_of(&ve.ty));
        let wide = size_align(&f.cx.p, &plain(&rty), 0).map_or(false, |(s, _)| s > 16);
        let same_ty = f.cx.llty(&plain(&ety)).ok() == f.cx.llty(&plain(&rty)).ok();
        let is_pending = matches!(&ve.k, K::Id(n) if f.pending_get(n).is_some());
        if matches!(end, End::None) && f.defers.is_empty() && wide && (same_ty || is_pending) {
            let rootv = super::call::value_into(f, ve, &f.ret_out.clone(), &rty)?;
            if let Some(rv) = rootv {
                if rv.fail.is_some() {
                    let v2 = apply_end(f, end, rv, s.l)?;
                    let cv = super::bin::convert_val(f, v2, &rty, s.l)?;
                    return super::func::finish_return(f, Some(cv), None, false);
                }
            }
            return super::func::finish_return(f, Some(Val::new(rty, f.ret_out.clone())), None, false);
        }
        let mut val = value(f, ve)?;
        val = apply_end(f, end, val, s.l)?;
        result = Some(val);
    }
    if let Some(rv) = result {
        let cv = super::bin::convert_val(f, rv, &f.result_ty.clone(), s.l)?;
        super::func::finish_return(f, Some(cv), None, false)
    } else {
        super::func::finish_return(f, None, None, true)
    }
}

fn exit_jump(f: &mut FnCtx, label: &Option<Str>, is_break: bool) -> R<()> {
    let target = f
        .loops
        .iter()
        .rev()
        .find(|l| label.is_none() || l.label.as_deref() == label.as_ref().map(|s| &**s))
        .map(|l| (l.break_bb.clone(), l.continue_bb.clone(), l.depth));
    let Some((brk, cont, depth)) = target else {
        return Err(notr("break outside a loop", 0));
    };
    run_defers(f, depth, false);
    if f.dead {
        return Ok(());
    }
    // The defers ran; the lifetimes of the scopes this jump leaves end
    // here, on this way out (break and continue alike).
    f.life_end_from(depth + 1);
    f.br(if is_break { &brk } else { &cont });
    f.dead = false;
    // The jump ended this path; the following code is unreachable until a label restarts it.
    f.dead = true;
    Ok(())
}

fn stmt_match(f: &mut FnCtx, s: &S, e: &Ex, arms: &[(Vec<Pat>, Blk)]) -> R<()> {
    let sv = value(f, e)?;
    if let Some((et, ev)) = sv.fail.clone() {
        fail_exit(f, et, ev, e.l)?;
        return Ok(());
    }
    let done = f.new_bb("matchdone");
    let sty = plain(&sv.ty);
    let deref = super::val::deref_ty_pub(&sty);
    let is_borrow = matches!(&*sty, Tk::R(..));
    let cases = case_types(&f.cx.p, &deref);
    for (pats, body) in arms {
        let arm_bb = f.new_bb("arm");
        let next_bb = f.new_bb("armnext");
        // Test the patterns.
        let mut test_var: Option<String> = None;
        for pat in pats {
            let t = pat_test(f, &sv, pat, &deref, cases.as_ref(), e.l)?;
            test_var = Some(match test_var {
                None => t,
                Some(prev) => f.ins(&format!("or i1 {prev}, {t}")),
            });
        }
        let t = test_var.unwrap_or_else(|| "true".into());
        f.cbr(&t, &arm_bb, &next_bb);
        f.start_bb(&arm_bb);
        f.push_scope();
        for pat in pats {
            pat_bind(f, &sv, pat, &deref, cases.as_ref(), is_borrow, e.l)?;
        }
        let depth = f.depth;
        compile_stmts(f, body)?;
        if !f.dead {
            run_defers_depth(f, depth, false);
        }
        f.pop_scope();
        if !f.dead {
            f.br(&done);
        }
        f.start_bb(&next_bb);
    }
    if f.cx.opts.check {
        f.check_trap("false", s.l, "match exhaustive");
    } else {
        f.emit("unreachable".into());
    }
    f.dead = true;
    f.start_bb(&done);
    let _ = cases;
    Ok(())
}

fn pat_test(f: &mut FnCtx, sv: &Val, pat: &Pat, deref: &Ty, cases: Option<&Vec<(String, Vec<(String, Ty)>)>>, _line: i64) -> R<String> {
    match pat {
        Pat::Any => Ok("true".into()),
        Pat::Val(vals) => {
            let mut acc: Option<String> = None;
            for ve in vals {
                let cv = value(f, ve)?;
                let eq = super::bin::equal_values(f, &Val::new(sv.ty.clone(), sv.v.clone()), &cv, ve.l)?;
                acc = Some(match acc {
                    None => eq,
                    Some(a) => f.ins(&format!("or i1 {a}, {eq}")),
                });
            }
            Ok(acc.unwrap_or_else(|| "false".into()))
        }
        Pat::Case(name, _) => {
            // Plant skip-match-check: the tag test is skipped and the
            // first arm whose pattern is reached always matches.
            if gab_plant("skip-match-check") {
                return Ok("true".into());
            }
            let Some(cases) = cases else {
                return Err(notr("match case", _line));
            };
            let idx = cases.iter().position(|x| &x.0 == &**name).ok_or_else(|| notr(&format!("case {name}"), _line))?;
            if nullable_optional(deref) {
                // No tag is stored: `.none` is the null first word of the
                // held value, `.some` the value itself. `optional` cases
                // are exactly `some` then `none`.
                let ptr = f.ins(&format!("load ptr, ptr {}", sv.v));
                let is_null = f.ins(&format!("icmp eq ptr {ptr}, null"));
                return Ok(if idx == 0 { f.ins(&format!("xor i1 {is_null}, true")) } else { is_null });
            }
            let _ = deref;
            let lt = f.cx.llty(deref)?;
            let tp = f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i32 0", sv.v));
            let tag = f.ins(&format!("load i32, ptr {tp}"));
            Ok(f.ins(&format!("icmp eq i32 {tag}, {idx}")))
        }
    }
}

fn pat_bind(f: &mut FnCtx, sv: &Val, pat: &Pat, deref: &Ty, cases: Option<&Vec<(String, Vec<(String, Ty)>)>>, is_borrow: bool, line: i64) -> R<()> {
    if std::env::var("GAB_DEBUG").is_ok() && crate::vc::prog::has_g(&sv.ty) {
        eprintln!("pat_bind generic sv ty={} deref={} bind={:?}", show(&sv.ty), show(deref), f.bind.keys().collect::<Vec<_>>());
    }
    let Pat::Case(name, parts) = pat else { return Ok(()) };
    let Some(cases) = cases else {
        return Err(notr("match case bind", line));
    };
    let idx = cases.iter().position(|x| &x.0 == &**name).unwrap_or(0);
    let fields = &cases[idx].1;
    // A nullable optional's payload is the value itself at the slot; there
    // is no tag word in front of it.
    let payload_p = if nullable_optional(deref) {
        sv.v.clone()
    } else {
        let lt = f.cx.llty(deref)?;
        f.ins(&format!("getelementptr {lt}, ptr {}, i64 0, i32 1", sv.v))
    };
    let mut claimed = vec![false; fields.len()];
    for (fname, _) in parts.iter() {
        if let Some(n) = fname {
            if let Some(i) = fields.iter().position(|(fn_, _)| &**fn_ == &**n) {
                claimed[i] = true;
            }
        }
    }
    for (pos, (fname, bname)) in parts.iter().enumerate() {
        let i = match fname {
            Some(n) => fields.iter().position(|(fn_, _)| &**fn_ == &**n).ok_or_else(|| notr(&format!("case field {n}"), line))?,
            None => {
                // A shorthand binding takes the field of its name; other
                // unnamed parts take the next field still unclaimed.
                let by_name = match bname {
                    Bd::V(n) => fields.iter().position(|(fn_, _)| &**fn_ == &**n).filter(|&j| !claimed[j]),
                    _ => None,
                };
                by_name
                    .or_else(|| (pos..fields.len()).find(|&j| !claimed[j]))
                    .unwrap_or(pos.min(fields.len().saturating_sub(1)))
            }
        };
        claimed[i] = true;
        let fty = &fields[i].1;
        let pft = payload_field_tys(f, deref, idx)?;
        let fp = f.ins(&format!("getelementptr {{ {pft} }}, ptr {payload_p}, i64 0, i32 {i}"));
        bind_part(f, bname, fty, &fp, is_borrow)?;
    }
    Ok(())
}

fn payload_field_tys(f: &mut FnCtx, deref: &Ty, idx: usize) -> R<String> {
    let cases = case_types(&f.cx.p, deref).unwrap_or_default();
    let mut parts = vec![];
    for (_, fty) in &cases[idx].1 {
        parts.push(f.cx.llty(fty)?);
    }
    Ok(if parts.is_empty() { "i8".into() } else { parts.join(", ") })
}

fn bind_part(f: &mut FnCtx, b: &Bd, fty: &Ty, place: &str, is_borrow: bool) -> R<()> {
    match b {
        Bd::Skip => Ok(()),
        Bd::V(n) => {
            if is_borrow {
                // The binding is a borrow of the payload field: its place holds the pointer,
                // which is `place` itself for aggregates; for scalars the value slots differ by
                // one indirection, handled by storing the pointer.
                let bt = if is_agg(fty) {
                    fty.clone()
                } else {
                    Arc::new(Tk::R("".into(), fty.clone()))
                };
                if is_agg(fty) {
                    let bt2 = Arc::new(Tk::R("".into(), fty.clone()));
                    let slot = temp(f, &bt2)?;
                    f.emit(format!("store ptr {place}, ptr {slot}"));
                    f.bind_var(n, Binding { ty: bt2, place: slot });
                } else {
                    let slot = temp(f, &bt)?;
                    f.emit(format!("store ptr {place}, ptr {slot}"));
                    f.bind_var(n, Binding { ty: bt, place: slot });
                }
                let _ = bt;
            } else {
                let slot = temp(f, fty)?;
                let v = load_value(f, fty, place)?;
                store_value(f, fty, &slot, &v);
                f.bind_var(n, Binding { ty: fty.clone(), place: slot });
            }
            Ok(())
        }
        Bd::Tup(inner) => {
            let bt = if is_borrow { Arc::new(Tk::R("".into(), fty.clone())) } else { fty.clone() };
            let _ = bt;
            bind_place_parts(f, inner, fty, place)
        }
    }
}

fn stmt_with(f: &mut FnCtx, s: &S, guards: &[(Option<Str>, Ex)], b: &Blk, e: &Option<Blk>) -> R<()> {
    f.push_scope();
    let depth = f.depth;
    let mut fail_branch: Option<(Ty, String)> = None;
    let mut fail_flag: Option<String> = None;
    let mut scopes: Vec<String> = vec![];
    for (name, ge) in guards {
        let v = value(f, ge)?;
        if let Some(fl) = v.fail.clone() {
            if v.fail_flag.is_none() {
                fail_branch = Some(fl);
                break;
            }
            // A guard that can fail at run time still binds its name for the body.
            fail_branch = Some(fl);
            fail_flag = v.fail_flag.clone();
        }
        // A scope's type may stand as `any` in the typed program; the call that makes it is the scope.
        let is_parallel_scope = match &ge.k {
            K::Call(c) => match c.fun {
                Some(di) => {
                    let d = &f.cx.p.d(di);
                    &*d.name == "scope" && (&*d.owner == "parallel" || f.cx.p.m(d.m).name.ends_with("parallel"))
                }
                None => matches!(&c.f.k, K::Fld(_, n) if &**n == "scope"),
            },
            _ => false,
        };
        if ntype(&plain(&v.ty)) == "job_scope" || is_parallel_scope {
            scopes.push(v.v.clone());
        }
        if let Some(n) = name {
            bind_value(f, &Bd::V(n.clone().into()), &v.ty, v.v.clone())?;
        }
        // A lock taken for the guard is released at the end of the with.
        let guard_call = match &ge.k {
            K::Call(c) => Some(c),
            K::Try(inner) => match &inner.k {
                K::Call(c) => Some(c),
                _ => None,
            },
            _ => None,
        };
        if let Some(c) = guard_call {
            if super::call::is_reader_enter(f, c) {
                f.defers.push(Defer { block: None, on_error: false, depth, unlock: None, rw_mode: 0, reader_exit: true, roots: vec![], flags: vec![] });
            }
            if let Some(recv) = &c.recv {
                if super::call::is_lock_call(f, c) {
                    if let Ok(rv) = value(f, recv) {
                        let place = lock_place(f, &rv)?;
                        let rw_mode = match c.fun {
                            Some(di) => {
                                let (o, n) = f.cx.p.d(di).known();
                                if o == "rw_locked" {
                                    match n {
                                        "read" | "read_until" | "readers" => 1,
                                        _ => 2,
                                    }
                                } else {
                                    0
                                }
                            }
                            None => 0,
                        };
                        f.defers.push(Defer { block: None, on_error: false, depth, unlock: Some((place, rv.ty.clone())), rw_mode, reader_exit: false, roots: vec![], flags: vec![] });
                    }
                }
            }
        }
        if fail_branch.is_some() {
            break;
        }
    }
    if let Some((et, ev)) = fail_branch {
        // A guard that can fail at run time (lock_when): branch on its flag between
        // the else block and the body. A guard failing in its value is unconditional.
        if let Some(flag) = &fail_flag {
            let fail_bb = f.new_bb("withfail");
            let ok_bb = f.new_bb("withok");
            let done_bb = f.new_bb("withdone");
            let fb = f.ins(&format!("load i8, ptr {flag}"));
            let bad = f.ins(&format!("icmp ne i8 {fb}, 0"));
            f.cbr(&bad, &fail_bb, &ok_bb);
            f.start_bb(&fail_bb);
            if let Some(eb) = e {
                compile_block(f, eb)?;
            } else {
                fail_exit(f, et, ev, s.l)?;
            }
            if !f.dead {
                f.br(&done_bb);
            }
            f.start_bb(&ok_bb);
            let r = compile_stmts(f, b);
            if !f.dead {
                run_defers_depth(f, depth, false);
                f.br(&done_bb);
            }
            f.start_bb(&done_bb);
            f.pop_scope();
            return r;
        }
        if let Some(eb) = e {
            compile_block(f, eb)?;
            f.pop_scope();
            return Ok(());
        }
        fail_exit(f, et, ev, s.l)?;
        f.pop_scope();
        return Ok(());
    }
    if let Some(eb) = e {
        let _ = eb;
    }
    let r = compile_stmts(f, b);
    if !f.dead {
        run_defers_depth(f, depth, false);
        // A scope of jobs ends only when all it started has ended.
        for sp in &scopes {
            let curp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 16"));
            f.emit(format!("store i64 0, ptr {curp}"));
            let head = f.new_bb("scopejoin");
            let body = f.new_bb("scopejoinbody");
            let doneb = f.new_bb("scopedoned");
            f.br(&head);
            f.start_bb(&head);
            let idx = f.ins(&format!("load i64, ptr {curp}"));
            let count = f.ins(&format!("load i64, ptr {sp}"));
            let ge = f.ins(&format!("icmp sge i64 {idx}, {count}"));
            f.cbr(&ge, &doneb, &body);
            f.start_bb(&body);
            let off = f.ins(&format!("mul i64 {idx}, 8"));
            let off2 = f.ins(&format!("add i64 {off}, 24"));
            let tp = f.ins(&format!("getelementptr i8, ptr {sp}, i64 {off2}"));
            // The slot holds the started thread's record (first word: its
            // thread number); join it, then give the record back.
            let jobrec = f.ins(&format!("load ptr, ptr {tp}"));
            let tid = f.ins(&format!("load i64, ptr {jobrec}"));
            f.emit(format!("call i32 @pthread_join(i64 {tid}, ptr null)"));
            f.emit(format!("call void @gab_free(ptr {jobrec})"));
            let idx1 = f.ins(&format!("add i64 {idx}, 1"));
            f.emit(format!("store i64 {idx1}, ptr {curp}"));
            f.br(&head);
            f.start_bb(&doneb);
        }
    }
    f.pop_scope();
    r
}

pub fn lock_place(f: &mut FnCtx, v: &Val) -> R<String> {
    if held(&v.ty).is_some() {
        return Ok(f.ins(&format!("extractvalue {{ ptr }} {}, 0", v.v)));
    }
    Ok(v.v.clone())
}

fn stmt_loop(f: &mut FnCtx, s: &S, l: &Loop) -> R<()> {
    match &*l.kind {
        "while" => loop_while(f, s, l),
        "for" => loop_for(f, s, l),
        "loop" => loop_forever(f, s, l),
        _ => Err(notr(&format!("loop kind {}", l.kind), s.l)),
    }
}

fn loop_invariants(f: &mut FnCtx, l: &Loop) -> R<()> {
    if !f.cx.opts.check {
        return Ok(());
    }
    for (k, c) in &l.cl {
        if &**k == "invariant" {
            check_clause(f, c, "invariant")?;
        }
    }
    Ok(())
}

/// The slot holding the previous pass's measure of a loop with `decreases`, or
/// none when the loop has no measure (or `--check` is off).
fn measure_slot(f: &mut FnCtx, l: &Loop) -> R<Option<String>> {
    if !f.cx.opts.check || !l.cl.iter().any(|(k, _)| &**k == "decreases") {
        return Ok(None);
    }
    let slot = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 -1, ptr {slot}"));
    Ok(Some(slot))
}

/// At a loop head: the measure is never below 0 and falls from pass to pass.
fn measure_head(f: &mut FnCtx, l: &Loop, slot: &Option<String>) -> R<()> {
    let Some(slot) = slot else { return Ok(()) };
    let Some((_, e)) = l.cl.iter().find(|(k, _)| &**k == "decreases") else { return Ok(()) };
    let Some(cur) = super::func::eval_measure(f, e) else { return Ok(()) };
    let prev = f.ins(&format!("load i64, ptr {slot}"));
    let nonneg = f.ins(&format!("icmp sge i64 {cur}, 0"));
    let first = f.ins(&format!("icmp slt i64 {prev}, 0"));
    let falls = f.ins(&format!("icmp slt i64 {cur}, {prev}"));
    let either = f.ins(&format!("or i1 {first}, {falls}"));
    let ok = f.ins(&format!("and i1 {nonneg}, {either}"));
    f.check_trap(&ok, e.l, "measure falls");
    f.emit(format!("store i64 {cur}, ptr {slot}"));
    Ok(())
}

fn loop_bound(f: &mut FnCtx, l: &Loop) -> R<Option<(String, bool)>> {
    // The `bounded` clause: a value (count or deadline) tested before each pass.
    let Some((_, e)) = l.cl.iter().find(|(k, _)| &**k == "bounded") else { return Ok(None) };
    let v = value(f, e)?;
    let is_time = ntype(&plain(&v.ty)) == "deadline";
    let reg = as_i64(f, &v)?;
    Ok(Some((reg, is_time)))
}

fn loop_while(f: &mut FnCtx, _s: &S, l: &Loop) -> R<()> {
    let head = f.new_bb("whilehead");
    let body_bb = f.new_bb("whilebody");
    let done = f.new_bb("whiledone");
    let else_bb = if l.e.is_some() { Some(f.new_bb("whileelse")) } else { None };
    // `bounded n`: a counter tested before each pass; the else block runs when the
    // passes are used up, and not when the condition became false (SYNTAX 9.3).
    let bound = loop_bound(f, l)?;
    let counter = match &bound {
        Some(_) => {
            let c = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {c}"));
            Some(c)
        }
        None => None,
    };
    let mslot = measure_slot(f, l)?;
    f.br(&head);
    f.start_bb(&head);
    loop_invariants(f, l)?;
    let cond = if let Some(c) = &l.c {
        let v = value(f, c)?;
        if let Some((et, ev)) = v.fail.clone() {
            fail_exit(f, et, ev, c.l)?;
            return Ok(());
        }
        v.v
    } else {
        "true".into()
    };
    if let (Some((limit, is_time)), Some(counter)) = (&bound, &counter) {
        // Condition first: becoming false ends the loop without the else block.
        let test_bb = f.new_bb("whiletest");
        f.cbr(&cond, &test_bb, &done);
        f.start_bb(&test_bb);
        let used = f.ins(&format!("load i64, ptr {counter}"));
        let exhausted = if *is_time {
            let now = f.ins("call i64 @gab_clock_ns()");
            f.ins(&format!("icmp sge i64 {now}, {limit}"))
        } else {
            let next = f.ins(&format!("add i64 {used}, 1"));
            f.emit(format!("store i64 {next}, ptr {counter}"));
            f.ins(&format!("icmp sge i64 {used}, {limit}"))
        };
        let exhaust_bb = else_bb.clone().unwrap_or_else(|| done.clone());
        f.cbr(&exhausted, &exhaust_bb, &body_bb);
    } else {
        f.cbr(&cond, &body_bb, &done);
    }
    f.start_bb(&body_bb);
    measure_head(f, l, &mslot)?;
    f.push_scope();
    f.loops.push(LoopCtx { label: l.label.as_ref().map(|x| x.to_string()), break_bb: done.clone(), continue_bb: head.clone(), depth: f.depth - 1 });
    let r = compile_stmts(f, &l.b);
    f.loops.pop();
    if !f.dead {
        run_defers_depth(f, f.depth, false);
        f.br(&head);
    }
    f.pop_scope();
    if let Some(eb) = &else_bb {
        f.start_bb(eb);
        if let Some(e) = &l.e {
            compile_block(f, e)?;
        }
        if !f.dead {
            f.br(&done);
        }
    }
    f.start_bb(&done);
    r
}

fn loop_forever(f: &mut FnCtx, _s: &S, l: &Loop) -> R<()> {
    let head = f.new_bb("loophead");
    let body_bb = f.new_bb("loopbody");
    let done = f.new_bb("loopdone");
    let else_bb = if l.e.is_some() { Some(f.new_bb("loopelse")) } else { None };
    let bound = loop_bound(f, l)?;
    let counter = match &bound {
        Some(_) => {
            let c = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
            f.emit(format!("store i64 0, ptr {c}"));
            Some(c)
        }
        None => None,
    };
    let mslot = measure_slot(f, l)?;
    f.br(&head);
    f.start_bb(&head);
    loop_invariants(f, l)?;
    if let (Some((limit, is_time)), Some(counter)) = (&bound, &counter) {
        let used = f.ins(&format!("load i64, ptr {counter}"));
        let exhausted = if *is_time {
            let now = f.ins("call i64 @gab_clock_ns()");
            f.ins(&format!("icmp sge i64 {now}, {limit}"))
        } else {
            let next = f.ins(&format!("add i64 {used}, 1"));
            f.emit(format!("store i64 {next}, ptr {counter}"));
            f.ins(&format!("icmp sge i64 {used}, {limit}"))
        };
        let exhaust_bb = else_bb.clone().unwrap_or_else(|| done.clone());
        f.cbr(&exhausted, &exhaust_bb, &body_bb);
        f.start_bb(&body_bb);
    }
    measure_head(f, l, &mslot)?;
    f.push_scope();
    f.loops.push(LoopCtx { label: l.label.as_ref().map(|x| x.to_string()), break_bb: done.clone(), continue_bb: head.clone(), depth: f.depth - 1 });
    let r = compile_stmts(f, &l.b);
    f.loops.pop();
    if !f.dead {
        run_defers_depth(f, f.depth, false);
        f.br(&head);
    }
    f.pop_scope();
    if let Some(eb) = &else_bb {
        f.start_bb(eb);
        if let Some(e) = &l.e {
            compile_block(f, e)?;
        }
        if !f.dead {
            f.br(&done);
        }
    }
    f.start_bb(&done);
    r
}

/// `for f in fields::[S]()` with S concrete: one unrolled pass per field, `f` bound to a
/// Field slot registered in `field_index` so `Field.of` finds its field without a name
/// comparison (array elements have none). A slice source cannot be unrolled.
fn loop_for_fields(f: &mut FnCtx, _s: &S, l: &Loop, src: &crate::vc::prog::Ex) -> Option<R<()>> {
    let K::Call(c) = &src.k else { return None };
    let Some(fun) = c.fun else { return None };
    if &*f.cx.p.d(fun).name != "fields" || f.cx.p.d(fun).m != f.cx.p.core_idx() {
        return None;
    }
    let sty = plain(&ty_of(&src.ty));
    let elem = match &*sty {
        Tk::R(_, x) => plain(x),
        _ => sty.clone(),
    };
    let elem = match &*elem {
        Tk::S(inner) => plain(inner),
        _ => elem,
    };
    let args = targs(&elem);
    let Some(s_ty) = args.first().cloned() else { return None };
    let s_ty = plain(&f.subst(&s_ty));
    if crate::vc::prog::has_g(&s_ty) {
        return None;
    }
    let fields: Vec<(String, Ty)> = match &*s_ty {
        Tk::A(n, x) => match array_len(&f.cx.p, n) {
            Some(len) => (0..len).map(|_| (String::new(), x.clone())).collect(),
            None => return Some(Err(notr("fields of an array", src.l))),
        },
        Tk::Tup(parts) => parts.iter().map(|(n, t)| (n.to_string(), t.clone())).collect(),
        _ => match field_types(&f.cx.p, &s_ty) {
            Some(fs) => fs,
            None => return Some(Err(notr(&format!("fields of {}", show(&s_ty)), src.l))),
        },
    };
    let field_di = f.cx.p.decls_all().iter().position(|d| &*d.kind == "record" && &*d.name == "Field");
    Some((|| {
        let done = f.new_bb("fieldsdone");
        let else_bb = if l.e.is_some() { Some(f.new_bb("fieldselse")) } else { None };
        let exit_bb = else_bb.clone().unwrap_or_else(|| done.clone());
        let mut r: R<()> = Ok(());
        for (i, (fname, fty)) in fields.iter().enumerate() {
            let head = f.new_bb("fieldshead");
            let next = f.new_bb("fieldsnext");
            if !f.dead {
                f.br(&head);
            }
            f.start_bb(&head);
            loop_invariants(f, l)?;
            f.push_scope();
            if let Some(vb) = &l.v {
                let fty2 = plain(&f.subst(fty));
                // The body speaks of the field by a generic placeholder bound to the
                // interface; in this pass it is this field's type.
                if let Some(ph) = l.each.as_ref().and_then(|e| match &*plain(e) {
                    Tk::R(_, inner) => targs(&plain(inner)).get(1).cloned(),
                    _ => None,
                }) {
                    if let Tk::G(g) = &*plain(&ph) {
                        f.bind.insert(g.to_string(), fty2.clone());
                    }
                }
                let field_ty = Arc::new(Tk::N("Field".into(), vec![s_ty.clone(), fty2.clone()], field_di, None));
                let each_ty = Arc::new(Tk::R("".into(), field_ty.clone()));
                let slot = temp(f, &field_ty)?;
                let lt = f.cx.llty(&plain(&field_ty))?;
                let np = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
                let gname = f.cx.string_global(fname.as_bytes());
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {gname}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", fname.len()));
                f.emit(format!("store %gab.slice {s2}, ptr {np}"));
                bind_value(f, vb, &each_ty, slot.clone())?;
                if let Bd::V(n) = vb {
                    if let Some(b) = f.lookup(n) {
                        f.field_index.insert(b.place.clone(), i);
                    }
                }
                let _ = slot;
            }
            if let Some(nname) = &l.n {
                let slot = temp(f, &Arc::new(Tk::N("usize".into(), vec![], None, None)))?;
                f.emit(format!("store i64 {i}, ptr {slot}"));
                f.bind_var(nname, Binding { ty: Arc::new(Tk::N("usize".into(), vec![], None, None)), place: slot });
            }
            f.loops.push(LoopCtx {
                label: l.label.as_ref().map(|x| x.to_string()),
                break_bb: done.clone(),
                continue_bb: next.clone(),
                depth: f.depth - 1,
            });
            r = compile_stmts(f, &l.b);
            f.loops.pop();
            if !f.dead {
                run_defers_depth(f, f.depth, false);
                f.br(&next);
            }
            f.pop_scope();
            f.start_bb(&next);
        }
        if !f.dead {
            f.br(&exit_bb);
        }
        if let Some(eb) = &else_bb {
            f.start_bb(eb);
            if let Some(e) = &l.e {
                compile_block(f, e)?;
            }
            if !f.dead {
                f.br(&done);
            }
        }
        f.start_bb(&done);
        r
    })())
}

/// Whether a loop body can leave the loop early: a break or return
/// anywhere inside (including let/assign else blocks and nested
/// loops), or a failure leaving the function — a `fail` statement
/// (converted to a return), a `?` propagation, a fallible call whose
/// failure reaches an unhandled end, a checked `?` operator, or a
/// `with` guard failure without an else block. Exact trip metadata
/// is then not the range size. Conservative: a fallible call counts
/// even where its end handles the failure.
fn blk_has_exit(b: &Blk) -> bool {
    b.iter().any(stmt_has_exit)
}
fn end_has_exit(e: &End) -> bool {
    match e {
        End::Block(_, b) => blk_has_exit(b),
        End::Val(x) => ex_may_exit(x),
        End::None => false,
    }
}
fn ex_may_exit(e: &Ex) -> bool {
    match &e.k {
        K::Try(_) => true,
        K::Call(c) => {
            c.failt.is_some()
                || c.never
                || ex_may_exit(&c.f)
                || c.recv.as_ref().map_or(false, |r| ex_may_exit(r))
                || c.a.iter().any(|(_, a)| ex_may_exit(a))
        }
        K::Bin(op, a, b) => op.ends_with('?') || ex_may_exit(a) || ex_may_exit(b),
        K::Arr(xs) => xs.iter().any(ex_may_exit),
        K::Idxn(a, xs) => ex_may_exit(a) || xs.iter().any(ex_may_exit),
        K::Rep(a, b) | K::Rng(_, a, b) | K::Idx(a, b) | K::Orelse(a, b) => ex_may_exit(a) || ex_may_exit(b),
        K::Un(_, a) | K::As(a, _) | K::Gen(a, _) | K::Fld(a, _) => ex_may_exit(a),
        K::Quant(_, _, a, b) | K::Sum(_, a, b) => ex_may_exit(a) || ex_may_exit(b),
        K::Lend(a, b, c) => ex_may_exit(a) || ex_may_exit(b) || ex_may_exit(c),
        K::Lit(..) | K::Id(_) | K::Dot(_) | K::Uninit => false,
    }
}
fn pat_may_exit(p: &Pat) -> bool {
    match p {
        Pat::Val(xs) => xs.iter().any(ex_may_exit),
        _ => false,
    }
}
fn stmt_has_exit(s: &S) -> bool {
    match &s.k {
        Sk::Break(_) | Sk::Return(..) => true,
        Sk::Let(_, _, v, end) => v.as_ref().map_or(false, ex_may_exit) || end_has_exit(end),
        Sk::Assign(p, _, v, end) => ex_may_exit(p) || ex_may_exit(v) || end_has_exit(end),
        Sk::Expr(e, end) => ex_may_exit(e) || end_has_exit(end),
        Sk::Assert(e) => ex_may_exit(e),
        Sk::Defer(b, _) | Sk::Block(b) => blk_has_exit(b),
        Sk::If(c, a, b) | Sk::When(c, a, b) => ex_may_exit(c) || blk_has_exit(a) || b.as_ref().map_or(false, blk_has_exit),
        Sk::Match(x, arms) => {
            ex_may_exit(x)
                || arms.iter().any(|(ps, b)| ps.iter().any(pat_may_exit) || blk_has_exit(b))
        }
        Sk::With(g, a, b) => {
            g.iter().any(|(_, e)| ex_may_exit(e))
                || blk_has_exit(a)
                || b.as_ref().map_or(false, blk_has_exit)
        }
        Sk::Loop(l2) => blk_has_exit(&l2.b) || l2.e.as_ref().map_or(false, blk_has_exit),
        Sk::Continue(_) => false,
    }
}

fn loop_for(f: &mut FnCtx, _s: &S, l: &Loop) -> R<()> {
    let src = l.src.clone().ok_or_else(|| notr("for source", _s.l))?;
    if let Some(r) = loop_for_fields(f, _s, l, &src) {
        return r;
    }
    // Evaluate the source once.
    let counter = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false)?;
    f.emit(format!("store i64 0, ptr {counter}"));
    let mut range_inclusive = false;
    let mut range_lits: Option<(i128, i128)> = None;
    let mut consumed: Option<String> = None;
    enum Src {
        Range(String, String, bool),
        Iter(Val, String, Ty, bool),
    }
    let mode = if let K::Rng(op, a, b) = &src.k {
        let av = value(f, a)?;
        let bv = value(f, b)?;
        let lo = as_i64(f, &av)?;
        let hi0 = as_i64(f, &bv)?;
        range_inclusive = &**op != "..<";
        if let (Ok(ln), Ok(hn)) = (lo.trim().parse::<i128>(), hi0.trim().parse::<i128>()) {
            range_lits = Some((ln, hn));
        }
        let hi = if &**op == "..<" { hi0 } else { f.ins(&format!("add i64 {hi0}, 1")) };
        Src::Range(lo, hi, l.down)
    } else {
        let v = value(f, &src)?;
        if let Some((et, ev)) = v.fail.clone() {
            fail_exit(f, et, ev, src.l)?;
            return Ok(());
        }
        if !slice_like_ty(&v.ty) {
            return loop_for_next(f, _s, l, v);
        }
        let each = l.each.clone().map(|x| f.subst(&x)).unwrap_or_else(|| v.ty.clone());
        let borrow_each = matches!(&*plain(&each), Tk::R(..));
        // A source that the loop consumes is left at its end only (9.3), and the memory of its
        // elements goes back there.
        let st = plain(&v.ty);
        let own_array = matches!(&*st, Tk::N(n, ..) if &**n == "own") && !borrow_each;
        if own_array || matches!(&*st, Tk::N(n, ..) if &**n == "drain") {
            consumed = Some(elem_place(f, &v, "0", src.l)?.1);
        }
        Src::Iter(v, String::new(), each, borrow_each)
    };
    // Exact trip count (speed10 point 2) where the range bounds are
    // literals and the body cannot leave early: the back edge below
    // carries it as loop metadata.
    let trip_tok: Option<u32> = {
        let on = !f.cx.opts.unchecked && !f.cx.opts.no_facts && !f.cx.opts.no_loop_meta && !f.cx.is_ptx();
        if on && !blk_has_exit(&l.b) {
            range_lits.and_then(|(ln, hn)| {
                // Signed by direction: an empty range (bounds the
                // wrong way for the direction) runs zero times.
                let span = if l.down { ln - hn } else { hn - ln };
                let trip = span + if range_inclusive { 1 } else { 0 };
                if trip > 0 && trip <= i64::MAX as i128 {
                    Some(f.cx.next_loop_trip(trip))
                } else {
                    None
                }
            })
        } else {
            None
        }
    };
    let head = f.new_bb("forhead");
    let body_bb = f.new_bb("forbody");
    let done = f.new_bb("fordone");
    let else_bb = if l.e.is_some() { Some(f.new_bb("forelse")) } else { None };
    let (len_reg, base_ptr, elem_ty, borrow_each) = match &mode {
        Src::Range(lo, hi, _) => (hi.clone(), lo.clone(), Arc::new(Tk::N("usize".into(), vec![], None, None)), false),
        Src::Iter(v, _, each, b) => {
            let (et, ptr, len) = slice_of(f, v, src.l)?;
            let _ = et;
            (len, ptr, each.clone(), *b)
        }
    };
    let _ = &len_reg;
    // The counter holds the position in the iteration as written (for a range: the value).
    if let Src::Range(ref lo, _, down) = mode {
        if down {
            // A backwards range starts at its top end, hi - 1.
            let top = f.ins(&format!("sub i64 {len_reg}, 1"));
            f.emit(format!("store i64 {top}, ptr {counter}"));
            let _ = lo;
        } else {
            f.emit(format!("store i64 {base_ptr}, ptr {counter}"));
        }
    }
    let mslot = measure_slot(f, l)?;
    f.br(&head);
    f.start_bb(&head);
    let cur = f.ins(&format!("load i64, ptr {counter}"));
    // Invariants at the head may name the pass counter and (for a range) the element.
    f.push_scope();
    if let Some(nname) = &l.n {
        let slot = temp(f, &Arc::new(Tk::N("usize".into(), vec![], None, None)))?;
        f.emit(format!("store i64 {cur}, ptr {slot}"));
        f.bind_var(nname, Binding { ty: Arc::new(Tk::N("usize".into(), vec![], None, None)), place: slot });
    }
    if matches!(&mode, Src::Range(_, _, _)) {
        if let Some(Bd::V(nname)) = &l.v {
            let et = l.each.clone().map(|x| f.subst(&x)).unwrap_or_else(|| Arc::new(Tk::N("usize".into(), vec![], None, None)));
            let slot = temp(f, &et)?;
            let lt = f.cx.llty(&et)?;
            let cv = if lt == "i64" { cur.clone() } else if lt == "i1" { f.ins(&format!("trunc i64 {cur} to i1")) } else { f.ins(&format!("trunc i64 {cur} to {lt}")) };
            f.emit(format!("store {lt} {cv}, ptr {slot}"));
            f.bind_var(nname, Binding { ty: et, place: slot });
        }
    }
    loop_invariants(f, l)?;
    f.pop_scope();
    let cont = match &mode {
        Src::Range(_, hi, down) => {
            if *down {
                let lo = &base_ptr;
                f.ins(&format!("icmp sge i64 {cur}, {lo}"))
            } else {
                f.ins(&format!("icmp slt i64 {cur}, {hi}"))
            }
        }
        Src::Iter(_, _, _, _) => f.ins(&format!("icmp ult i64 {cur}, {len_reg}")),
    };
    let exit_bb = else_bb.clone().unwrap_or_else(|| done.clone());
    f.cbr(&cont, &body_bb, &exit_bb);
    f.start_bb(&body_bb);
    f.push_scope();
    // Bind the element and the pass counter.
    if let Src::Range(_, _, _) = &mode {
        if let Some(vb) = &l.v {
            let et = l.each.clone().map(|x| f.subst(&x)).unwrap_or_else(|| Arc::new(Tk::N("usize".into(), vec![], None, None)));
            let slot = temp(f, &et)?;
            let lt = f.cx.llty(&et)?;
            let cv = if lt == "i64" {
                cur.clone()
            } else if lt == "i1" {
                f.ins(&format!("trunc i64 {cur} to i1"))
            } else {
                f.ins(&format!("trunc i64 {cur} to {lt}"))
            };
            f.emit(format!("store {lt} {cv}, ptr {slot}"));
            bind_value(f, vb, &et, cv)?;
            let _ = slot;
        }
    } else if let Src::Iter(v, _, each, _) = &mode {
        let (et, ep) = elem_place(f, v, &cur, src.l)?;
        if borrow_each {
            if let Some(vb) = &l.v {
                let slot = temp(f, each)?;
                let lt = f.cx.llty(each)?;
                if matches!(&*plain(each), Tk::R(_, x) if matches!(&*plain(x), Tk::S(_))) {
                    let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {ep}, 0"));
                    let _ = s1;
                }
                let _ = lt;
                // The borrow binding holds the element pointer (or the slice for &[]T).
                if false && is_agg(&et) {
                    f.bind_value_place(vb, each, &ep)?;
                } else {
                    f.emit(format!("store ptr {ep}, ptr {slot}"));
                    bind_value(f, vb, each, ep)?;
                    let _ = slot;
                }
            }
        } else if let Some(vb) = &l.v {
            let lv = load_value(f, &et, &ep)?;
            bind_value(f, vb, &et, lv)?;
        }
    }
    if let Some(nname) = &l.n {
        // The pass counter name counts passes from 0.
        let slot = temp(f, &Arc::new(Tk::N("usize".into(), vec![], None, None)))?;
        f.emit(format!("store i64 {cur}, ptr {slot}"));
        f.bind_var(nname, Binding { ty: Arc::new(Tk::N("usize".into(), vec![], None, None)), place: slot });
    }
    measure_head(f, l, &mslot)?;
    // Continue goes through the increment, not the head: the counter must move.
    let incr_bb = f.new_bb("forincr");
    f.loops.push(LoopCtx { label: l.label.as_ref().map(|x| x.to_string()), break_bb: done.clone(), continue_bb: incr_bb.clone(), depth: f.depth - 1 });
    let r = compile_stmts(f, &l.b);
    f.loops.pop();
    if !f.dead {
        run_defers_depth(f, f.depth, false);
        f.br(&incr_bb);
    }
    f.start_bb(&incr_bb);
    let cur2 = f.ins(&format!("load i64, ptr {counter}"));
    let nxt = if let Src::Range(_, _, true) = &mode {
        f.ins(&format!("sub i64 {cur2}, 1"))
    } else {
        f.ins(&format!("add i64 {cur2}, 1"))
    };
    f.emit(format!("store i64 {nxt}, ptr {counter}"));
    match trip_tok {
        Some(tok) => f.br_loop(&head, tok),
        None => f.br(&head),
    }
    f.pop_scope();
    if let Some(eb) = &else_bb {
        f.start_bb(eb);
        if let Some(e) = &l.e {
            compile_block(f, e)?;
        }
        if !f.dead {
            f.br(&done);
        }
    }
    f.start_bb(&done);
    if let Some(p) = consumed {
        f.emit(format!("call void @gab_free(ptr {p})"));
    }
    r
}

impl<'a> FnCtx<'a> {
    pub fn bind_value_place(&mut self, b: &Bd, ty: &Ty, place: &str) -> R<()> {
        match b {
            Bd::V(n) => {
                self.bind_var(n, Binding { ty: ty.clone(), place: place.to_string() });
                Ok(())
            }
            Bd::Tup(parts) => bind_place_parts(self, parts, ty, place),
            Bd::Skip => Ok(()),
        }
    }
    pub fn decl_module(&self) -> usize {
        self.cx.p.d(self.info.decl).m
    }
}

fn slice_like_ty(t: &Ty) -> bool {
    let t = plain(t);
    match &*t {
        Tk::S(_) | Tk::A(..) => true,
        Tk::R(_, x) => slice_like_ty(x),
        Tk::N(n, ..) => {
            matches!(&**n, "vec" | "group_memory" | "drain" | "pages" | "batch_of")
                || held(&t).map_or(false, |(_, fat)| fat)
        }
        _ => false,
    }
}

fn loop_for_next(f: &mut FnCtx, s: &S, l: &Loop, src_val: Val) -> R<()> {
    let src_ty = deref_ty_pub(&plain(&src_val.ty));
    let each = l.each.clone().map(|x| f.subst(&x)).unwrap_or_else(|| src_ty.clone());
    let head = f.new_bb("nexthead");
    let body_bb = f.new_bb("nextbody");
    let done = f.new_bb("nextdone");
    let else_bb = if l.e.is_some() { Some(f.new_bb("nextelse")) } else { None };
    let exit_bb = else_bb.clone().unwrap_or_else(|| done.clone());
    let src_place = src_val.v.clone();
    // The built-in passes walk has no `next` declaration to call; passes_next is its body.
    if std::env::var("GAB_DEBUG").is_ok() {
        eprintln!("loop_for_next src={} method={:?}", show(&src_ty), f.cx.p.method(&src_ty, "next"));
    }
    let passes_synth: Option<Call> = if f.cx.p.method(&src_ty, "next").is_none() && ntype(&src_ty) == "passes" {
        let slot = temp(f, &src_ty)?;
        f.copy_mem(&src_ty, &slot, &src_place);
        f.bind_var("$passes_src", Binding { ty: src_ty.clone(), place: slot.clone() });
        let recv_expr = Arc::new(E { k: K::Id("$passes_src".into()), l: s.l, ty: Some(src_ty.clone()), steps: 0 });
        let dummy_f = Arc::new(E { k: K::Id("next".into()), l: s.l, ty: None, steps: 0 });
        Some(Call {
            f: dummy_f,
            a: vec![],
            fun: None,
            ctor: None,
            recv: Some(recv_expr),
            drv: None,
            failt: None,
            never: false,
            b: Default::default(),
        })
    } else {
        None
    };
    let info_idx: Option<usize> = if passes_synth.is_none() {
        let next_di = f
            .cx
            .p
            .method(&src_ty, "next")
            .ok_or_else(|| notr(&format!("next of {}", show(&src_ty)), s.l))?;
        let mut bind: Bind = Bind::new();
        bind.insert("Self".to_string(), src_ty.clone());
        for ((g, _), a) in f.cx.p.d(next_di).gens.iter().zip(targs(&src_ty).iter()) {
            bind.insert(g.to_string(), a.clone());
        }
        let ii = f.cx.instance(next_di, &bind);
        if ii == usize::MAX {
            return Err(notr("next instance", s.l));
        }
        Some(ii)
    } else {
        None
    };
    let mslot = measure_slot(f, l)?;
    f.br(&head);
    f.start_bb(&head);
    if f.cx.opts.check {
        for (k2, c2) in &l.cl {
            if &**k2 == "invariant" {
                super::val::check_clause(f, c2, "invariant")?;
            }
        }
    }
    let dummy = Arc::new(E { k: K::Lit("INT".into(), "0".into(), 0), l: s.l, ty: Some(each.clone()), steps: 0 });
    let res = if let Some(synth) = &passes_synth {
        super::ops::passes_next(f, &dummy, synth, &each)?
    } else {
        let info = f.cx.fns[info_idx.unwrap()].clone();
        super::call::emit_call_values(f, &dummy, &info, vec![src_place.clone()], &info.result, None, None)?
    };
    let failed = match &res.fail_flag {
        Some(flag) => {
            let b = f.ins(&format!("load i8, ptr {flag}"));
            f.ins(&format!("icmp ne i8 {b}, 0"))
        }
        None => "false".into(),
    };
    f.cbr(&failed, &exit_bb, &body_bb);
    f.start_bb(&body_bb);
    f.push_scope();
    if let Some(vb) = &l.v {
        if matches!(&*plain(&each), Tk::R(..)) {
            bind_value(f, vb, &each, res.v.clone())?;
        } else {
            bind_value(f, vb, &each, res.v.clone())?;
        }
    }
    measure_head(f, l, &mslot)?;
    f.loops.push(LoopCtx {
        label: l.label.as_ref().map(|x| x.to_string()),
        break_bb: done.clone(),
        continue_bb: head.clone(),
        depth: f.depth - 1,
    });
    let r = compile_stmts(f, &l.b);
    f.loops.pop();
    if !f.dead {
        run_defers_depth(f, f.depth, false);
        f.br(&head);
    }
    f.pop_scope();
    if let Some(eb) = &else_bb {
        f.start_bb(eb);
        if let Some(e) = &l.e {
            compile_block(f, e)?;
        }
        if !f.dead {
            f.br(&done);
        }
    }
    f.start_bb(&done);
    r
}
