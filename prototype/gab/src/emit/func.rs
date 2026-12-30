//! Emitting one monomorphized function, its kernel wrapper, and thread trampolines.
//!
//! Calling convention (one shape for direct calls, function values, dyn
//! calls, thread trampolines and the exports in `driver.rs`):
//!
//! - A function whose result is 1..=16 bytes, which has no error type, is
//!   not a kernel and is not emitted for PTX returns `{ result, i1 }` in
//!   registers: the i1 is the failed flag. Its signature carries no
//!   `%out.result`/`%out.failed` pointers; the callee keeps local slots of
//!   the same names' roles and loads them into the returned pair at every
//!   exit. Callers store the extracted result into an ordinary (zeroed)
//!   temporary, whose address no longer escapes, so the optimizer promotes
//!   it instead of memory-carrying every call.
//! - Every other function keeps the out-pointer shape:
//!   `void (ptr %out.result, ptr %out.failed[, ptr %out.error], params...[, ptr %env])`.
//!   Kernels always keep it (a PTX kernel returns nothing), as does any
//!   function with an error type, a result over 16 bytes or of unknown size.
//! - Parameters travel by value in a register when their LLVM type is a
//!   scalar, a slice `{ptr, i64}`, a held `{ptr}` or a small aggregate of
//!   at most 16 bytes (`param_reg_lt`); larger storage, locks and atomics
//!   travel as a pointer to the caller's storage (`param_by_ptr`). The
//!   callee immediately stores a by-value parameter into its place alloca,
//!   which address-taken analysis promotes when the parameter is only read.
//! - Thread trampolines and the entry thunks are ordinary callers of this
//!   convention: they capture a register result and store it (and the
//!   failed flag as a byte) into the thread record at the same offsets the
//!   out-pointer shape used, so a reader of the record sees no difference.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::types::*;
use crate::vc::prog::*;
use std::collections::HashMap;

pub fn abi_param_type(cx: &mut Cx, t: &Ty) -> R<String> {
    let t = plain(t);
    if let Tk::R(_, x) = &*t {
        if is_slice_like(x) {
            return Ok("%gab.slice".into());
        }
        return Ok("ptr".into());
    }
    if matches!(&*t, Tk::S(_)) || is_pages(&t) {
        return Ok("%gab.slice".into());
    }
    if held(&t).is_some() {
        let (_, fat) = held(&t).unwrap();
        return Ok(if fat { "%gab.slice".into() } else { "{ ptr }".into() });
    }
    if let Some(lt) = param_reg_lt(cx, &t) {
        return Ok(lt);
    }
    if param_by_ptr(&t) {
        return Ok("ptr".into());
    }
    if matches!(&*t, Tk::D(_)) {
        return Ok("{ ptr, ptr }".into());
    }
    cx.llty(&t)
}

/// Whether a parameter of this type travels as a pointer to the caller's storage.
pub fn param_by_ptr(t: &Ty) -> bool {
    let t = plain(t);
    is_storage(&t) || lock_kind(&t).is_some() || atomic_inner(&t).is_some()
}

/// The LLVM type of a small aggregate parameter travelling by value, or
/// None when it keeps the pointer shape. Only on the CPU way: a PTX kernel
/// parameter in a wrapper is a pointer into generic memory.
pub fn param_reg_lt(cx: &mut Cx, t: &Ty) -> Option<String> {
    if cx.is_ptx() {
        return None;
    }
    let t = plain(t);
    if !is_agg(&t) || lock_kind(&t).is_some() || atomic_inner(&t).is_some() {
        return None;
    }
    // A named type whose declaration is a function type travels as the
    // {ptr, ptr} pair through storage today; keep that shape.
    if let Some(di) = tdecl(&t) {
        if &*cx.p.d(di).kind == "fn" {
            return None;
        }
    }
    let (sz, _) = size_align(&cx.p, &t, 0)?;
    if sz == 0 || sz > 16 {
        return None;
    }
    let lt = cx.llty(&t).ok()?;
    if lt.starts_with('[') || lt.contains("addrspace") {
        return None;
    }
    Some(lt)
}

/// Whether a parameter travels as a pointer under the convention above.
pub fn abi_by_ptr(cx: &mut Cx, t: &Ty) -> bool {
    param_by_ptr(t) && param_reg_lt(cx, t).is_none()
}

/// The result LLVM type of a register-returning function (see the head
/// comment), or None for the out-pointer shape.
pub fn reg_result_lt(cx: &mut Cx, info: &FnInfo) -> Option<String> {
    if info.kernel || info.error.is_some() || cx.is_ptx() {
        return None;
    }
    let t = plain(&info.result);
    if lock_kind(&t).is_some() || atomic_inner(&t).is_some() || ntype(&t) == "unit" || ntype(&t) == "never" {
        return None;
    }
    let (sz, _) = size_align(&cx.p, &t, 0)?;
    if sz == 0 || sz > 16 {
        return None;
    }
    let lt = cx.llty(&t).ok()?;
    if lt.starts_with('[') || lt.contains("addrspace") {
        return None;
    }
    Some(lt)
}

/// Emit the exit of the current function under its convention: a register
/// pair loaded from the local result/failed slots, or a plain `ret void`
/// for the out-pointer shape.
pub fn emit_ret(f: &mut FnCtx) {
    match f.reg_ret.clone() {
        Some(lt) => {
            let rv = f.ins(&format!("load {lt}, ptr {}", f.ret_out));
            let fv = f.ins(&format!("load i8, ptr {}", f.failed_slot.clone().unwrap_or_default()));
            let fb = f.ins(&format!("icmp ne i8 {fv}, 0"));
            let p1 = f.ins(&format!("insertvalue {{ {lt}, i1 }} undef, {lt} {rv}, 0"));
            let p2 = f.ins(&format!("insertvalue {{ {lt}, i1 }} {p1}, i1 {fb}, 1"));
            f.emit(format!("ret {{ {lt}, i1 }} {p2}"));
        }
        None => f.emit("ret void".into()),
    }
}

/// The alignment fact for a pointer parameter of type `t` (after
/// dereferencing): the one source for both the `align` attribute in
/// the signature and the --check trap at entry, so a wrong fact is
/// caught by its own trap (the param-align mutation).
pub fn fact_align(cx: &Cx, t: &Ty) -> u64 {
    size_align(&cx.p, &super::val::deref_ty_pub(t), 0).map(|(_, a)| a.max(1)).unwrap_or(1)
}

/// Pointer attributes the checker\'s borrow rules justify: a `&mut`/`&out`
/// parameter aliases nothing else in play, a shared `&` is not written through
/// during the call, and every borrow points at a whole value.
fn param_attrs(cx: &mut Cx, t: &Ty) -> String {
    let pt = plain(t);
    let by_ptr = abi_by_ptr(cx, &pt);
    let deref_of = |inner: &Ty| -> String {
        match size_align(&cx.p, &plain(inner), 0) {
            Some((sz, al)) if sz > 0 => {
                if cx.opts.no_facts {
                    format!(" dereferenceable({sz})")
                } else {
                    format!(" dereferenceable({sz}) align {}", fact_align(cx, inner))
                }
            }
            _ => String::new(),
        }
    };
    match &*pt {
        Tk::R(mode, inner) => {
            if is_slice_like(inner) {
                return String::new();
            }
            let mut a = format!("nonnull{}", deref_of(inner));
            if mode.contains("mut") || mode.contains("out") {
                a = format!("noalias {a}");
            } else if !mode.contains("shared") && super::types::still(&cx.p, inner, 0) {
                // `readonly` promises that nobody writes through this
                // pointer in the callee: false for an atomic or a lock
                // anywhere inside, which `&` may change.
                a = format!("readonly {a}");
            }
            format!(" {a}")
        }
        _ if by_ptr => format!(" nonnull{}", deref_of(&pt)),
        _ => String::new(),
    }
}

/// The proved range of an integer parameter, both ends inclusive and read as the type reads them, with the
/// bits of the type and whether it is signed. An end that nothing is known of is `None`, which is the end of
/// the type. Only facts that hold at the entry of the function count: what a test inside the body shows says
/// nothing about the argument.
pub fn param_range(cx: &Cx, decl: usize, name: &str, t: &Ty, abi: &str) -> Option<ParamRange> {
    let bits: u32 = abi.strip_prefix('i')?.parse().ok()?;
    if bits <= 1 || bits > 128 {
        return None;
    }
    let pt = plain(t);
    let tn = ntype(&pt);
    let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
    let unsigned = tn == "usize" || tn.strip_prefix('u').map_or(false, digits);
    let signed = tn == "isize" || tn.strip_prefix('i').map_or(false, digits);
    if !unsigned && !signed {
        return None;
    }
    // The ends of the type, where an `i128` holds them.
    let least = if signed { i128::MIN >> (128 - bits) } else { 0 };
    let greatest = if signed { Some(i128::MAX >> (128 - bits)) } else { (bits < 128).then(|| i128::MAX >> (127 - bits)) };
    let (lo, hi) = cx.entry_range(decl, name);
    let lo = lo.filter(|l| *l > least);
    let hi = hi.filter(|h| greatest.map_or(true, |g| *h < g));
    if lo.is_none() && hi.is_none() || lo.unwrap_or(least) > hi.or(greatest).unwrap_or(i128::MAX) {
        return None;
    }
    Some(ParamRange { lo, hi, bits, signed })
}

pub struct ParamRange {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
    pub bits: u32,
    pub signed: bool,
}

/// The attribute: its upper end is exclusive and wraps, so the end of the type is the value behind the greatest,
/// `0` for an unsigned type and the least value for a signed one.
fn param_range_attr(r: &ParamRange) -> String {
    let least = if r.signed { i128::MIN >> (128 - r.bits) } else { 0 };
    let end = r.hi.map_or(least, |h| h + 1);
    // Plant range-top: an open upper end is written as the greatest value
    // (exclusive), so the greatest value of the type is excluded.
    let greatest = if r.signed {
        i128::MAX >> (128 - r.bits)
    } else if r.bits < 128 {
        i128::MAX >> (127 - r.bits)
    } else {
        i128::MAX
    };
    let end = if r.hi.is_none() && gab_plant("range-top") { greatest } else { end };
    // Plant range-sign: a proved negative low end is written as 0.
    let lo = r.lo.unwrap_or(least);
    let lo = if lo < 0 && gab_plant("range-sign") { 0 } else { lo };
    format!("range(i{} {}, {})", r.bits, lo, end)
}

pub fn fn_sig_text(cx: &mut Cx, info: &FnInfo) -> R<String> {
    // Speed10 point-2 classes: noundef and range on parameters. Off in
    // unchecked builds (no proofs behind them) and per-class toggles.
    let facts_on = !cx.opts.unchecked && !cx.opts.no_facts;
    let nd = if facts_on && !cx.opts.no_noundef { "noundef " } else { "" };
    let range_on = facts_on && !cx.opts.no_range;
    let mut parts: Vec<String> = vec![];
    if reg_result_lt(cx, info).is_none() {
        let (rsz, ral) = size_align(&cx.p, &plain(&info.result), 0).map(|(s, a)| (s.max(1), a.max(1))).unwrap_or((8, 8));
        let na = if cx.opts.no_facts { "" } else { "noalias " };
        let al = if cx.opts.no_facts { String::new() } else { format!(" align {ral}") };
        parts.push(format!("ptr {nd}{na}nonnull dereferenceable({rsz}){al} %out.result"));
        parts.push(format!("ptr {nd}{na}nonnull dereferenceable(1) align 1 %out.failed"));
        if let Some(et) = &info.error {
            let (esz, eal) = size_align(&cx.p, &plain(et), 0).map(|(s, a)| (s.max(1), a.max(1))).unwrap_or((8, 8));
            let eal = if cx.opts.no_facts { String::new() } else { format!(" align {eal}") };
            parts.push(format!("ptr {nd}{na}nonnull dereferenceable({esz}){eal} %out.error"));
        }
    }
    for (i, (pname, t)) in info.params.iter().enumerate() {
        let abi = abi_param_type(cx, t)?;
        let rg = if range_on {
            param_range(cx, info.decl, pname, t, &abi).map(|r| format!(" {}", param_range_attr(&r))).unwrap_or_default()
        } else {
            String::new()
        };
        parts.push(format!("{} {nd}{}{} %a{}", abi, rg, param_attrs(cx, t), i));
    }
    if info.env_ty.is_some() {
        parts.push(format!("ptr {nd}%env"));
    }
    Ok(parts.join(", "))
}

pub fn existing_instance(cx: &mut Cx, decl: usize, bind: &Bind) -> usize {
    let i = cx.instances_find(decl, bind);
    i
}

impl Cx {
    pub fn instances_find(&mut self, decl: usize, bind: &Bind) -> usize {
        // The instance key computation lives in `instance`; reuse it by asking for the instance.
        self.instance(decl, bind)
    }

    pub fn kernel_decl(&self, decl: usize) -> Option<(String, i64)> {
        let on = self.p.d(decl).on.as_ref()?;
        let K::Call(c) = &on.k else { return None };
        let mut group = 32i64;
        for (n, e) in &c.a {
            if n.as_ref().map(|x| &**x) == Some("group") {
                let mut seen = vec![];
                if let Some(v) = const_int(&self.p, e, &mut seen) {
                    group = v as i64;
                }
            }
        }
        Some((on.l.to_string(), group))
    }
}

/// The wide lets of a body that may stand pending: bound once, a wide
/// construction with no call inside it, used exactly once — straight into
/// a record or layout field, an array slot, or the result — with no call
/// in any statement between the let and that use, so deferring its
/// construction to the use crosses no other call's effects. The stack
/// rule reads the same shape off the checked program (`limits.rs`).
fn pending_lets(f: &FnCtx, body: &Blk) -> std::collections::HashSet<String> {
    use std::collections::{HashMap, HashSet};
    let mut binds: HashMap<String, usize> = HashMap::new();
    let mut lets: Vec<(usize, String, Ex, bool)> = vec![]; // stmt pos, name, rhs, end none
    let mut uses: Vec<(usize, String, bool)> = vec![]; // stmt pos, name, is a move into a place
    let mut has_call: Vec<bool> = vec![];
    fn bd_names(b: &Bd, out: &mut Vec<String>) {
        match b {
            Bd::V(n) => out.push(n.to_string()),
            Bd::Tup(v) => {
                for x in v {
                    bd_names(x, out);
                }
            }
            Bd::Skip => {}
        }
    }
    fn walk_e(f: &FnCtx, e: &Ex, mv: bool, pos: usize, uses: &mut Vec<(usize, String, bool)>, has_call: &mut Vec<bool>) {
        match &e.k {
            K::Id(n) => uses.push((pos, n.to_string(), mv)),
            K::Call(c) => {
                has_call[pos] = true;
                let ctor = c.ctor.map_or(false, |di| {
                    let k = &f.cx.p.d(di).kind;
                    &**k == "record" || &**k == "layout"
                });
                walk_e(f, &c.f, false, pos, uses, has_call);
                if let Some(r) = &c.recv {
                    walk_e(f, r, false, pos, uses, has_call);
                }
                for (_, a) in &c.a {
                    walk_e(f, a, ctor, pos, uses, has_call);
                }
            }
            K::Arr(v) => {
                for x in v {
                    walk_e(f, x, true, pos, uses, has_call);
                }
            }
            K::Gen(a, _) => walk_e(f, a, mv, pos, uses, has_call),
            K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) => {
                walk_e(f, a, false, pos, uses, has_call);
                walk_e(f, b, false, pos, uses, has_call);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) => walk_e(f, a, false, pos, uses, has_call),
            K::Idx(a, b) => {
                walk_e(f, a, false, pos, uses, has_call);
                walk_e(f, b, false, pos, uses, has_call);
            }
            K::Fld(a, _) => walk_e(f, a, false, pos, uses, has_call),
            K::Idxn(a, v) => {
                walk_e(f, a, false, pos, uses, has_call);
                for x in v {
                    walk_e(f, x, false, pos, uses, has_call);
                }
            }
            K::Lend(a, b, c) => {
                walk_e(f, a, false, pos, uses, has_call);
                walk_e(f, b, false, pos, uses, has_call);
                walk_e(f, c, false, pos, uses, has_call);
            }
            K::Orelse(a, b) => {
                walk_e(f, a, false, pos, uses, has_call);
                walk_e(f, b, false, pos, uses, has_call);
            }
            K::Quant(_, _, r, b) | K::Sum(_, r, b) => {
                walk_e(f, r, false, pos, uses, has_call);
                walk_e(f, b, false, pos, uses, has_call);
            }
            _ => {}
        }
    }
    fn has_inner_call(e: &Ex) -> bool {
        // Any call strictly inside `e` (its root excluded by the caller).
        let mut found = false;
        fn go(e: &Ex, root: bool, found: &mut bool) {
            match &e.k {
                K::Call(c) => {
                    if !root {
                        *found = true;
                    }
                    go(&c.f, false, found);
                    if let Some(r) = &c.recv {
                        go(r, false, found);
                    }
                    for (_, a) in &c.a {
                        go(a, false, found);
                    }
                }
                K::Arr(v) => {
                    for x in v {
                        go(x, false, found);
                    }
                }
                K::Gen(a, _) | K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Fld(a, _) => go(a, false, found),
                K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) | K::Idx(a, b) | K::Orelse(a, b) => {
                    go(a, false, found);
                    go(b, false, found);
                }
                K::Idxn(a, v) => {
                    go(a, false, found);
                    for x in v {
                        go(x, false, found);
                    }
                }
                K::Lend(a, b, c) => {
                    go(a, false, found);
                    go(b, false, found);
                    go(c, false, found);
                }
                K::Quant(_, _, r, b) | K::Sum(_, r, b) => {
                    go(r, false, found);
                    go(b, false, found);
                }
                _ => {}
            }
        }
        go(e, true, &mut found);
        found
    }
    fn walk_end(f: &FnCtx, end: &End, pos: usize, uses: &mut Vec<(usize, String, bool)>, has_call: &mut Vec<bool>, binds: &mut HashMap<String, usize>, lets: &mut Vec<(usize, String, Ex, bool)>) {
        match end {
            End::Val(x) => walk_e(f, x, false, pos, uses, has_call),
            End::Block(_, b) => walk_b(f, b, uses, has_call, binds, lets),
            End::None => {}
        }
    }
    fn walk_b(
        f: &FnCtx,
        b: &Blk,
        uses: &mut Vec<(usize, String, bool)>,
        has_call: &mut Vec<bool>,
        binds: &mut HashMap<String, usize>,
        lets: &mut Vec<(usize, String, Ex, bool)>,
    ) {
        for s in b.iter() {
            let pos = has_call.len();
            has_call.push(false);
            match &s.k {
                Sk::Let(bd, _, v, end) => {
                    if let Some(ve) = v {
                        walk_e(f, ve, false, pos, uses, has_call);
                        if let Bd::V(n) = bd {
                            lets.push((pos, n.to_string(), ve.clone(), matches!(end, End::None)));
                        }
                    }
                    walk_end(f, end, pos, uses, has_call, binds, lets);
                    let mut names = vec![];
                    bd_names(bd, &mut names);
                    for n in names {
                        *binds.entry(n).or_default() += 1;
                    }
                }
                Sk::Assign(p, _, v, end) => {
                    walk_e(f, p, false, pos, uses, has_call);
                    walk_e(f, v, false, pos, uses, has_call);
                    walk_end(f, end, pos, uses, has_call, binds, lets);
                }
                Sk::Expr(x, end) => {
                    walk_e(f, x, false, pos, uses, has_call);
                    walk_end(f, end, pos, uses, has_call, binds, lets);
                }
                Sk::Assert(x) => walk_e(f, x, false, pos, uses, has_call),
                Sk::Defer(bb, _) | Sk::Block(bb) => walk_b(f, bb, uses, has_call, binds, lets),
                Sk::Return(v, end, err, parts) => {
                    if let Some(ve) = v {
                        walk_e(f, ve, true, pos, uses, has_call);
                    }
                    if let Some(ev) = err {
                        walk_e(f, ev, false, pos, uses, has_call);
                    }
                    if let Some(parts) = parts {
                        for (_, pe) in parts {
                            walk_e(f, pe, false, pos, uses, has_call);
                        }
                    }
                    walk_end(f, end, pos, uses, has_call, binds, lets);
                }
                Sk::If(x, a, e) | Sk::When(x, a, e) => {
                    walk_e(f, x, false, pos, uses, has_call);
                    walk_b(f, a, uses, has_call, binds, lets);
                    if let Some(e) = e {
                        walk_b(f, e, uses, has_call, binds, lets);
                    }
                }
                Sk::Match(x, arms) => {
                    walk_e(f, x, false, pos, uses, has_call);
                    for (pats, bb) in arms {
                        for p in pats {
                            match p {
                                Pat::Case(_, parts) => {
                                    for (_, bd) in parts {
                                        let mut names = vec![];
                                        bd_names(bd, &mut names);
                                        for n in names {
                                            *binds.entry(n).or_default() += 1;
                                        }
                                    }
                                }
                                Pat::Val(es) => {
                                    for e in es {
                                        walk_e(f, e, false, pos, uses, has_call);
                                    }
                                }
                                _ => {}
                            }
                        }
                        walk_b(f, bb, uses, has_call, binds, lets);
                    }
                }
                Sk::With(gs, bb, e) => {
                    for (_, x) in gs {
                        walk_e(f, x, false, pos, uses, has_call);
                    }
                    for (n, _) in gs {
                        if let Some(n) = n {
                            *binds.entry(n.to_string()).or_default() += 1;
                        }
                    }
                    walk_b(f, bb, uses, has_call, binds, lets);
                    if let Some(e) = e {
                        walk_b(f, e, uses, has_call, binds, lets);
                    }
                }
                Sk::Loop(l) => {
                    for (_, x) in &l.cl {
                        walk_e(f, x, false, pos, uses, has_call);
                    }
                    if let Some(x) = &l.c {
                        walk_e(f, x, false, pos, uses, has_call);
                    }
                    if let Some(x) = &l.src {
                        walk_e(f, x, false, pos, uses, has_call);
                    }
                    if let Some(bd) = &l.v {
                        let mut names = vec![];
                        bd_names(bd, &mut names);
                        for n in names {
                            *binds.entry(n).or_default() += 1;
                        }
                    }
                    walk_b(f, &l.b, uses, has_call, binds, lets);
                    if let Some(bb) = &l.e {
                        walk_b(f, bb, uses, has_call, binds, lets);
                    }
                }
                Sk::Break(_) | Sk::Continue(_) => {}
            }
        }
    }
    walk_b(f, body, &mut uses, &mut has_call, &mut binds, &mut lets);
    let mut out = HashSet::new();
    for &(pos, ref name, ref rhs, end_none) in &lets {
        if binds.get(name).copied().unwrap_or(0) != 1 || !end_none {
            continue;
        }
        if !matches!(&rhs.k, K::Call(_) | K::Arr(_) | K::Rep(..)) || has_inner_call(rhs) {
            continue;
        }
        let rty = f.subst(&ty_of(&rhs.ty));
        if !size_align(&f.cx.p, &plain(&rty), 0).map_or(false, |(sz, _)| sz > 64) {
            continue;
        }
        let mine: Vec<&(usize, String, bool)> = uses.iter().filter(|u| &u.1 == name).collect();
        if mine.len() != 1 || !mine[0].2 {
            continue;
        }
        let use_pos = mine[0].0;
        if use_pos < pos {
            continue;
        }
        if (pos + 1..use_pos).any(|p| has_call.get(p).copied().unwrap_or(false)) {
            continue;
        }
        out.insert(name.clone());
    }
    out
}

/// Names a literal of constants may stand for as a read-only global: bound
/// exactly once in this body (let, pattern or loop binding), never the root
/// of an assignment, never inside a lend or a `&mut`/`&out`, never the
/// receiver of a call.
/// Conservative in both directions that matter: a name the walk is unsure
/// about stays out, and the checker has already refused every write of an
/// immutable binding the walk cannot see.
fn const_read_lets(f: &FnCtx, body: &Blk) -> std::collections::HashSet<String> {
    use std::collections::{HashMap, HashSet};
    let mut binds: HashMap<String, usize> = HashMap::new();
    let mut bad: HashSet<String> = HashSet::new();
    fn bd_names(b: &Bd, out: &mut Vec<String>) {
        match b {
            Bd::V(n) => out.push(n.to_string()),
            Bd::Tup(v) => {
                for x in v {
                    bd_names(x, out);
                }
            }
            Bd::Skip => {}
        }
    }
    fn root_id(e: &Ex) -> Option<String> {
        match &e.k {
            K::Id(n) => Some(n.to_string()),
            K::Idx(a, _) | K::Idxn(a, _) | K::Fld(a, _) => root_id(a),
            _ => None,
        }
    }
    fn walk_e(e: &Ex, binds: &mut HashMap<String, usize>, bad: &mut HashSet<String>, lent: bool) {
        match &e.k {
            K::Id(n) => {
                if lent {
                    bad.insert(n.to_string());
                }
            }
            K::Lend(a, b, c) => {
                walk_e(a, binds, bad, true);
                walk_e(b, binds, bad, true);
                walk_e(c, binds, bad, true);
            }
            K::Un(op, a) if &**op == "&mut" || &**op == "&out" => {
                walk_e(a, binds, bad, true);
            }
            K::Call(c) => {
                if let Some(r) = &c.recv {
                    if let Some(n) = root_id(r) {
                        bad.insert(n);
                    }
                    walk_e(r, binds, bad, lent);
                }
                walk_e(&c.f, binds, bad, lent);
                for (_, a) in &c.a {
                    walk_e(a, binds, bad, lent);
                }
            }
            K::Arr(v) => {
                for x in v {
                    walk_e(x, binds, bad, lent);
                }
            }
            K::Gen(a, _) | K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Fld(a, _) => walk_e(a, binds, bad, lent),
            K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) | K::Idx(a, b) | K::Orelse(a, b) => {
                walk_e(a, binds, bad, lent);
                walk_e(b, binds, bad, lent);
            }
            K::Idxn(a, v) => {
                walk_e(a, binds, bad, lent);
                for x in v {
                    walk_e(x, binds, bad, lent);
                }
            }
            K::Quant(_, _, r, b) | K::Sum(_, r, b) => {
                walk_e(r, binds, bad, lent);
                walk_e(b, binds, bad, lent);
            }
            _ => {}
        }
    }
    fn walk_end(end: &End, binds: &mut HashMap<String, usize>, bad: &mut HashSet<String>) {
        match end {
            End::Val(x) => walk_e(x, binds, bad, false),
            End::Block(_, b) => walk_b(b, binds, bad),
            End::None => {}
        }
    }
    fn walk_b(b: &Blk, binds: &mut HashMap<String, usize>, bad: &mut HashSet<String>) {
        for s in b.iter() {
            match &s.k {
                Sk::Let(bd, _, v, end) => {
                    if let Some(ve) = v {
                        walk_e(ve, binds, bad, false);
                    }
                    walk_end(end, binds, bad);
                    let mut names = vec![];
                    bd_names(bd, &mut names);
                    for n in names {
                        *binds.entry(n).or_default() += 1;
                    }
                }
                Sk::Assign(p, _, v, end) => {
                    if let Some(n) = root_id(p) {
                        bad.insert(n);
                    }
                    walk_e(p, binds, bad, false);
                    walk_e(v, binds, bad, false);
                    walk_end(end, binds, bad);
                }
                Sk::Expr(x, end) => {
                    walk_e(x, binds, bad, false);
                    walk_end(end, binds, bad);
                }
                Sk::Assert(x) => walk_e(x, binds, bad, false),
                Sk::Defer(bb, _) | Sk::Block(bb) => walk_b(bb, binds, bad),
                Sk::Return(v, end, err, parts) => {
                    if let Some(ve) = v {
                        walk_e(ve, binds, bad, false);
                    }
                    if let Some(ev) = err {
                        walk_e(ev, binds, bad, false);
                    }
                    if let Some(parts) = parts {
                        for (_, pe) in parts {
                            walk_e(pe, binds, bad, false);
                        }
                    }
                    walk_end(end, binds, bad);
                }
                Sk::If(x, a, e) | Sk::When(x, a, e) => {
                    walk_e(x, binds, bad, false);
                    walk_b(a, binds, bad);
                    if let Some(e) = e {
                        walk_b(e, binds, bad);
                    }
                }
                Sk::Match(x, arms) => {
                    walk_e(x, binds, bad, false);
                    for (pats, bb) in arms {
                        for p in pats {
                            match p {
                                Pat::Case(_, parts) => {
                                    for (_, bd) in parts {
                                        let mut names = vec![];
                                        bd_names(bd, &mut names);
                                        for n in names {
                                            *binds.entry(n).or_default() += 1;
                                        }
                                    }
                                }
                                Pat::Val(es) => {
                                    for e in es {
                                        walk_e(e, binds, bad, false);
                                    }
                                }
                                _ => {}
                            }
                        }
                        walk_b(bb, binds, bad);
                    }
                }
                Sk::With(gs, bb, e) => {
                    for (_, x) in gs {
                        walk_e(x, binds, bad, false);
                    }
                    for (n, _) in gs {
                        if let Some(n) = n {
                            *binds.entry(n.to_string()).or_default() += 1;
                        }
                    }
                    walk_b(bb, binds, bad);
                    if let Some(e) = e {
                        walk_b(e, binds, bad);
                    }
                }
                Sk::Loop(l) => {
                    for (_, x) in &l.cl {
                        walk_e(x, binds, bad, false);
                    }
                    if let Some(x) = &l.c {
                        walk_e(x, binds, bad, false);
                    }
                    if let Some(x) = &l.src {
                        walk_e(x, binds, bad, false);
                    }
                    if let Some(bd) = &l.v {
                        let mut names = vec![];
                        bd_names(bd, &mut names);
                        for n in names {
                            *binds.entry(n).or_default() += 1;
                        }
                    }
                    walk_b(&l.b, binds, bad);
                    if let Some(bb) = &l.e {
                        walk_b(bb, binds, bad);
                    }
                }
                Sk::Break(_) | Sk::Continue(_) => {}
            }
        }
    }
    let _ = f;
    walk_b(body, &mut binds, &mut bad);
    binds.into_iter().filter(|(n, c)| *c == 1 && !bad.contains(n)).map(|(n, _)| n).collect()
}

pub fn emit_fn(cx: &mut Cx, info: &FnInfo) -> R<(String, u64)> {
    let decl = cx.p.d(info.decl).clone_decl();
    let sig_params = info.params.clone();
    let result_ty = info.result.clone();
    let error_ty = info.error.clone();
    let mut f = FnCtx {
        cx,
        info: info.clone(),
        bind: info.bind.clone(),
        lines: vec![],
        n: 0,
        bb: 0,
        scopes: vec![HashMap::new()],
        pending: vec![HashMap::new()],
        dests: vec![],
        zeroed: false,
        pending_ok: std::collections::HashSet::new(),
        const_ok: std::collections::HashSet::new(),
        defers: vec![],
        depth: 0,
        loops: vec![],
        ret_out: "%out.result".into(),
        err_out: if error_ty.is_some() { Some("%out.error".into()) } else { None },
        failed_slot: Some("%out.failed".into()),
        reg_ret: None,
        result_ty: result_ty.clone(),
        error_ty: error_ty.clone(),
        entry_bb: "entry".into(),
        entry_allocas: vec![],
        measure_slot: None,
        measure_prev: None,
        in_clause: false,
        cur_bb: "entry".into(),
        dead: false,
        olds: HashMap::new(),
        lane_place: None,
        group_place: None,
        grid_place: None,
        subgroup_place: None,
        grid_total: None,
        err_slots: HashMap::new(),
        entry_end: 0,
        frame_bytes: 0,
        plant_wide_slots: vec![],
        life_scopes: vec![vec![]],
        term_at: None,
        captures: vec![],
        field_index: HashMap::new(),
        inv_places: std::collections::HashSet::new(),
        inv_scopes: HashMap::new(),
        mut_places: HashMap::new(),
        fn_scopes: vec![],
        fn_dom: None,
        mutate_alias: std::env::var_os("GAB_MUTATE_ALIAS").is_some(),
    };
    if let Some(body) = &decl.body {
        let ok = pending_lets(&f, body);
        f.pending_ok = ok;
        let ok = const_read_lets(&f, body);
        f.const_ok = ok;
    }
    if std::env::var("GAB_DEBUG").is_ok() {
        eprintln!("emit fn {} decl {} {} params=[{}]", info.name, info.decl, decl.name, info.params.iter().map(|x| show(&x.1)).collect::<Vec<_>>().join(","));
    }
    let reg_lt = reg_result_lt(f.cx, info);
    let sig = fn_sig_text(f.cx, info)?;
    // Internal linkage: every emitted program is one module whose only
    // entry is main, so no user function is reachable from outside; that
    // leaves inlining and specialization to the LLVM optimizer.
    let ret_ty = match &reg_lt {
        Some(lt) => format!("{{ {lt}, i1 }}"),
        None => "void".to_string(),
    };
    // inlinehint, not alwaysinline: the zeroed-temporary shape inflates the
    // inliner's cost model, so small hot helpers (a map seek, a node search)
    // stay out of line at the default threshold and every caller pays the
    // call. A hint only lowers the threshold; recursive and large functions
    // are still left alone by the optimizer's own bounds.
    let how = match f.cx.p.d(info.decl).attrs.iter().find_map(|a| a.strip_prefix("inline.")) {
        Some("rare") => "noinline cold",
        Some("never") => "noinline",
        Some("always") => "inlinehint always",
        _ => "inlinehint",
    };
    f.emit(format!("define internal {ret_ty} @{}({sig}) {how} {{", info.name));
    f.start_bb("entry");
    if reg_lt.is_some() {
        // Local result/failed slots in place of the out parameters; every
        // exit loads them into the returned pair (see `emit_ret`).
        f.reg_ret = reg_lt;
        let rp = f.alloca(&result_ty, false)?;
        f.ret_out = rp;
        let fs = f.alloca(&Arc::new(Tk::N("i8".into(), vec![], None, None)), false)?;
        f.failed_slot = Some(fs);
        f.err_out = None;
    }
    // Parameters into places.
    let mut param_places: Vec<(String, Ty)> = vec![];
    for (i, (n, t)) in sig_params.iter().enumerate() {
        let t = plain(t);
        let arg = format!("%a{i}");
        let place = if abi_by_ptr(f.cx, &t) {
            arg.clone()
        } else {
            let p = f.alloca(&t, false)?;
            let lt = f.cx.llty(&t)?;
            f.emit(format!("store {lt} {arg}, ptr {p}"));
            p
        };
        // The align fact of param_attrs, as a trap under --check: a
        // deliberately wrong align (mutation) must be caught here.
        let travels_ptr = match &*t {
            Tk::R(_, x) => !is_slice_like(x),
            _ => abi_by_ptr(f.cx, &t),
        };
        if f.cx.opts.check && !f.cx.opts.no_facts && travels_ptr {
            let al = fact_align(f.cx, &t);
            {
                if al > 1 {
                    let ia = f.ins(&format!("ptrtoint ptr {arg} to i64"));
                    let rem = f.ins(&format!("and i64 {ia}, {}", al - 1));
                    let ok = f.ins(&format!("icmp eq i64 {rem}, 0"));
                    f.check_trap(&ok, decl.line, "param align");
                }
            }
        }
        // The range fact of fn_sig_text, as a trap under --check: a
        // deliberately wrong bound (GAB_MUTATE_RANGE) must be caught
        // here, in the type's own reading.
        if f.cx.opts.check && !f.cx.opts.unchecked && !f.cx.opts.no_facts && !f.cx.opts.no_range {
            let abi = abi_param_type(f.cx, &t).unwrap_or_default();
            if let Some(mut r) = param_range(f.cx, info.decl, n, &t, &abi) {
                if std::env::var_os("GAB_MUTATE_RANGE").is_some() {
                    match (r.lo, r.hi) {
                        (_, Some(h)) => r.hi = Some(h - 1),
                        (Some(l), None) => r.lo = Some(l + 1),
                        (None, None) => {}
                    }
                }
                let sign = if r.signed { "s" } else { "u" };
                let mut ok0 = "true".to_string();
                if let Some(l) = r.lo {
                    ok0 = f.ins(&format!("icmp {sign}ge i{} {arg}, {l}", r.bits));
                }
                if let Some(h) = r.hi {
                    let le = f.ins(&format!("icmp {sign}le i{} {arg}, {h}", r.bits));
                    ok0 = f.ins(&format!("and i1 {ok0}, {le}"));
                }
                f.check_trap(&ok0, decl.line, "param range");
            }
        }
        // Fact roots (speed10 point 2): a plain `&` parameter whose
        // pointee nobody can write behind (`still`) roots invariant
        // places; a `&mut` parameter roots an alias scope. Tracking
        // follows field places from the binding place onward.
        if !f.cx.opts.unchecked && !f.cx.is_ptx() {
            if let Tk::R(mode, inner) = &*t {
                if !mode.contains("shared") {
                    if mode.contains("mut") {
                        let dom = match f.fn_dom {
                            Some(d) => d,
                            None => {
                                let d = f.cx.next_alias_dom();
                                f.fn_dom = Some(d);
                                d
                            }
                        };
                        let sc = f.cx.next_alias_scope();
                        f.fn_scopes.push(sc);
                        f.mut_places.insert(place.clone(), (sc, dom));
                    } else if !mode.contains("out") && !f.cx.opts.no_invariant && !is_slice_like(inner) && super::types::still(&f.cx.p, inner, 0) {
                        // A load through this place is unchanged while the
                        // borrow lives, which the scope says to the
                        // optimizer: the loads carry this alias scope from
                        // an `llvm.experimental.noalias.scope.decl` at
                        // entry, and stores through `&mut` roots list it in
                        // their `!noalias`. Under inlining the scope is
                        // re-domained with the callee copy, so a caller's
                        // writes (listing no such scope) still alias the
                        // loads and nothing moves a load above them;
                        // `still` says nobody writes behind the place, and
                        // the borrow rules keep it unwritten in the region.
                        // (Plain `!invariant.load` was unsound here: the
                        // optimizer hoisted the load above the caller's
                        // writes; btree1m read its keys before inserting
                        // them.)
                        f.inv_places.insert(place.clone());
                        let dom = match f.fn_dom {
                            Some(d) => d,
                            None => {
                                let d = f.cx.next_alias_dom();
                                f.fn_dom = Some(d);
                                d
                            }
                        };
                        let sc = f.cx.next_alias_scope();
                        f.fn_scopes.push(sc);
                        f.inv_scopes.insert(place.clone(), (sc, dom));
                        f.emit(format!("call void @llvm.experimental.noalias.scope.decl(metadata !{{!gabsc{sc}_{dom}}})"));
                    }
                }
            }
        }
        param_places.push((n.clone(), t.clone()));
        f.bind_var(n, Binding { ty: t.clone(), place: place.clone() });
        let _ = (n, place);
    }
    f.info.params = sig_params.clone();
    // Snapshots for `old(...)` in clauses, before anything runs.
    if f.cx.opts.check {
        snapshot_olds(&mut f, &decl.cl);
    }
    if let Some(env_ty) = &info.env_ty.clone() {
        bind_captures(&mut f, env_ty);
    }
    if info.kernel {
        materialize_lane_group(&mut f);
        // Lanes past the end of the grid (the rest of the last block when the total is no
        // multiple of the group) do not run the body. They also reach no barrier: a barrier
        // in the body is one they have exited before, which the PTX checker allows for
        // exactly this guard, and nothing else.
        if let (Some(total), Some(lp)) = (f.grid_total.clone(), f.lane_place.clone()) {
            let lt8 = "{ i64, i64, i64, i64, i64, i64, i64, i64 }";
            let ip = f.ins(&format!("getelementptr {lt8}, ptr {lp}, i64 0, i32 0"));
            let idx = f.ins(&format!("load i64, ptr {ip}"));
            let past = f.ins(&format!("icmp uge i64 {idx}, {total}"));
            let exit_bb = f.new_bb("lanepast");
            let cont_bb = f.new_bb("lanein");
            f.cbr(&past, &exit_bb, &cont_bb);
            f.start_bb(&exit_bb);
            emit_ret(&mut f);
            f.dead = true;
            f.start_bb(&cont_bb);
        }
    }
    if f.cx.opts.check {
        // requires, and the invariants of every parameter's record.
        check_requires(&mut f, &decl.cl)?;
        check_fn_measure(&mut f)?;
        check_param_invariants(&mut f, &param_places)?;
        if let Some(t) = &error_ty {
            let _ = t;
        }
        f.emit(format!("store i8 0, ptr {}", f.failed_slot.clone().unwrap()));
    }
    if let Some(asm) = super::own::body(&mut f, &decl.name, &param_places)? {
        emit_ret(&mut f);
        f.emit("}".to_string());
        f.finish();
        return Ok((asm + &f.lines.join("\n"), f.frame_bytes));
    }
    let body = decl.body.clone();
    if let Some(b) = &body {
        let b = b.clone();
        super::stmt::compile_block(&mut f, &b)?;
    } else {
        return Err(notr(&format!("body of {}", decl.name), decl.line));
    }
    // Fallthrough: a unit result, or a result the checker proved is always returned.
    finish_return(&mut f, None, None, true)?;
    f.dead = false;
    f.emit("}".to_string());
    // The hoisted allocas stand at the head of the entry block.
    f.finish();
    let text = f.lines.join("\n");
    let frame_bytes = f.frame_bytes;
    drop(f);
    // A kernel also gets its PTX wrapper in the PTX target, elsewhere its CPU dispatch is
    // emitted at the call site.
    Ok((text, frame_bytes))
}

fn snapshot_olds(f: &mut FnCtx, cl: &[(String, crate::vc::prog::Ex)]) {
    fn walk(f: &mut FnCtx, e: &Ex) {
        match &e.k {
            K::Call(c) => {
                if matches!(&c.f.k, K::Id(n) if &**n == "old") {
                    if let Some(a) = c.a.first() {
                        let key = std::sync::Arc::as_ptr(&a.1) as usize;
                        if !f.olds.contains_key(&key.to_string()) {
                            // The snapshot is taken by the caller of this walk through `place`;
                            // here we only record the node, taken in `check_requires` order below.
                            f.olds.insert(key.to_string(), (ty_of(&a.1.ty), String::new()));
                        }
                    }
                }
                walk(f, &c.f);
                if let Some(r) = &c.recv {
                    walk(f, r);
                }
                for (_, a) in &c.a {
                    walk(f, a);
                }
            }
            K::Bin(_, a, b) | K::Rng(_, a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => walk(f, a),
            K::Arr(v) | K::Idxn(_, v) => {
                for x in v {
                    walk(f, x);
                }
            }
            K::Rep(a, b) | K::Orelse(a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Idx(a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Fld(a, _) => walk(f, a),
            K::Lend(a, b, c) => {
                walk(f, a);
                walk(f, b);
                walk(f, c);
            }
            K::Quant(_, _, a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Sum(_, a, b) => {
                walk(f, a);
                walk(f, b);
            }
            _ => {}
        }
    }
    for (_, c) in cl {
        walk(f, c);
    }
    // Take the snapshots now: every recorded node against its place.
    let keys: Vec<(usize, Ty, String)> = f
        .olds
        .iter()
        .map(|(k, (t, _))| (k.parse::<usize>().unwrap_or(0), t.clone(), String::new()))
        .collect();
    let _ = keys;
    // The actual copies happen in `take_olds`, called with the clause expressions.
    take_olds(f, cl);
}

fn take_olds(f: &mut FnCtx, cl: &[(String, crate::vc::prog::Ex)]) {
    fn walk(f: &mut FnCtx, e: &Ex) {
        match &e.k {
            K::Call(c) => {
                if matches!(&c.f.k, K::Id(n) if &**n == "old") {
                    if let Some(a) = c.a.first() {
                        let key = (std::sync::Arc::as_ptr(&a.1) as usize).to_string();
                        if f.olds.get(&key).map_or(false, |x| x.1.is_empty()) {
                            if let Ok(place) = super::expr::place(f, &a.1) {
                                let t = place.0.clone();
                                if let Ok(slot) = f.alloca(&t, false) {
                                    f.copy_mem(&t, &slot, &place.1);
                                    f.olds.insert(key, (t, slot));
                                }
                            }
                        }
                    }
                }
                walk(f, &c.f);
                if let Some(r) = &c.recv {
                    walk(f, r);
                }
                for (_, a) in &c.a {
                    walk(f, a);
                }
            }
            K::Bin(_, a, b) | K::Rng(_, a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => walk(f, a),
            K::Arr(v) => {
                for x in v {
                    walk(f, x);
                }
            }
            K::Rep(a, b) | K::Orelse(a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Idx(a, b) => {
                walk(f, a);
                walk(f, b);
            }
            K::Fld(a, _) => walk(f, a),
            _ => {}
        }
    }
    for (_, c) in cl {
        walk(f, c);
    }
}

fn kernel_group_shape(p: &crate::vc::prog::Prog, di: usize) -> (i64, i64) {
    // (rows, cols) of one group from `on grid(..., group: [rows, cols])` or a scalar group.
    let Some(on) = &p.d(di).on else { return (1, 32) };
    if let crate::vc::prog::K::Call(c) = &on.k {
        for (n, ge) in &c.a {
            if n.as_ref().map(|x| &**x) == Some("group") {
                if let crate::vc::prog::K::Arr(items) = &ge.k {
                    let mut seen = vec![];
                    if items.len() == 2 {
                        if let (Some(r), Some(c2)) = (
                            crate::emit::types::const_int(p, &items[0], &mut seen),
                            crate::emit::types::const_int(p, &items[1], &mut seen),
                        ) {
                            return (r as i64, c2 as i64);
                        }
                    }
                }
                let mut seen = vec![];
                if let Some(g) = crate::emit::types::const_int(p, ge, &mut seen) {
                    return (1, g as i64);
                }
            }
        }
    }
    (1, 32)
}

/// The grid extents, the group size and the subgroup size of a kernel's `on grid(...)`.
pub fn kernel_grid_parts(p: &crate::vc::prog::Prog, di: usize) -> (Vec<Ex>, Option<Ex>, Option<Ex>) {
    let Some(on) = &p.d(di).on else { return (vec![], None, None) };
    let K::Call(c) = &on.k else { return (vec![], None, None) };
    let mut ds = vec![];
    let (mut group, mut subgroup) = (None, None);
    for (n, e) in &c.a {
        match n.as_ref().map(|x| &**x) {
            None => ds.push(e.clone()),
            Some("group") => group = Some(e.clone()),
            Some("subgroup") => subgroup = Some(e.clone()),
            _ => {}
        }
    }
    (ds, group, subgroup)
}

/// The grid extents as registers, evaluated where the parameters stand bound.
pub fn eval_grid_dims(f: &mut FnCtx) -> Option<Vec<String>> {
    let (ds, _, _) = kernel_grid_parts(&f.cx.p, f.info.decl);
    if ds.is_empty() {
        return None;
    }
    let mut out = vec![];
    for e in &ds {
        let v = super::val::value(f, e).ok()?;
        out.push(super::expr::as_i64(f, &v).ok()?);
    }
    Some(out)
}

pub fn materialize_lane_group(f: &mut FnCtx) {
    // Eight words: index, group number, first lane, present, row, column, size, plane.
    let mk = |f: &mut FnCtx| -> Option<String> {
        let t = Arc::new(Tk::N("lane_id".into(), vec![], None, None));
        f.alloca(&t, false).ok()
    };
    let lane = mk(f);
    let group = mk(f);
    let grid = mk(f);
    let sub = mk(f);
    let set = |f: &mut FnCtx, base: &Option<String>, vals: [String; 8]| {
        if let Some(b) = base {
            for (i, v) in vals.into_iter().enumerate() {
                let p = f.ins(&format!("getelementptr {{ i64, i64, i64, i64, i64, i64, i64, i64 }}, ptr {b}, i64 0, i32 {i}"));
                f.emit(format!("store i64 {v}, ptr {p}"));
            }
        }
    };
    let (ds_exprs, group_expr, _) = kernel_grid_parts(&f.cx.p, f.info.decl);
    let ndims = ds_exprs.len();
    let group_arr = matches!(group_expr.as_ref().map(|e| &e.k), Some(K::Arr(_)));
    let dims = eval_grid_dims(f);
    let total_reg: Option<String> = dims.as_ref().map(|ds| {
        let mut acc = ds[0].clone();
        for d in &ds[1..] {
            acc = f.ins(&format!("mul i64 {acc}, {d}"));
        }
        acc
    });
    f.grid_total = total_reg.clone();
    let clamp_present = |f: &mut FnCtx, rem: String, size: &str| -> String {
        let neg = f.ins(&format!("icmp slt i64 {rem}, 0"));
        let over = f.ins(&format!("icmp sgt i64 {rem}, {size}"));
        let capped = f.ins(&format!("select i1 {over}, i64 {size}, i64 {rem}"));
        f.ins(&format!("select i1 {neg}, i64 0, i64 {capped}"))
    };
    if f.cx.is_ptx() {
        let rd = |f: &mut FnCtx, name: &str| {
            let v = f.ins(&format!("call i32 @llvm.nvvm.read.ptx.sreg.{name}()"));
            f.ins(&format!("sext i32 {v} to i64"))
        };
        let (tx, ty, tz) = (rd(f, "tid.x"), rd(f, "tid.y"), rd(f, "tid.z"));
        let (nx, ny, nz) = (rd(f, "ntid.x"), rd(f, "ntid.y"), rd(f, "ntid.z"));
        let (bx, by, bz) = (rd(f, "ctaid.x"), rd(f, "ctaid.y"), rd(f, "ctaid.z"));
        let (gx, gy, _gz) = (rd(f, "nctaid.x"), rd(f, "nctaid.y"), rd(f, "nctaid.z"));
        macro_rules! mul { ($x:expr, $y:expr) => {{
            let yv = $y.to_string();
            let xv = $x.to_string();
            f.ins(&format!("mul i64 {xv}, {yv}"))
        }} }
        macro_rules! add { ($x:expr, $y:expr) => {{
            let yv = $y.to_string();
            let xv = $x.to_string();
            f.ins(&format!("add i64 {xv}, {yv}"))
        }} }
        let col_g = { let p = mul!(bx, nx); add!(p, tx) };
        let row_g = { let p = mul!(by, ny); add!(p, ty) };
        let plane_g = { let p = mul!(bz, nz); add!(p, tz) };
        let lin_y = mul!(ty, nx);
        let lin = add!(tx, lin_y);
        let lin_z = mul!(nx, ny);
        let lin_z = mul!(lin_z, tz);
        let lin = add!(lin, lin_z);
        let threads_y = mul!(nx, ny);
        let threads = mul!(threads_y, nz);
        // Lanes are numbered without gaps, the last extent fastest (SYNTAX 19.1).
        let (idx, row, col, plane) = if ndims >= 2 && !group_arr {
            if let Some(ds) = &dims {
                if ndims == 2 {
                    let launched_cols = mul!(&gx, &nx);
                    let launched = add!(&mul!(&row_g, &launched_cols), &col_g);
                    let r = f.ins(&format!("sdiv i64 {launched}, {}", ds[1]));
                    let c = f.ins(&format!("srem i64 {launched}, {}", ds[1]));
                    (launched, r, c, "0".to_string())
                } else {
                    let launched_cols = mul!(&gx, &nx);
                    let launched_rows = mul!(&gy, &ny);
                    let cells = mul!(&launched_rows, &launched_cols);
                    let launched = add!(&mul!(&plane_g, &cells), &add!(&mul!(&row_g, &launched_cols), &col_g));
                    let d12 = mul!(&ds[1], &ds[2]);
                    let pl = f.ins(&format!("sdiv i64 {launched}, {d12}"));
                    let rem = f.ins(&format!("srem i64 {launched}, {d12}"));
                    let r = f.ins(&format!("sdiv i64 {rem}, {}", ds[2]));
                    let c = f.ins(&format!("srem i64 {rem}, {}", ds[2]));
                    (launched, r, c, pl)
                }
            } else {
                (col_g.clone(), row_g.clone(), col_g.clone(), plane_g.clone())
            }
        } else if ndims == 2 {
            if let Some(ds) = &dims {
                let i2 = add!(&mul!(&row_g, &ds[1]), &col_g);
                (i2, row_g.clone(), col_g.clone(), plane_g.clone())
            } else {
                (col_g.clone(), row_g.clone(), col_g.clone(), plane_g.clone())
            }
        } else if ndims == 3 {
            if let Some(ds) = &dims {
                let d12 = mul!(&ds[1], &ds[2]);
                let base = add!(&mul!(&plane_g, &d12), &mul!(&row_g, &ds[2]));
                let i3 = add!(&base, &col_g);
                (i3, row_g.clone(), col_g.clone(), plane_g.clone())
            } else {
                (col_g.clone(), row_g.clone(), col_g.clone(), plane_g.clone())
            }
        } else {
            (col_g.clone(), "0".to_string(), col_g.clone(), plane_g.clone())
        };
        let gidx_y = mul!(&by, &gx);
        let gidx_z0 = mul!(&gx, &gy);
        let gidx_z = mul!(&gidx_z0, &bz);
        let group_index = add!(&add!(&bx, &gidx_y), &gidx_z);
        let first = mul!(&group_index, &threads);
        let present = match &total_reg {
            Some(total) => {
                let rem = f.ins(&format!("sub i64 {total}, {first}"));
                clamp_present(f, rem, &threads)
            }
            None => threads.clone(),
        };
        let (grow_v, gcol_v, gplane_v) = if group_arr {
            (by.clone(), bx.clone(), bz.clone())
        } else if ndims >= 2 {
            let gc = if ndims >= 2 && threads != "0" {
                f.ins(&format!("sdiv i64 {col}, {threads}"))
            } else {
                bx.clone()
            };
            (row.clone(), gc, plane.clone())
        } else {
            ("0".to_string(), bx.clone(), plane_g.clone())
        };
        let sublane = f.ins(&format!("urem i64 {lin}, 32"));
        let subidx = f.ins(&format!("udiv i64 {lin}, 32"));
        let subfirst = mul!(&subidx, "32");
        let subrem = f.ins(&format!("sub i64 {present}, {subfirst}"));
        let subpresent = clamp_present(f, subrem, "32");
        let zero = "0".to_string();
        set(f, &lane, [idx.clone(), group_index.clone(), first.clone(), present.clone(), row.clone(), col.clone(), threads.clone(), plane.clone()]);
        set(f, &group, [lin.clone(), group_index.clone(), first.clone(), present.clone(), grow_v.clone(), gcol_v.clone(), threads.clone(), gplane_v.clone()]);
        set(f, &grid, [group_index.clone(), total_reg.clone().unwrap_or_else(|| zero.clone()), first.clone(), present.clone(), grow_v.clone(), gcol_v.clone(), threads.clone(), gplane_v]);
        set(f, &sub, [sublane, subidx, subfirst, subpresent, row, col, "32".to_string(), plane]);
    } else {
        // CPU way: the dispatch loop in the caller stores the four numbers in globals.
        let idx = f.ins("load i64, ptr @gab_lane_index");
        let grp = f.ins("load i64, ptr @gab_lane_group");
        let first = f.ins("load i64, ptr @gab_lane_first");
        let present = f.ins("load i64, ptr @gab_lane_present");
        let total = f.ins("load i64, ptr @gab_lane_total");
        let gsize = f.ins("load i64, ptr @gab_lane_size");
        let within = f.ins(&format!("sub i64 {idx}, {first}"));
        let (row, col, plane) = if ndims == 2 {
            if let Some(ds) = &dims {
                let r = f.ins(&format!("sdiv i64 {idx}, {}", ds[1]));
                let c = f.ins(&format!("srem i64 {idx}, {}", ds[1]));
                (r, c, "0".to_string())
            } else {
                ("0".to_string(), idx.clone(), "0".to_string())
            }
        } else if ndims == 3 {
            if let Some(ds) = &dims {
                let d12 = f.ins(&format!("mul i64 {}, {}", ds[1], ds[2]));
                let pl = f.ins(&format!("sdiv i64 {idx}, {d12}"));
                let rem = f.ins(&format!("srem i64 {idx}, {d12}"));
                let r = f.ins(&format!("sdiv i64 {rem}, {}", ds[2]));
                let c = f.ins(&format!("srem i64 {rem}, {}", ds[2]));
                (r, c, pl)
            } else {
                ("0".to_string(), idx.clone(), "0".to_string())
            }
        } else {
            ("0".to_string(), idx.clone(), "0".to_string())
        };
        let (grows, gcols) = kernel_group_shape(&f.cx.p, f.info.decl);
        let grow_v = if grows > 0 { f.ins(&format!("sdiv i64 {row}, {grows}")) } else { row.clone() };
        let gcol_v = if gcols > 0 { f.ins(&format!("sdiv i64 {col}, {gcols}")) } else { col.clone() };
        let sublane = f.ins(&format!("urem i64 {within}, 32"));
        let subidx = f.ins(&format!("udiv i64 {within}, 32"));
        let subfirst = f.ins(&format!("mul i64 {subidx}, 32"));
        let subrem = f.ins(&format!("sub i64 {present}, {subfirst}"));
        let small = f.ins(&format!("icmp ult i64 {subrem}, 32"));
        let neg = f.ins(&format!("icmp slt i64 {subrem}, 0"));
        let capped = f.ins(&format!("select i1 {small}, i64 {subrem}, i64 32"));
        let sub_present = f.ins(&format!("select i1 {neg}, i64 0, i64 {capped}"));
        set(f, &lane, [idx.clone(), grp.clone(), first.clone(), present.clone(), row.clone(), col.clone(), gsize.clone(), plane.clone()]);
        set(f, &group, [within.clone(), grp.clone(), first.clone(), present.clone(), grow_v.clone(), gcol_v.clone(), gsize.clone(), plane.clone()]);
        set(f, &grid, [grp.clone(), total.clone(), first.clone(), present.clone(), grow_v.clone(), gcol_v.clone(), gsize.clone(), plane.clone()]);
        set(f, &sub, [sublane, subidx, subfirst, sub_present, row, col, "32".to_string(), plane]);
    }
    f.lane_place = lane;
    f.group_place = group;
    f.grid_place = grid;
    f.subgroup_place = sub;
}

fn sext(f: &mut FnCtx, v: &str) -> String {
    f.ins(&format!("sext i32 {v} to i64"))
}

/// Evaluate a `decreases` measure expression as an i64 register. A measure the
/// emitter cannot evaluate (a clause builtin such as `objects_of`) is noted and
/// skipped with its partial emission rolled back, as in `check_clause`.
pub fn eval_measure(f: &mut FnCtx, e: &Ex) -> Option<String> {
    let was_clause = f.in_clause;
    f.in_clause = true;
    let saved = (f.lines.len(), f.bb, f.n, f.dead, f.cur_bb.clone(), f.entry_allocas.len());
    let rollback = |f: &mut FnCtx| {
        let (nlines, bb, n, dead, cur_bb, nallocas) = &saved;
        f.lines.truncate(*nlines);
        f.entry_allocas.truncate(*nallocas);
        f.bb = *bb;
        f.n = *n;
        f.dead = *dead;
        f.cur_bb = cur_bb.clone();
    };
    let out = match super::val::value(f, e) {
        Ok(v) => match super::expr::as_i64(f, &v) {
            Ok(r) => Some(r),
            Err(err) => {
                rollback(f);
                f.cx.notes.push(format!("check not translated: measure {err} at line {}", e.l));
                None
            }
        },
        Err(err) => {
            rollback(f);
            f.cx.notes.push(format!("check not translated: measure {err} at line {}", e.l));
            None
        }
    };
    f.in_clause = was_clause;
    out
}

/// The `decreases` clause of a function: never below 0, and below the measure
/// its caller measured the same function at. The caller's value is restored on
/// every exit (`finish_return`).
pub fn check_fn_measure(f: &mut FnCtx) -> R<()> {
    if !f.cx.opts.check {
        return Ok(());
    }
    let cl = f.cx.p.d(f.info.decl).cl.clone();
    let Some((_, e)) = cl.iter().find(|(k, _)| &**k == "decreases") else { return Ok(()) };
    let name = format!("gab_meas_{}", f.info.decl);
    if f.cx.global_seen.insert(name.clone()) {
        let tl = if f.cx.is_ptx() { "" } else { "thread_local " };
        f.cx.globals.push(format!("@{name} = {tl}global i64 -1"));
    }
    let Some(cur) = eval_measure(f, e) else { return Ok(()) };
    let prev = f.ins(&format!("load i64, ptr @{name}"));
    let nonneg = f.ins(&format!("icmp sge i64 {cur}, 0"));
    let first = f.ins(&format!("icmp slt i64 {prev}, 0"));
    let falls = f.ins(&format!("icmp slt i64 {cur}, {prev}"));
    let either = f.ins(&format!("or i1 {first}, {falls}"));
    let ok = f.ins(&format!("and i1 {nonneg}, {either}"));
    f.check_trap(&ok, e.l, "measure falls");
    f.emit(format!("store i64 {cur}, ptr @{name}"));
    f.measure_slot = Some(name);
    f.measure_prev = Some(prev);
    Ok(())
}

/// The `ensures` clauses at a normal exit, with `result` bound to the result place.
fn check_ensures(f: &mut FnCtx) -> R<()> {
    if !f.cx.opts.check {
        return Ok(());
    }
    let cl = f.cx.p.d(f.info.decl).cl.clone();
    for (k, c) in &cl {
        if &**k == "ensures" {
            f.push_scope();
            f.bind_var("result", Binding { ty: f.result_ty.clone(), place: f.ret_out.clone() });
            super::val::check_clause(f, c, "ensures")?;
            f.pop_scope();
        }
    }
    Ok(())
}

pub fn check_requires(f: &mut FnCtx, cl: &[(String, crate::vc::prog::Ex)]) -> R<()> {

    for (k, c) in cl {
        if &**k == "requires" {
            super::val::check_clause(f, c, &format!("requires at line {}", c.l))?;
        }
    }
    Ok(())
}

pub fn check_param_invariants(f: &mut FnCtx, params: &[(String, Ty)]) -> R<()> {
    let mut todo: Vec<(Ty, String, bool)> = vec![];
    for (n, t) in params {
        let is_borrow = matches!(&*plain(t), Tk::R(..));
        let deref = {
            let mut x = plain(t);
            while let Tk::R(_, y) = &*x {
                x = plain(y);
            }
            x
        };
        if let Some(di) = tdecl(&deref) {
            if !f.cx.p.d(di).inv.is_empty() {
                if let Some(b) = f.lookup(n) {
                    todo.push((deref.clone(), b.place, is_borrow));
                }
            }
        }
    }
    for (t, place, is_borrow) in todo {
        let di = tdecl(&t).unwrap();
        let fields = field_types(&f.cx.p, &t).unwrap_or_default();
        f.push_scope();
        // A borrow parameter's place holds the pointer; load it before field access.
        let base = if is_borrow {
            f.ins(&format!("load ptr, ptr {place}"))
        } else {
            place.clone()
        };
        for (fname, fty) in &fields {
            if let Ok(fp) = super::expr::field_place_of(f, &t, &base, fname) {
                f.bind_var(fname, Binding { ty: fty.clone(), place: fp });
            }
        }
        // The invariant may name the type's own generics (Short's N in `used <= N`):
        // bind each constant generic from the parameter type's arguments.
        let gen_consts: Vec<(String, i64)> = f.cx.p.d(di)
            .gens
            .iter()
            .zip(targs(&t).iter())
            .filter_map(|((g, _), a)| match &*plain(a) {
                Tk::C(s) => s.parse::<i64>().ok().map(|v| (g.to_string(), v)),
                _ => None,
            })
            .collect();
        for (g, v) in gen_consts {
            if let Ok(slot) = f.alloca(&Arc::new(Tk::N("i64".into(), vec![], None, None)), false) {
                f.emit(format!("store i64 {v}, ptr {slot}"));
                f.bind_var(&g, Binding { ty: Arc::new(Tk::N("usize".into(), vec![], None, None)), place: slot });
            }
        }
        // The invariant speaks in the declaring type's generics (Map's K, V in
        // `places[i].is_some()`); bind them from this parameter type's arguments
        // for the duration of the check.
        let saved_bind: Vec<(String, Option<Ty>)> = f.cx.p.d(di)
            .gens
            .iter()
            .zip(targs(&t).iter())
            .map(|((g, _), a)| {
                let prev = f.bind.get(&**g).cloned();
                f.bind.insert(g.to_string(), a.clone());
                (g.to_string(), prev)
            })
            .collect();
        for inv in f.cx.p.d(di).inv.clone() {
            super::val::check_clause(f, &inv, "invariant")?;
        }
        for (g, prev) in saved_bind {
            match prev {
                Some(v) => {
                    f.bind.insert(g, v);
                }
                None => {
                    f.bind.remove(&g);
                }
            }
        }
        f.pop_scope();
    }
    Ok(())
}

/// The shared exit sequences.
pub fn finish_return(f: &mut FnCtx, result: Option<Val>, err: Option<(Ty, String)>, fallthrough: bool) -> R<()> {
    super::stmt::run_defers(f, 0, err.is_some());
    if f.dead {
        // A defer ended in an exit of its own; this way is closed.
        return Ok(());
    }
    if let Some((et, ev)) = err {
        if let Some(out) = f.err_out.clone() {
            let lt = f.cx.llty(&et)?;
            let _ = lt;
            super::expr::store_value(f, &et, &out, &ev);
        }
        if let Some(slot) = f.failed_slot.clone() {
            f.emit(format!("store i8 1, ptr {slot}"));
        }
    } else {
        if let Some(slot) = f.failed_slot.clone() {
            f.emit(format!("store i8 0, ptr {slot}"));
        }
        if let Some(v) = result {
            // A result built straight into the out place is already there.
            if v.v != f.ret_out {
                super::expr::store_value(f, &v.ty, &f.ret_out.clone(), &v.v);
            }
        } else if fallthrough {
            // The caller's out slot is zeroed; a unit result needs nothing.
        }
        check_ensures(f)?;
        if f.dead {
            return Ok(());
        }
    }
    if let (Some(slot), Some(prev)) = (&f.measure_slot.clone(), &f.measure_prev.clone()) {
        f.emit(format!("store i64 {prev}, ptr @{slot}"));
    }
    // Defers ran and the result stands in the out place; every
    // lifetime ends on this way out.
    f.life_end_from(0);
    emit_ret(f);
    f.dead = true;
    Ok(())
}

pub fn ensure_kernel_globals(cx: &mut Cx) {
    for n in ["gab_lane_index", "gab_lane_group", "gab_lane_first", "gab_lane_present", "gab_lane_total", "gab_lane_size"] {
        if cx.global_seen.insert(n.to_string()) {
            cx.globals.push(format!("@{n} = thread_local global i64 0"));
        }
    }
}

pub fn bind_captures(f: &mut FnCtx, env_ty: &Ty) {
    let decl = f.cx.p.d(f.info.decl).clone_decl();
    let Some(body) = &decl.body else { return };
    let tys: Vec<Ty> = match &*plain(env_ty) {
        Tk::Tup(v) => v.iter().map(|x| x.1.clone()).collect(),
        _ => vec![],
    };
    // An env instance's parameters are the literal's explicit ones (the
    // captures were trimmed in `instance_env`): free names are read against
    // them, and each capture is bound to its env field below.
    let all_params: Vec<String> = f.info.params.iter().map(|x| x.0.clone()).collect();
    let explicit: Vec<String> = all_params.clone();
    let free = super::ops::free_vars(body, &explicit);
    let lt = match f.cx.llty(env_ty) {
        Ok(x) => x,
        Err(_) => return,
    };
    for (i, name) in free.iter().enumerate() {
        let Some(t) = tys.get(i) else { break };
        let fp = f.ins(&format!("getelementptr {lt}, ptr %env, i64 0, i32 {i}"));
        f.bind_var(name, Binding { ty: t.clone(), place: fp });
    }
}
