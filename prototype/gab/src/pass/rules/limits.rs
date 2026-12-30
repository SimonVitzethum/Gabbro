//! What a target, a policy or a stack has too little of: instances without end, the stack of an entry, rights that no
//! table has, rows of memory between domains, the code of a kernel beside the arguments of another.
use super::super::Func;
use super::Cx;
use crate::base::ast::{Bind, Body, End, Ep, Pat, Sk, K};
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::sem::ty::*;
use crate::sem::typ::literal_value;
use crate::sem::Decl;
use std::sync::Arc;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// One call in a body: whom it calls, the expression it calls through, and its arguments.
struct Site {
    callee: Option<Di>,
    call: Ep,
    via: Ep,
    args: Vec<(Option<Name>, Ep)>,
    method: bool,
    /// The type a `for` goes over, whose `next` this is.
    next: Option<T>,
}

/// What the calls of a body stand for, where they are known in that body: the named
/// functions its locals and record fields were built or set with, by function.
struct Flow {
    sites: HashMap<Di, Vec<Site>>,
    locals: HashMap<Di, HashMap<String, Di>>,
    fields: HashMap<(Di, String), Di>,
}

pub fn check(x: &mut Cx) {
    // Frames are counted per instance, as they are called: a generic
    // function's frame is that of the instance on the way (`frame_of`).
    let mut frames = Frames { cache: HashMap::new(), instances: HashMap::new(), why: HashMap::new(), unknown: None, rounds: HashMap::new() };
    for f in x.all.clone() {
        if x.mine(&f) {
            instances(x, &f);
            rights(x, &f);
        }
    }
    // What may stand for a function type, from every giving in the program. The
    // representative of a function type is made anew wherever it is read, so the
    // type is known by its module and name.
    let cand = super::ways::values(x.s);
    // The calls of every body, with what their function values stand for there.
    let mut flow = Flow { sites: HashMap::new(), locals: HashMap::new(), fields: HashMap::new() };
    for di in 0..x.s.decls.len() as u32 {
        let di = Di(di);
        if x.s.d(di).kind != "fn" || x.s.d(di).body.is_none() {
            continue;
        }
        x.s.effects(di);
        let Some(body) = x.s.known(di).body.clone() else { continue };
        let mut sites = vec![];
        super::ways::each_run(&body, &mut |e| {
            let info = x.s.i(e).clone();
            if let Some(n) = info.next {
                let next = Some(info.ty.deref().clone());
                sites.push(Site { callee: Some(n), call: e.clone(), via: e.clone(), args: vec![], method: true, next });
            }
            let Some((via, args)) = e.call() else { return };
            let callee = info.func.or_else(|| match &x.s.i(via).ty {
                T::Fn(d) | T::Method(d, ..) => Some(*d),
                T::N(_, _, Some(d), _) if x.s.is_function_type(*d) => Some(*d),
                _ => None,
            });
            sites.push(Site { callee, call: e.clone(), via: via.clone(), args: args.clone(), method: info.receiver.is_some(), next: None });
        });
        flow.sites.insert(di, sites);
        {
            let body2 = body.clone();
            super::ways::each_run(&body2, &mut |e| {
                let info = x.s.i(e).clone();
                let Some(bound) = &info.bound else { return };
                if bound.values().any(|v| v.has_gen()) {
                    return;
                }
                let mut targets: Vec<Di> = vec![];
                if let Some(c) = info.func {
                    targets.push(c);
                }
                if let Some(c) = info.ctor {
                    targets.push(c);
                }
                if let crate::base::ast::K::Gen(a, _) = &e.k {
                    if let crate::base::ast::K::Id(n) = &a.k {
                        if let Some(d0) = x.s.find_d(x.s.d(di).m, n) {
                            targets.push(d0);
                        }
                    }
                }
                if let Some((via, _)) = e.call() {
                    match &x.s.i(via).ty {
                        T::Fn(d) | T::Method(d, ..) => targets.push(*d),
                        T::N(_, _, Some(d), _) if x.s.is_function_type(*d) => {
                            let dd = x.s.d(*d);
                            if let Some(set) = cand.get(&(dd.m.0, dd.name.to_string())) {
                                targets.extend(set.iter().copied());
                            }
                        }
                        _ => {}
                    }
                }
                let v: Bound = bound.iter().map(|(k, v)| (*k, v.clone())).collect();
                for c in targets {
                    let list = frames.instances.entry(c).or_default();
                    if !list.contains(&v) {
                        list.push(v.clone());
                    }
                }
            });
        }
        let flat: HashMap<String, Di> = crate::pass::steps::local_bindings(x.s, di, &body)
            .into_iter()
            .map(|((_, n), g)| (n.to_string(), g))
            .collect();
        flow.locals.insert(di, flat);
        flow.fields.extend(crate::pass::steps::field_bindings(x.s, di, &body));
    }
    let mut memo: HashMap<Di, u64> = HashMap::new();
    let handler_list = handler_needs(x, &mut frames, &cand, &flow, &mut memo);
    let mut handler_cache: HashMap<Mi, u64> = HashMap::new();
    for f in x.all.clone() {
        if x.mine(&f) {
            stack(x, &f, &mut frames, &cand, &flow, &handler_list, &mut handler_cache, &mut memo);
        }
    }
    pools(x, &mut frames, &cand, &flow, &handler_list, &mut handler_cache, &mut memo);
    prepares(x, &mut frames, &cand, &flow, &mut memo);
    for f in x.all.clone() {
        if x.s.d(f.i).interface.is_none() {
            continue;
        }
        let mut need: u64 = 0;
        for h in super::ways::runs(x.s, f.i, None) {
            if h != f.i {
                need = need.max(deepest_entry(x, h, &mut frames, &cand, &flow, &mut memo));
            }
        }
        if need > 0 {
            let iface = x.s.d(f.i).interface.map(|i| x.s.d(i));
            let key = format!(
                "{}|{}|{}",
                iface.map_or_else(|| x.s.mod_name(&f.d).to_string(), |d| x.s.mod_name(&d).to_string()),
                f.d.owner.unwrap_or(""),
                f.d.name
            );
            if let Ok(mut m) = MODULE_NEEDS.lock() {
                let e = m.entry(key).or_insert(0);
                *e = (*e).max(need);
            }
        }
    }
    let every: Vec<_> = x.s.all_mods().flat_map(|m| x.s.m(m).all()).map(|i| x.s.d(i)).collect();
    for m in x.programs.clone() {
        rows(x, m, &every);
        kernels(x, m);
    }
    count(x);
}

/// A generic function that comes back to itself with a larger type has instances without end.
fn instances(x: &mut Cx, f: &Func) {
    let gens = f.d.gen_names();
    let mut found = None;
    f.each_expr(&mut |e| {
        let i = x.s.i(e);
        let (Some(to), Some(b)) = (i.func, &i.bound) else { return };
        if e.call().is_none() || to != f.i && !x.reaches(to, f.i) {
            return;
        }
        let larger = |t: &T| !matches!(t, T::Gen(_)) && gens.iter().any(|g| t.mentions(g));
        if let Some((g, t)) = b.iter().find(|(_, t)| larger(t)) {
            found.get_or_insert((e.l, format!("{g} = {t} in each round")));
        }
    });
    if let Some((l, text)) = found {
        x.r.refuse(&f.d, l, "limit-exceeded", text);
    }
}

/// Every instance that a function without parameters needs: how deep one is made by another, and how many there are.
fn count(x: &mut Cx) {
    const DEEPEST: usize = 16;
    let all: BTreeMap<Di, Func> = x.all.iter().map(|f| (f.i, f.clone())).collect();
    let most = x.programs.clone().into_iter().filter_map(|m| x.s.policy_number(m, "instances")).min().unwrap_or(4096);
    let mut makes: BTreeMap<Di, Vec<(usize, Di, Bound)>> = BTreeMap::new();
    for f in all.values() {
        let mut v = vec![];
        f.each_expr(&mut |e| {
            let i = x.s.i(e);
            let (Some(to), Some(b)) = (i.func, &i.bound) else { return };
            if e.call().is_some() && !x.s.d(to).gens.is_empty() {
                v.push((e.l, to, (**b).clone()));
            }
        });
        makes.insert(f.i, v);
    }
    if let Some(d) = x.ways.endless.map(|i| x.s.d(i)) {
        x.r.refuse_whole(&d, "limit-exceeded", "its instances have no end");
        return;
    }
    let mut seen = BTreeSet::new();
    let mut open: VecDeque<(Di, Bound, usize)> =
        all.values().filter(|f| f.d.gens.is_empty()).map(|f| (f.i, Bound::new(), 0)).collect();
    while let Some((i, b, depth)) = open.pop_front() {
        for (l, to, with) in makes.get(&i).into_iter().flatten() {
            let bound: Bound = with.iter().map(|(k, t)| (*k, x.s.subst(t, &b))).collect();
            let key = bound.values().map(|t| t.to_string()).collect::<Vec<_>>().join(", ");
            if !seen.insert((*to, key)) {
                continue;
            }
            if depth == DEEPEST || seen.len() > most {
                let text = if depth == DEEPEST { "deeper than 16".into() } else { format!("more than {most}") };
                x.r.refuse(&all[&i].d, *l, "limit-exceeded", text);
                return;
            }
            open.push_back((*to, bound, depth + 1));
        }
    }
}

/// The tables of a processor have no page that a space or a guest may write and not read.
fn rights(x: &mut Cx, f: &Func) {
    let mut found = vec![];
    f.each_expr(&mut |e| {
        if let K::Lend(..) = &e.k {
            let t = x.s.i(e).ty.to_string();
            if rx(r"\b(space|guest), \.write\]").is(&t) {
                found.push((e.l, t));
            }
        }
    });
    for (l, t) in found {
        x.r.refuse(&f.d, l, "capability-missing", t);
    }
}

/// What a call saves besides the variables: the registers and the address it returns to.
const SAVED: u64 = 128;

/// The frames counted so far, by declaration and the types the instance is
/// called with (`None` where a size in it is not known), with every concrete
/// instance the program calls, for the abstract walks (a `dyn`, a candidate
/// through a value) that cannot name their instance.
struct Frames {
    cache: HashMap<(Di, String), Option<u64>>,
    /// How often a recursive function may nest on its measure, by declaration.
    rounds: HashMap<Di, u64>,
    instances: HashMap<Di, Vec<Bound>>,
    /// Why a frame or a walk has no known need, by instance: the first
    /// sizeless type met while measuring it, so a refusal can name it
    /// instead of printing a number that is not one.
    why: HashMap<(Di, String), String>,
    /// The cause of the current walk's unknown need, if one was met.
    unknown: Option<String>,
}

/// A rule of the stack check switched off, for `stack-fuzz` planted errors.
pub fn stack_plant() -> u8 {
    static P: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *P.get_or_init(|| std::env::var("GAB_PLANT_STACK").ok().and_then(|v| v.parse().ok()).unwrap_or(0))
}

/// The frame if no register held a variable: more than any translation needs.
/// Counted besides the parameters and the `let`s: the place of a result given
/// by value (in this frame or the caller's, on the stack either way while this
/// runs), the slots of names bound by patterns, `for` and `with` that no `let`
/// holds, and the temporaries of a statement. A temporary lives to the end of
/// its statement (section 23), so the temporaries of one statement add up and
/// the frame takes the most over its statements. A size that is not known
/// makes the frame unknown (`None`): it is refused as too small wherever a
/// stack is measured against it, never counted as nothing.


/// A length expression at an instance is evaluated in one place only:
/// `Sem::len_interval` in `sem/typ.rs`, which `Sem::layout` reads. Interval
/// lengths (a constant the target fixes, with the range its declaration
/// gives) are charged at their high end by `layout`, so a frame reserves
/// the high end and never the high end of a subtracted term.

fn est(x: &mut Cx, t: &T, seen: &[Name], m: Mi, types: &Bound) -> Option<u64> {
    let _ = seen;
    if stack_plant() == 4 {
        let round = |s: u64| s.div_ceil(8).saturating_mul(8);
        return Some(if t.is_ref() { 16 } else { round(x.s.size(t).unwrap_or(16)) });
    }
    let v = x.s.layout(&x.s.subst(t, types), m, types).map(|(s, _)| s);
    if v.is_none() && stack_plant() == 7 {
        // Planted: the declaration frame, unknown sizes a word pair.
        return Some(16);
    }
    v
}

/// Whether an expression reads the named place anywhere inside it. An
/// assignment whose right-hand side reads its own place is built apart by
/// the emitter and stored, so its temporary stands: the mirror of
/// `reads_name` in the emitter. A closure literal may capture anything.
fn reads_place(e: &Ep, root: &Name) -> bool {
    match &e.k {
        K::Id(n) => n == root,
        K::Fun(_) => true,
        _ => e.parts().iter().any(|x| reads_place(x, root)),
    }
}

/// The temporaries one expression tree leaves standing to the end of its
/// statement: the outermost arrays, records and calls whose result is a
/// wide value, each counted once. `direct` holds the expressions whose place
/// is a `let`, assignment or result already counted.
fn temp_sum(x: &mut Cx, e: &Ep, direct: &BTreeSet<u32>, types: &Bound, m: Mi) -> Option<u64> {
    let wide = matches!(e.k, K::Arr(..) | K::Rep(..) | K::Call(..)) && !direct.contains(&e.id);
    if wide {
        let t = x.s.subst(&x.s.i(e).ty.clone(), types);
        let s = est(x, &t, &[], m, types)?;
        if s > 16 {
            return Some(s);
        }
    }
    if stack_plant() == 8 {
        // Planted: only the largest single array counts (the old rule).
        return Some(0);
    }
    // A wide argument built straight into the field or slot of `e` — a
    // constructor's field, an element of an array itself built into a
    // place — leaves no temporary of its own beside `e`.
    let mut child_direct: BTreeSet<u32> = direct.clone();
    match &e.k {
        K::Call(fe, args) if ctor_of(x, fe, e, m, &["record", "layout", "union"]) => {
            for (_, a) in args {
                child_direct.insert(a.id);
            }
        }
        K::Arr(elems) if direct.contains(&e.id) => {
            for el in elems {
                child_direct.insert(el.id);
            }
        }
        _ => {}
    }
    let mut sum: u64 = 0;
    for p in e.parts() {
        sum = sum.saturating_add(temp_sum(x, p, &child_direct, types, m)?);
    }
    Some(sum)
}

fn inst_key(types: &Bound) -> String {
    types.iter().map(|(n, t)| format!("{n}={t};")).collect()
}

/// A bound completed from itself: what a concrete type in it carries as
/// its own arguments (`Self = Turned[passes[[]u8], ..]` carries `S`), and
/// the associated parameters of the bounds of `gens` and of those types
/// (`K.N` where `K` is bound). Nothing is invented: a name already bound,
/// or bound only abstractly, stands as it was.
fn enriched(x: &mut Cx, types: &Bound, gens: &[(Name, Vec<Name>)], m: Mi) -> Bound {
    let mut b = types.clone();
    for _ in 0..6 {
        let mut changed = false;
        let vals: Vec<T> = b.values().cloned().collect();
        for v in &vals {
            let Some(d) = v.decl() else { continue };
            let decl = x.s.d(d);
            for (g, arg) in decl.gens.iter().zip(v.args().iter()) {
                if !b.contains_key(&g.0) {
                    b.insert(g.0, arg.clone());
                    changed = true;
                }
            }
            let before = b.len();
            x.s.add_assoc(&decl.gens.clone(), decl.m, &mut b);
            if b.len() != before {
                changed = true;
            }
        }
        let before = b.len();
        x.s.add_assoc(&gens.to_vec(), m, &mut b);
        if b.len() != before {
            changed = true;
        }
        if !changed {
            break;
        }
    }
    b
}

/// Does `t` mention a constant standing for itself (`P` bound to `Const(P)`)?
/// Such a binding is abstract, like a `Gen` of the same name: no length
/// through it is known, and the frame is the largest concrete instance's.
fn mentions_self_const(t: &T, gens: &BTreeSet<Name>) -> bool {
    match t {
        T::Const(c) => gens.contains(c),
        _ => t.args().iter().any(|a| mentions_self_const(a, gens)),
    }
}

fn abstract_instance(x: &Cx, i: Di, types: &Bound) -> bool {
    let gens: BTreeSet<Name> = x.s.d(i).gens.iter().map(|(g, _)| *g).collect();
    x.s.d(i).gens.iter().any(|(g, _)| !types.contains_key(g))
        || types.values().any(|v| v.has_gen() || mentions_self_const(v, &gens))
}

fn rounds_of(x: &mut Cx, frames: &mut Frames, i: Di) -> u64 {
    if let Some(v) = frames.rounds.get(&i) {
        return *v;
    }
    let f = Func::of(x.s, i);
    let v = super::ways::deepest_round(x, &f).unwrap_or(1);
    frames.rounds.insert(i, v);
    if v > 1 {
        let key = format!("{}|{}|{}", x.s.mod_name(&f.d), f.d.owner.unwrap_or(""), f.d.name);
        if let Ok(mut m) = ROUNDS.lock() {
            let e = m.entry(key).or_insert(1);
            *e = (*e).max(v);
        }
    }
    v
}

/// How often a function of a circle stands on one way at most, by `module|owner|name`, for those with more than once.
/// The driver multiplies the frames of the binary with it: inlining makes them larger than the ones counted here.
pub static ROUNDS: std::sync::Mutex<BTreeMap<String, u64>> = std::sync::Mutex::new(BTreeMap::new());

pub fn peek_rounds() -> BTreeMap<String, u64> {
    ROUNDS.lock().map(|m| m.clone()).unwrap_or_default()
}

/// The frame of one instance before its measure rounds: what one nesting
/// of the function costs. `frame_of` charges the rounds on top of it for
/// a frame standing alone; `deepest` charges them once per recursive
/// function on a way, not once per instance.
fn frame_base(x: &mut Cx, i: Di, types: &Bound, frames: &mut Frames) -> Option<u64> {
    let types: &Bound = if stack_plant() == 7 { &Bound::new() } else { types };
    let key = inst_key(types);
    if let Some(v) = frames.cache.get(&(i, key.clone())) {
        if v.is_none() && frames.unknown.is_none() {
            frames.unknown = frames.why.get(&(i, key.clone())).cloned();
        }
        return *v;
    }
    let v = frame_inst(x, i, types, frames);
    // Standing in the cache before the abstract maximum below walks the
    // instances, so a cycle of instances finds this frame and stops.
    frames.cache.insert((i, key.clone()), v);
    let is_abstract = stack_plant() != 7 && abstract_instance(x, i, types);
    let v = if is_abstract {
        // No instance is named here (a `dyn`, a candidate through a value):
        // the frame is the largest concrete instance in the program, and
        // or the abstract one where there is none.
        let insts: Vec<Bound> = frames.instances.get(&i).cloned().unwrap_or_default();
        let mut best = v;
        for conc in &insts {
            if abstract_instance(x, i, conc) {
                continue;
            }
            match frame_base(x, i, conc, frames) {
                Some(f) => best = Some(best.map_or(f, |b: u64| b.max(f))),
                None => {
                    best = None;
                    break;
                }
            }
        }
        best
    } else {
        v
    };
    if v.is_none() && frames.unknown.is_none() {
        frames.unknown = frames.why.get(&(i, key.clone())).cloned();
    }
    frames.cache.insert((i, key), v);
    v
}

/// The frame of an instance standing alone: its base frame over every
/// round of its measure (`rounds_of`).
fn frame_of(x: &mut Cx, i: Di, types: &Bound, frames: &mut Frames) -> Option<u64> {
    let b = frame_base(x, i, types, frames)?;
    let m = rounds_of(x, frames, i);
    Some(b.saturating_mul(m))
}

/// What of `st` has no size: the type itself, and one named part of it
/// (a field, an argument) that has none either, down a few steps.
fn size_cause(x: &mut Cx, st: &T, types: &Bound, m: Mi) -> String {
    fn go(x: &mut Cx, t: &T, types: &Bound, m: Mi, depth: usize, out: &mut String) {
        if depth > 3 {
            return;
        }
        for (fname, fty) in x.s.members(t) {
            let fty = x.s.subst(&fty, types);
            if est(x, &fty, &[], m, types).is_none() {
                out.push_str(&format!(" (field {fname}: {fty}"));
                go(x, &fty, types, m, depth + 1, out);
                out.push(')');
                return;
            }
        }
        for a in t.args() {
            let a2 = x.s.subst(&a, types);
            if est(x, &a2, &[], m, types).is_none() {
                out.push_str(&format!(" (argument {a2}"));
                go(x, &a2, types, m, depth + 1, out);
                out.push(')');
                return;
            }
        }
    }
    let mut s = format!("the size of {st} is not known");
    let mut extra = String::new();
    go(x, st, types, m, 0, &mut extra);
    s.push_str(&extra);
    s
}

/// Records, once per instance, why its frame has no known size.
fn note_unknown(frames: &mut Frames, i: Di, key: &str, text: String) {
    frames.why.entry((i, key.to_string())).or_insert(text);
}

/// Is the callee of a call a constructor of one of `kinds` (a record or
/// layout built field by field, a union case)? The emitter builds such a
/// call's arguments straight into the constructed place, so their wide
/// temporaries stand nowhere beside it.
fn ctor_of(x: &mut Cx, f: &Ep, e: &Ep, m: Mi, kinds: &[&str]) -> bool {
    match &f.k {
        K::Id(n) => kinds.iter().any(|k| x.s.find_kind(m, n, k).is_some()),
        K::Gen(inner, _) => ctor_of(x, inner, e, m, kinds),
        K::Fld(recv, _) => {
            if !kinds.contains(&"union") {
                return false;
            }
            match &recv.k {
                K::Id(tn) => x.s.find_kind(m, tn, "union").is_some(),
                _ => false,
            }
        }
        K::Dot(_) => {
            if !kinds.contains(&"union") {
                return false;
            }
            match x.s.i(e).ty.decl() {
                Some(d) => kinds.iter().any(|k| &*x.s.d(d).kind == *k),
                None => false,
            }
        }
        _ => false,
    }
}

/// The wide lets of a body that stand pending in the emitter and so lay
/// down no slot of their own here: bound once, a wide construction with
/// no call inside it, used exactly once straight into a record or layout
/// field, an array slot or the result, with no call in any statement
/// between the let and that use (the emitter drops such a let's
/// construction to the use). Any shape this walk cannot read exactly —
/// a closure literal, a value pattern — leaves every let counted.
fn pending_names(x: &mut Cx, f: &Func, types: &Bound) -> BTreeSet<Name> {
    let mut out: BTreeSet<Name> = BTreeSet::new();
    let Some(body) = &f.body else { return out };
    let m = f.d.m;
    let mut binds: BTreeMap<Name, usize> = BTreeMap::new();
    let mut lets: Vec<(usize, Name, Ep, bool, T)> = vec![]; // pos, name, rhs, end none, the let's type
    let mut uses: Vec<(usize, Name, bool)> = vec![]; // pos, name, a move into a place
    let mut has_call: Vec<bool> = vec![];
    let mut unreadable = false;
    fn bd_names(b: &Bind, into: &mut Vec<Name>) {
        match b {
            Bind::Name { n, .. } => into.push(*n),
            Bind::Parts(ps) => {
                for (_, p) in ps {
                    bd_names(p, into);
                }
            }
            Bind::Skip => {}
        }
    }
    fn walk_e(
        x: &mut Cx,
        e: &Ep,
        mv: bool,
        pos: usize,
        uses: &mut Vec<(usize, Name, bool)>,
        has_call: &mut Vec<bool>,
        m: Mi,
        unreadable: &mut bool,
    ) {
        match &e.k {
            K::Id(n) => uses.push((pos, *n, mv)),
            K::Call(fe, args) => {
                has_call[pos] = true;
                let ctor = ctor_of(x, fe, e, m, &["record", "layout"]);
                walk_e(x, fe, false, pos, uses, has_call, m, unreadable);
                for (_, a) in args {
                    walk_e(x, a, ctor, pos, uses, has_call, m, unreadable);
                }
            }
            K::Arr(v) => {
                for el in v {
                    walk_e(x, el, true, pos, uses, has_call, m, unreadable);
                }
            }
            K::Gen(a, _) => walk_e(x, a, mv, pos, uses, has_call, m, unreadable),
            K::Fun(_) => *unreadable = true,
            K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) | K::OrElse(a, b) => {
                walk_e(x, a, false, pos, uses, has_call, m, unreadable);
                walk_e(x, b, false, pos, uses, has_call, m, unreadable);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Fld(a, _) | K::Idx(a, _) => {
                walk_e(x, a, false, pos, uses, has_call, m, unreadable);
            }
            K::Idxn(a, v) => {
                walk_e(x, a, false, pos, uses, has_call, m, unreadable);
                for el in v {
                    walk_e(x, el, false, pos, uses, has_call, m, unreadable);
                }
            }
            K::Lend(a, b, c) => {
                walk_e(x, a, false, pos, uses, has_call, m, unreadable);
                walk_e(x, b, false, pos, uses, has_call, m, unreadable);
                walk_e(x, c, false, pos, uses, has_call, m, unreadable);
            }
            K::Quant(_, _, a, b) | K::Sum(_, a, b) => {
                walk_e(x, a, false, pos, uses, has_call, m, unreadable);
                walk_e(x, b, false, pos, uses, has_call, m, unreadable);
            }
            _ => {}
        }
    }
    fn has_inner_call(e: &Ep) -> bool {
        fn go(e: &Ep, root: bool) -> bool {
            match &e.k {
                K::Call(fe, args) => {
                    !root || go(fe, false) || args.iter().any(|(_, a)| go(a, false))
                }
                _ => e.parts().iter().any(|p| go(p, false)),
            }
        }
        go(e, true)
    }
    fn walk_end(
        x: &mut Cx,
        end: &End,
        pos: usize,
        uses: &mut Vec<(usize, Name, bool)>,
        has_call: &mut Vec<bool>,
        binds: &mut BTreeMap<Name, usize>,
        lets: &mut Vec<(usize, Name, Ep, bool, T)>,
        m: Mi,
        unreadable: &mut bool,
    ) {
        match end {
            End::Val(v) => walk_e(x, v, false, pos, uses, has_call, m, unreadable),
            End::Block(_, b) | End::Arm(_, b) => walk_b(x, b, uses, has_call, binds, lets, m, unreadable),
            End::None => {}
        }
    }
    fn walk_b(
        x: &mut Cx,
        b: &Body,
        uses: &mut Vec<(usize, Name, bool)>,
        has_call: &mut Vec<bool>,
        binds: &mut BTreeMap<Name, usize>,
        lets: &mut Vec<(usize, Name, Ep, bool, T)>,
        m: Mi,
        unreadable: &mut bool,
    ) {
        for s in b.iter() {
            let pos = has_call.len();
            has_call.push(false);
            match &s.k {
                Sk::Let { b: bd, t: _declared, v, end } => {
                    if let Some(ve) = v {
                        walk_e(x, ve, false, pos, uses, has_call, m, unreadable);
                        if let Bind::Name { n, .. } = bd {
                            let pty = x.s.i(ve).ty.clone();
                            lets.push((pos, *n, ve.clone(), matches!(end, End::None), pty));
                        }
                    }
                    walk_end(x, end, pos, uses, has_call, binds, lets, m, unreadable);
                    let mut names = vec![];
                    bd_names(bd, &mut names);
                    for n in names {
                        *binds.entry(n).or_default() += 1;
                    }
                }
                Sk::Assign { p, v, end, .. } => {
                    walk_e(x, p, false, pos, uses, has_call, m, unreadable);
                    walk_e(x, v, false, pos, uses, has_call, m, unreadable);
                    walk_end(x, end, pos, uses, has_call, binds, lets, m, unreadable);
                }
                Sk::Expr { e, end } => {
                    walk_e(x, e, false, pos, uses, has_call, m, unreadable);
                    walk_end(x, end, pos, uses, has_call, binds, lets, m, unreadable);
                }
                Sk::Assert(e) => walk_e(x, e, false, pos, uses, has_call, m, unreadable),
                Sk::Defer { b: bb, .. } | Sk::Block(bb) => {
                    walk_b(x, bb, uses, has_call, binds, lets, m, unreadable);
                }
                Sk::Repeated { b: bb, e, .. } => {
                    walk_b(x, bb, uses, has_call, binds, lets, m, unreadable);
                    if let Some((_, eb)) = e {
                        walk_b(x, eb, uses, has_call, binds, lets, m, unreadable);
                    }
                }
                Sk::Return { v, end, err, parts } => {
                    if let Some(ve) = v {
                        walk_e(x, ve, true, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(ev) = err {
                        walk_e(x, ev, false, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(parts) = parts {
                        for (_, pe) in parts {
                            walk_e(x, pe, false, pos, uses, has_call, m, unreadable);
                        }
                    }
                    walk_end(x, end, pos, uses, has_call, binds, lets, m, unreadable);
                }
                Sk::If { c, a, e, .. } => {
                    walk_e(x, c, false, pos, uses, has_call, m, unreadable);
                    walk_b(x, a, uses, has_call, binds, lets, m, unreadable);
                    if let Some(e) = e {
                        walk_b(x, e, uses, has_call, binds, lets, m, unreadable);
                    }
                }
                Sk::Match { e, arms, .. } => {
                    walk_e(x, e, false, pos, uses, has_call, m, unreadable);
                    for arm in arms {
                        for p in &arm.pats {
                            match p {
                                Pat::Case(_, parts) => {
                                    if let Some(parts) = parts {
                                        for (_, bd) in parts {
                                            let mut names = vec![];
                                            bd_names(bd, &mut names);
                                            for n in names {
                                                *binds.entry(n).or_default() += 1;
                                            }
                                        }
                                    }
                                }
                                Pat::Val(_) => *unreadable = true,
                                _ => {}
                            }
                        }
                        walk_b(x, &arm.b, uses, has_call, binds, lets, m, unreadable);
                    }
                }
                Sk::With { guards, b: bb, e, .. } => {
                    for (_, ge) in guards {
                        walk_e(x, ge, false, pos, uses, has_call, m, unreadable);
                    }
                    for (n, _) in guards {
                        if let Some(n) = n {
                            *binds.entry(*n).or_default() += 1;
                        }
                    }
                    walk_b(x, bb, uses, has_call, binds, lets, m, unreadable);
                    if let Some(e) = e {
                        walk_b(x, e, uses, has_call, binds, lets, m, unreadable);
                    }
                }
                Sk::Loop(l) => {
                    for (_, ce) in &l.clauses {
                        walk_e(x, ce, false, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(ce) = &l.c {
                        walk_e(x, ce, false, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(ce) = &l.on {
                        walk_e(x, ce, false, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(ce) = &l.src {
                        walk_e(x, ce, false, pos, uses, has_call, m, unreadable);
                    }
                    for le in l.left.iter() {
                        walk_e(x, le, false, pos, uses, has_call, m, unreadable);
                    }
                    if let Some(bd) = &l.v {
                        let mut names = vec![];
                        bd_names(bd, &mut names);
                        for n in names {
                            *binds.entry(n).or_default() += 1;
                        }
                    }
                    if let Some(n) = &l.n {
                        *binds.entry(*n).or_default() += 1;
                    }
                    walk_b(x, &l.b, uses, has_call, binds, lets, m, unreadable);
                    if let Some(bb) = &l.e {
                        walk_b(x, bb, uses, has_call, binds, lets, m, unreadable);
                    }
                }
                Sk::Jump { .. } => {}
            }
        }
    }
    walk_b(x, body, &mut uses, &mut has_call, &mut binds, &mut lets, m, &mut unreadable);
    if unreadable {
        return out;
    }
    for &(pos, name, ref rhs, end_none, ref pty) in &lets {
        if binds.get(&name).copied().unwrap_or(0) != 1 || !end_none {
            continue;
        }
        if x.s.subst(pty, types).is_ref() {
            continue;
        }
        if !matches!(&rhs.k, K::Call(..) | K::Arr(_) | K::Rep(..)) || has_inner_call(rhs) {
            continue;
        }
        let rty = x.s.subst(&x.s.i(rhs).ty.clone(), types);
        if !est(x, &rty, &[], m, types).map_or(false, |s| s > 64) {
            continue;
        }
        let mine: Vec<&(usize, Name, bool)> = uses.iter().filter(|u| u.1 == name).collect();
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
        out.insert(name);
    }
    out
}

fn frame_inst(x: &mut Cx, i: Di, types: &Bound, frames: &mut Frames) -> Option<u64> {
    let f = Func::of(x.s, i);
    let types_owned = enriched(x, types, &f.d.gens.clone(), f.d.m);
    let types = &types_owned;
    fn slot(x: &mut Cx, frames: &mut Frames, i: Di, key: &str, t: &T, types: &Bound, m: Mi) -> Option<u64> {
        let st = x.s.subst(t, types);
        let r = est(x, &st, &[], m, types);
        if r.is_none() {
            let name = x.s.d(i).name.to_string();
            let cause = size_cause(x, &st, types, m);
            note_unknown(frames, i, key, format!("{cause} in {name}"));
        }
        r
    }
    let key = inst_key(types);
    let mut sum: u64 = SAVED;
    for p in &f.sig.params {
        match slot(x, frames, i, &key, &p.1, types, f.d.m) {
            Some(s) => sum = sum.saturating_add(s.max(8)),
            None => return None,
        }
    }
    if stack_plant() != 4 {
        let r = slot(x, frames, i, &key, &f.sig.result, types, f.d.m)?;
        // The result slot stands in this frame only where some return of a
        // wide value is not built straight into the caller's out place:
        // every return built there needs no place of its own beside it.
        let mut has_defer = false;
        let mut result_needed = false;
        let mut any_value_return = false;
        f.each(&mut |s| match &s.k {
            Sk::Defer { .. } => has_defer = true,
            Sk::Return { v, end, err, parts } => {
                if v.is_some() || parts.is_some() {
                    any_value_return = true;
                    let dest_shape = match v {
                        Some(ve) => matches!(ve.k, K::Call(..) | K::Arr(_) | K::Rep(..) | K::Id(_)),
                        None => false,
                    };
                    if !(dest_shape && err.is_none() && parts.is_none() && matches!(end, End::None)) {
                        result_needed = true;
                    }
                }
            }
            _ => {}
        });
        if has_defer && any_value_return {
            result_needed = true;
        }
        if r > 16 && result_needed {
            sum = sum.saturating_add(r);
        }
    }
    fn bind_names(b: &Bind, into: &mut BTreeSet<Name>) {
        match b {
            Bind::Name { n, .. } => {
                into.insert(*n);
            }
            Bind::Parts(ps) => ps.iter().for_each(|(_, b)| bind_names(b, into)),
            Bind::Skip => {}
        }
    }
    let mut held: BTreeSet<Name> = f.sig.params.iter().map(|p| p.0).collect();
    // A value written straight into a `let`, a result or an assignment takes
    // that place, not a temporary besides it.
    let mut direct: BTreeSet<u32> = BTreeSet::new();
    // A pending let's value is built at its one move, into that move's
    // place: no slot of its own stands here.
    let pending = if stack_plant() == 4 { BTreeSet::new() } else { pending_names(x, &f, types) };
    let mut failed = false;
    f.each(&mut |s| {
        match &s.k {
            Sk::Let { b, t: declared, v: Some(v), .. } => {
                bind_names(b, &mut held);
                let place = match declared {
                    Some(t) => x.s.typ(t, f.d.m, &f.d.gen_names(), None),
                    None => x.s.i(v).ty.clone(),
                };
                let is_pending = matches!(b, Bind::Name { n, .. } if pending.contains(n));
                if !is_pending {
                    match slot(x, frames, i, &key, &place, types, f.d.m) {
                        Some(s) => sum = sum.saturating_add(s.max(8)),
                        None => failed = true,
                    }
                }
                direct.insert(v.id);
            }
            Sk::Return { v: Some(v), parts, .. } => {
                direct.insert(v.id);
                if let Some(parts) = parts {
                    for (_, pe) in parts {
                        direct.insert(pe.id);
                    }
                }
            }
            Sk::Assign { p, v, .. } => {
                // An assignment whose right-hand side reads its own place is
                // built apart and stored by the emitter, so its temporary
                // stands and is counted. A pending let's right-hand side is
                // not visible here; those assignments count the temporary
                // too, which overcounts, never undercounts.
                let aliased = match &p.k {
                    K::Id(root) => {
                        reads_place(v, root)
                            || matches!(&v.k, K::Id(n) if pending.contains(n))
                    }
                    _ => false,
                };
                if !aliased {
                    direct.insert(v.id);
                }
            }
            _ => {}
        }
    });
    if failed {
        return None;
    }
    let mut bound: BTreeMap<Name, u64> = BTreeMap::new();
    let mut temp: u64 = 0;
    if stack_plant() == 8 {
        if let Some(body) = &f.body {
            super::ways::each_run(body, &mut |e| {
                if matches!(e.k, K::Arr(..) | K::Rep(..)) && !direct.contains(&e.id) {
                    if let Some(s) = est(x, &x.s.subst(&x.s.i(e).ty.clone(), types), &[], f.d.m, types) {
                        temp = temp.max(s);
                    }
                }
            });
        }
    } else {
        // The most temporaries standing at once: per statement, to its end.
        let mut bad = false;
        f.each(&mut |s| {
            if bad || s.said {
                return;
            }
            let mut stmt: u64 = 0;
            for e in s.exprs() {
                let clauses: Vec<u32> = if let Sk::Loop(l) = &s.k { l.clauses.iter().map(|c| c.1.id).collect() } else { vec![] };
                let _ = &clauses;
                match temp_sum(x, e, &direct, types, f.d.m) {
                    Some(v) => stmt = stmt.saturating_add(v),
                    None => bad = true,
                }
            }
            temp = temp.max(stmt);
        });
        if bad {
            note_unknown(frames, i, &key, format!("a temporary in {} has no known size", f.d.name));
            return None;
        }
        if let Some(body) = &f.body {
            let mut bad2 = false;
            super::ways::each_run(body, &mut |e| {
                if let K::Id(n) = &e.k {
                    if held.contains(n)
                        || x.s.find_kind(f.d.m, n, "static").is_some()
                        || x.s.find_kind(f.d.m, n, "const").is_some()
                        || ["record", "layout", "union", "type", "fn", "interface"].iter().any(|k| x.s.find_kind(f.d.m, n, k).is_some())
                    {
                        return;
                    }
                    let tt = x.s.subst(&x.s.i(e).ty.clone(), types);
                    match est(x, &tt, &[], f.d.m, types) {
                        Some(s) if s > 16 => {
                            let v = bound.entry(*n).or_insert(0);
                            *v = (*v).max(s);
                        }
                        Some(_) => {}
                        None => {
                            bad2 = true;
                            let fname = f.d.name.to_string();
                            let cause = size_cause(x, &tt, types, f.d.m);
                            note_unknown(frames, i, &key, format!("{cause} in {fname}"));
                        }
                    }
                }
            });
            if bad2 {
                return None;
            }
        }
    }
    if stack_plant() != 4 {
        sum = sum.saturating_add(bound.values().sum::<u64>()).saturating_add(temp);
    }
    // The measure rounds are not multiplied in here: `frame_of` charges
    // them for a frame standing alone, and `deepest` charges them once
    // per recursive function on a way through a component, never once
    // per instance of it (the measure falls across instances too).
    let _ = &f;
    Some(sum)
}

/// The need of every handler that meets a context on its stack, by its module:
/// `(module, is exception, priority, need)`. A handler with a stack of its own
/// stands on that stack, not on the one it meets.
fn handler_needs(x: &mut Cx, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, memo: &mut HashMap<Di, u64>) -> Vec<(Mi, bool, i128, u64)> {
    let mut out = vec![];
    for f in x.all.clone() {
        let Some((kind, args)) = f.on() else { continue };
        if args.iter().any(|a| a.0 == Some("stack")) {
            continue;
        }
        match kind {
            "interrupt" => {
                let at = args.iter().find(|a| a.0 == Some("priority")).and_then(|a| literal_value(&a.1)).unwrap_or(0);
                let need = deepest_entry(x, f.i, frames, cand, flow, memo);
                out.push((f.d.m, false, at, need));
            }
            "exception" => {
                let need = deepest_entry(x, f.i, frames, cand, flow, memo);
                out.push((f.d.m, true, 0, need));
            }
            _ => {}
        }
    }
    out
}

/// What an interrupt or an exception adds on the stack of a context in module
/// `m`: the largest handler of each priority in `m` and the modules it uses
/// (a nested one of higher priority meets a handler that yielded), and the
/// largest exception handler, which runs in the faulting context.
fn handler_add(x: &mut Cx, m: Mi, list: &[(Mi, bool, i128, u64)], cache: &mut HashMap<Mi, u64>) -> u64 {
    if stack_plant() == 1 {
        return 0;
    }
    if let Some(v) = cache.get(&m) {
        return *v;
    }
    let mut seen: BTreeSet<Mi> = BTreeSet::new();
    let mut open = vec![m];
    while let Some(q) = open.pop() {
        if !seen.insert(q) {
            continue;
        }
        for (_, p, _) in x.s.m(q).uses.clone() {
            if let Some(r) = x.s.module_at(&p) {
                open.push(r);
            }
            if p.len() > 1 {
                if let Some(r) = x.s.module_at(&p[..p.len() - 1]) {
                    open.push(r);
                }
            }
        }
    }
    let mut by_priority: BTreeMap<i128, u64> = BTreeMap::new();
    let mut exception: u64 = 0;
    for (hm, is_exc, at, need) in list {
        if !seen.contains(hm) {
            continue;
        }
        if *is_exc {
            exception = exception.max(*need);
        } else {
            let v = by_priority.entry(*at).or_insert(0);
            *v = (*v).max(*need);
        }
    }
    let sum = exception.saturating_add(by_priority.values().fold(0u64, |a, v| a.saturating_add(*v)));
    cache.insert(m, sum);
    sum
}

/// The memory of the domain an entry stands in, where it states one.
fn domain_memory(x: &mut Cx, f: &Func, args: &[(Option<Name>, Ep)]) -> Option<u64> {
    let name = args.iter().find(|a| a.0 == Some("domain")).and_then(|a| a.1.id())?;
    let d = x.s.find(f.d.m, name)?;
    let i = match d {
        crate::sem::Named::D(i) => i,
        _ => return None,
    };
    let decl = x.s.d(i).clone();
    let node = decl.node.one("arguments")?;
    let mem = crate::base::ast::args(node).into_iter().find(|(n, _)| *n == Some(crate::base::name::name("memory"))).map(|(_, e)| e)?;
    let v = x.s.const_value(&mem, decl.m, 0)?;
    u64::try_from(v).ok().filter(|v| *v > 0)
}

/// The computed stack need of every entry, by `module|owner|name`, for the
/// hosted driver: a thread of the program gets exactly this much stack.
pub static ENTRY_NEEDS: std::sync::Mutex<BTreeMap<String, u64>> = std::sync::Mutex::new(BTreeMap::new());

pub fn take_needs() -> BTreeMap<String, u64> {
    ENTRY_NEEDS.lock().map(|mut m| std::mem::take(&mut *m)).unwrap_or_default()
}

pub fn peek_needs() -> BTreeMap<String, u64> {
    ENTRY_NEEDS.lock().map(|m| m.clone()).unwrap_or_default()
}

/// Raise a recorded need (the build does this from measured frames).
pub fn put_need(key: String, need: u64) {
    if let Ok(mut m) = ENTRY_NEEDS.lock() {
        let e = m.entry(key).or_insert(0);
        *e = (*e).max(need);
    }
}

/// Replace a recorded need (the build does this once the measured frames
/// of the linked binary stand: the baked need becomes the measured one,
/// in either direction, and the link is repeated until they agree).
pub fn set_need(key: String, need: u64) {
    if let Ok(mut m) = ENTRY_NEEDS.lock() {
        m.insert(key, need);
    }
}

/// The stack need of every function of an interface, by `module|owner|name`
/// of the interface function, for code that is loaded (`code.load`): the
/// compiler writes the largest need over the implementations it compiled
/// into the module's header, and the loader refuses the module
/// (`Rejected[own[pages]]`, the pages handed back) where a thread that may
/// call it, by the needs recorded for its entries, has less stack than
/// that. A call through a loaded module whose implementations are not in
/// the program has no recorded need here and is refused at the entry.
pub static MODULE_NEEDS: std::sync::Mutex<BTreeMap<String, u64>> = std::sync::Mutex::new(BTreeMap::new());

pub fn take_module_needs() -> BTreeMap<String, u64> {
    MODULE_NEEDS.lock().map(|mut m| std::mem::take(&mut *m)).unwrap_or_default()
}

pub fn peek_module_needs() -> BTreeMap<String, u64> {
    MODULE_NEEDS.lock().map(|m| m.clone()).unwrap_or_default()
}

fn record_need(x: &Cx, f: &Func, need: u64) {
    let key = format!("{}|{}|{}", x.s.mod_name(&f.d), f.d.owner.unwrap_or(""), f.d.name);
    if let Ok(mut m) = ENTRY_NEEDS.lock() {
        let e = m.entry(key).or_insert(0);
        *e = (*e).max(need);
    }
}

/// The cause to refuse with where a need is not a number at all: what
/// has no size, named. `None` where the need stands as a number.
fn unnamed_need(frames: &Frames, need: u64) -> Option<String> {
    if need == u64::MAX {
        Some(frames.unknown.clone().unwrap_or_else(|| "its stack need is not known".to_string()))
    } else {
        None
    }
}

/// The deepest need of a function standing alone, counted once per check.
fn deepest_entry(x: &mut Cx, i: Di, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, memo: &mut HashMap<Di, u64>) -> u64 {
    if let Some(v) = memo.get(&i) {
        let v = *v;
        if v == u64::MAX {
            frames.unknown = frames.why.get(&(i, "entry".to_string())).cloned();
        }
        return v;
    }
    let v = deepest(x, i, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut HashMap::new());
    if v == u64::MAX {
        let why = frames.unknown.clone().unwrap_or_else(|| "its stack need is not known".to_string());
        frames.why.insert((i, "entry".to_string()), why);
    }
    memo.insert(i, v);
    v
}

/// Does `g` call through a loaded module (`code.Module[_, .running]`) into
/// an interface function that no implementation in the program fills? Its
/// need stands in the loaded module's header, not here: not known.
fn loaded_call(x: &mut Cx, g: Di) -> bool {
    let Some(body) = x.s.known(g).body.clone() else { return false };
    let mut found = false;
    super::ways::each_run(&body, &mut |e| {
        if found {
            return;
        }
        let info = x.s.i(e).clone();
        let Some(recv) = &info.receiver else { return };
        if x.s.i(recv).ty.deref().n() != "Module" && x.s.i(recv).ty.n() != "Module" {
            return;
        }
        if let Some(f) = info.func {
            let d = x.s.d(f);
            if d.interface.is_some() && super::ways::runs(x.s, f, None).iter().all(|h| *h == f) {
                found = true;
            }
        }
    });
    found
}

/// Is the deepest need of `f` known? A recursion on a way to it whose measure
/// has no limit (and that is no jump and no clause-only function) makes it
/// unbounded, however the frames are counted.
fn need_known(x: &mut Cx, f: &Func) -> bool {
    let mut seen: BTreeSet<Di> = BTreeSet::new();
    let mut open = vec![f.i];
    while let Some(g) = open.pop() {
        if !seen.insert(g) {
            continue;
        }
        if loaded_call(x, g) {
            return false;
        }
        if x.ways.recursive(g) && !x.s.d(g).has("tail") {
            let gf = Func::of(x.s, g);
            if super::ways::deepest_round(x, &gf).is_none() && stack_plant() != 6 && !super::flow::clause_only(x, g) {
                return false;
            }
        }
        open.extend(x.ways.to.get(&g).into_iter().flatten().copied());
    }
    true
}

fn stack(x: &mut Cx, f: &Func, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, handler_list: &[(Mi, bool, i128, u64)], handler_cache: &mut HashMap<Mi, u64>, memo: &mut HashMap<Di, u64>) {
    let Some((kind, args)) = f.on() else { return };
    let given = args.iter().find(|a| a.0 == Some("stack")).and_then(|a| literal_value(&a.1));
    let have = given.and_then(|v| u64::try_from(v).ok());
    if have == Some(0) {
        if !args.iter().any(|a| a.0 == Some("count")) && matches!(f.on(), Some(("worker", _))) {
            x.r.refuse_whole(&f.d, "argument-mismatch", "a context without a stack states its count");
        }
        let (mut open, mut seen) = (vec![f.i], BTreeSet::new());
        while let Some(i) = open.pop() {
            if !seen.insert(i) {
                continue;
            }
            let d = x.s.d(i);
            let params = x.s.signature(i).params.clone();
            let through = |t: &T| {
                let named = t.deref().decl().map(|d| x.s.d(d)).is_some_and(|d| d.kind == "type" && d.text().contains("fn("));
                named || matches!(t.deref(), T::Fn(_) | T::Dyn(_))
            };
            let value = params.iter().any(|p| through(&p.1));
            if x.ways.recursive(i) && !d.has("tail") || value {
                let text = format!("{} calls itself or through a value, which needs a stack", d.name);
                x.r.refuse_whole(&f.d, "stack-too-small", text);
            }
            // Every way a call can go, also through a value, a `dyn`, a generic
            // parameter and what a `for` calls: the graph of section 7.5.
            if stack_plant() == 5 {
                open.extend(x.calls.get(&i).into_iter().flatten().copied());
            } else {
                open.extend(x.ways.to.get(&i).into_iter().flatten().copied());
            }
        }
        let need0 = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(handler_add(x, f.d.m, handler_list, handler_cache));
        record_need(x, f, need0);
        return;
    }
    // A lane has no stack; a handler stands on the stack it meets.
    if matches!(kind, "grid" | "batch" | "vertices" | "fragments" | "interrupt" | "exception") {
        return;
    }
    // The need the driver builds thread stacks by is the need this rule
    // computes, for every thread entry, exact: where it is not known the
    // entry is refused and never built, and where it does not fit its
    // stack (or, at the first context, its domain) likewise.
    let recordable = matches!(kind, "start" | "worker" | "task" | "thread");
    if recordable && !need_known(x, f) {
        x.r.refuse_whole(&f.d, "stack-too-small", "its stack need is not known, so no stack can be measured for it");
        return;
    }
    let need = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(handler_add(x, f.d.m, handler_list, handler_cache));
    if recordable {
        record_need(x, f, need);
    }
    if kind == "task" {
        return;
    }
    if let Some(have) = have {
        if need > have {
            let text = unnamed_need(frames, need).unwrap_or_else(|| format!("it may need {need} bytes of {have}"));
            x.r.refuse_whole(&f.d, "stack-too-small", text);
        }
        return;
    }
    // A context without `stack:` gets what it needs from its domain, and a
    // start that cannot get it fails `NotStarted`; that leaves the first
    // context, whose stack the system made: no start can fail for it, so its
    // need must fit its domain (under which it takes its own stack first),
    // as a test's under the 16 MiB of its own domain.
    let bound = if stack_plant() == 3 {
        None
    } else if kind == "start" {
        domain_memory(x, &f.clone(), args)
    } else if kind == "test" {
        domain_memory(x, &f.clone(), args).or(Some(16 << 20))
    } else {
        None
    };
    if let Some(mem) = bound {
        if need > mem {
            let text = unnamed_need(frames, need).unwrap_or_else(|| format!("it may need {need} bytes of a domain of {mem}"));
            x.r.refuse_whole(&f.d, "stack-too-small", text);
        }
    }
}

/// `f.prepare(args, stack: p)` fails `NotStarted[f]` when `p` holds less than
/// the bound of `f` (the derived-operations table, 11.1). Where the size of
/// `p` stands in the text — `pages.allocate(k)` under a `let`, or in place —
/// and even the largest page (`pages.size() <= 1 << 16`) holds less than the
/// need of `f`, the start fails on every target: refused [stack-too-small].
/// A size the text does not state is left to the failure the operation gives.
fn prepares(x: &mut Cx, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, memo: &mut HashMap<Di, u64>) {
    fn pages_of(e: &Ep) -> Option<u64> {
        match &e.k {
            K::Try(a) => pages_of(a),
            K::OrElse(a, _) => pages_of(a),
            K::Call(f, args) => {
                let t = crate::sem::fun::Fun::txt(f).to_string();
                if !(t == "pages.allocate" || t.ends_with(".pages.allocate")) {
                    return None;
                }
                let a = args.first()?.1.clone();
                u64::try_from(literal_value(&a)?).ok().filter(|v| *v > 0)
            }
            _ => None,
        }
    }
    fn collect(body: &Body, m: &mut HashMap<String, u64>) {
        for s in body {
            match &s.k {
                Sk::Let { b: Bind::Name { n, .. }, v: Some(e), .. } => {
                    match pages_of(e) {
                        Some(k) => {
                            m.insert(n.to_string(), k);
                        }
                        None => {
                            m.remove(&n.to_string());
                        }
                    }
                }
                Sk::Assign { p, v, .. } => {
                    if let K::Id(n) = &p.k {
                        match pages_of(v) {
                            Some(k) => {
                                m.insert(n.to_string(), k);
                            }
                            None => {
                                m.remove(&n.to_string());
                            }
                        }
                    }
                }
                Sk::Defer { b, .. } => collect(b, m),
                Sk::If { a, e, .. } => {
                    collect(a, m);
                    if let Some(e) = e {
                        collect(e, m);
                    }
                }
                Sk::Block(b) => collect(b, m),
                Sk::Match { arms, .. } => {
                    for a in arms {
                        collect(&a.b, m);
                    }
                }
                Sk::With { b, e, .. } => {
                    collect(b, m);
                    if let Some(e) = e {
                        collect(e, m);
                    }
                }
                Sk::Loop(l) => {
                    collect(&l.b, m);
                    if let Some(e) = &l.e {
                        collect(e, m);
                    }
                }
                Sk::Repeated { b, e, .. } => {
                    collect(b, m);
                    if let Some((_, e)) = e {
                        collect(e, m);
                    }
                }
                _ => {}
            }
        }
    }
    for di in 0..x.s.decls.len() as u32 {
        let di = Di(di);
        if x.s.d(di).kind != "fn" || x.s.d(di).body.is_none() {
            continue;
        }
        let Some(body) = x.s.known(di).body.clone() else { continue };
        let mut sizes: HashMap<String, u64> = HashMap::new();
        collect(&body, &mut sizes);
        let mut sites: Vec<(Ep, Di, Ep)> = vec![];
        super::ways::each_run(&body, &mut |e| {
            let info = x.s.i(e).clone();
            if info.derived.as_deref() != Some("prepare") {
                return;
            }
            let (Some(g), Some((_, args))) = (info.func, e.call()) else { return };
            let Some((_, stack)) = args.iter().find(|a| a.0.as_deref() == Some("stack")) else { return };
            sites.push((e.clone(), g, stack.clone()));
        });
        for (e, g, stack) in sites {
            let count = pages_of(&stack).or_else(|| match &stack.k {
                K::Id(n) => sizes.get(&n.to_string()).copied(),
                _ => None,
            });
            let Some(count) = count else { continue };
            let need = deepest_entry(x, g, frames, cand, flow, memo);
            if need == u64::MAX {
                continue;
            }
            let most = (count as u128) * (1 << 16);
            if most < need as u128 {
                x.r.refuse(&x.s.d(di), e.l, "stack-too-small", format!("{} holds at most {most} bytes, and {} may need {need} bytes of stack", x.s.d(g).name, x.s.d(g).name));
            }
        }
    }
}

/// The stack of a pool of workers: every task of the program and every pass of
/// a loop `on` the pool runs on it, beside what an interrupt adds there.
fn pools(x: &mut Cx, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, handler_list: &[(Mi, bool, i128, u64)], handler_cache: &mut HashMap<Mi, u64>, memo: &mut HashMap<Di, u64>) {
    let modules: BTreeSet<Mi> = x.all.iter().filter(|f| x.mine(f)).map(|f| f.d.m).collect();
    let mut pools: Vec<(Di, u64, bool)> = vec![];
    for m in &modules {
        for i in x.s.m(*m).all() {
            let d = x.s.d(i);
            if d.kind != "declare" || !d.text().contains("workers") {
                continue;
            }
            let Some(node) = d.node.one("arguments") else { continue };
            let pargs = crate::base::ast::args(node);
            let Some(stack) = pargs.iter().find(|a| a.0 == Some("stack")).and_then(|a| literal_value(&a.1)).and_then(|v| u64::try_from(v).ok()) else { continue };
            pools.push((i, stack, pargs.iter().any(|a| a.0 == Some("tasks"))));
        }
    }
    for (pi, stack, tasks) in &pools {
        let pname = x.s.d(*pi).name.to_string();
        if (*tasks || *stack == 0) && stack_plant() != 2 {
            for f in x.all.clone() {
                let Some((kind, _)) = f.on() else { continue };
                if kind != "task" {
                    continue;
                }
                if *stack == 0 {
                    let (mut open, mut seen) = (vec![f.i], BTreeSet::new());
                    while let Some(i) = open.pop() {
                        if !seen.insert(i) {
                            continue;
                        }
                        let d = x.s.d(i);
                        let params = x.s.signature(i).params.clone();
                        let through = |t: &T| {
                            let named = t.deref().decl().map(|dd| x.s.d(dd)).is_some_and(|dd| dd.kind == "type" && dd.text().contains("fn("));
                            named || matches!(t.deref(), T::Fn(_) | T::Dyn(_))
                        };
                        let value = params.iter().any(|p| through(&p.1));
                        if x.ways.recursive(i) && !d.has("tail") || value {
                            x.r.refuse_whole(&f.d, "stack-too-small", format!("{pname} has no stack, so {} cannot call itself or through a value", d.name));
                        }
                        open.extend(x.ways.to.get(&i).into_iter().flatten().copied());
                    }
                    continue;
                }
                let add = handler_add(x, x.s.d(*pi).m, handler_list, handler_cache);
                let need = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(add);
                if need > *stack {
                    let text = unnamed_need(frames, need).unwrap_or_else(|| format!("it may need {need} bytes of the stack {stack} of {pname}"));
                    x.r.refuse_whole(&f.d, "stack-too-small", text);
                }
            }
        }
        // The passes of a loop `on` the pool stand on its stack, with the
        // frame of the function that writes them as their base.
        for f in x.all.clone() {
            if !x.mine(&f) || f.d.m != x.s.d(*pi).m {
                continue;
            }
            let Some(body) = &f.body else { continue };
            let mut loops: Vec<(usize, Vec<u32>)> = vec![];
            f.each(&mut |s| {
                if let Sk::Loop(l) = &s.k {
                    let on_it = l.on.as_ref().is_some_and(|e| e.id().is_some_and(|n| n.to_string() == pname));
                    if on_it {
                        let mut ids = vec![];
                        crate::base::ast::each_expr(&l.b, &mut |e| ids.push(e.id));
                        loops.push((s.l, ids));
                    }
                }
            });
            if loops.is_empty() {
                continue;
            }
            let base = frame_of(x, f.i, &Bound::new(), frames).unwrap_or(u64::MAX);
            for (line, ids) in loops {
                let mut below: u64 = 0;
                if let Some(sites) = flow.sites.get(&f.i) {
                    for site in sites.iter().filter(|s| ids.contains(&s.call.id)) {
                        let Some(c) = &site.callee else { continue };
                        let d = x.s.d(*c);
                        let with: Bound = x.s.i(&site.call).bound.clone().iter().flat_map(|b| b.iter().map(|(n, t)| (*n, t.clone()))).collect();
                        if let Some(next) = &site.next {
                            for g in super::ways::runs(x.s, *c, Some(&next.clone())) {
                                below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::from([("Self", next.clone())]), &mut HashMap::new()));
                            }
                        } else if d.interface.is_some() {
                            let b = flow.child(x, f.i, site, *c, &HashMap::new());
                            for g in super::ways::runs(x.s, *c, with.get("Self")) {
                                below = below.max(deepest(x, g, frames, cand, flow, &b, &with, &mut HashMap::new()));
                            }
                        } else if d.node.n == "type_item" {
                            match flow.value(x, f.i, &site.via, &HashMap::new()) {
                                Some(g) => {
                                    let b = flow.child(x, f.i, site, g, &HashMap::new());
                                    below = below.max(deepest(x, g, frames, cand, flow, &b, &with, &mut HashMap::new()));
                                }
                                None => match cand.get(&(d.m.0, d.name.to_string())) {
                                    Some(set) if !set.is_empty() => {
                                        for g in set.clone() {
                                            below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut HashMap::new()));
                                        }
                                    }
                                    _ => below = below.max(deepest(x, *c, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut HashMap::new())),
                                },
                            }
                        } else {
                            let b = flow.child(x, f.i, site, *c, &HashMap::new());
                            below = below.max(deepest(x, *c, frames, cand, flow, &b, &with, &mut HashMap::new()));
                        }
                    }
                }
                let add = handler_add(x, x.s.d(*pi).m, handler_list, handler_cache);
                let need = base.saturating_add(below).saturating_add(add);
                if *stack == 0 {
                    if below > 0 && x.ways.recursive(f.i) {
                        x.r.refuse(&f.d, line, "stack-too-small", format!("{pname} has no stack, and a pass calls in a circle"));
                    }
                } else if need > *stack {
                    let text = unnamed_need(frames, need).unwrap_or_else(|| format!("a pass may need {need} bytes of the stack {stack} of {pname}"));
                    x.r.refuse(&f.d, line, "stack-too-small", text);
                }
            }
            let _ = body;
        }
    }
}

impl Flow {
    /// The function an expression of `i` stands for at this call, under the givings
    /// the callers on the way to `i` made for its parameters.
    fn value(&self, x: &mut Cx, i: Di, e: &Ep, binds: &HashMap<String, Di>) -> Option<Di> {
        if let K::Id(n) = &e.k {
            if let Some(g) = binds.get(&n.to_string()) {
                return Some(*g);
            }
        }
        if let K::Fld(base, field) = &e.k {
            if let K::Id(b) = &base.k {
                if let Some(g) = binds.get(&format!("{b}.{field}")) {
                    return Some(*g);
                }
            }
        }
        if let Some(g) = self.fields.get(&(i, crate::pass::dotted(e))) {
            return Some(*g);
        }
        let locals = self.locals.get(&i).cloned().unwrap_or_default();
        crate::pass::steps::fn_value(x.s, i, e, &locals)
    }
    /// The function a field of a record argument stands for at this call.
    fn field_value(&self, x: &mut Cx, i: Di, arg: &Ep, fname: Name, binds: &HashMap<String, Di>) -> Option<Di> {
        if let Some(info) = arg.call().map(|_| x.s.i(arg).clone()) {
            if let Some(rec) = info.ctor {
                if let Some(filled) = &info.filled {
                    for (n, a) in filled.iter() {
                        if *n == Some(fname) {
                            return self.value(x, i, a, binds);
                        }
                    }
                }
                let fields = x.s.fields(rec).clone();
                if let Some((_, args)) = arg.call() {
                    for (j, (n, a)) in args.iter().enumerate() {
                        if n.or(fields.get(j).map(|f| f.0)) == Some(fname) {
                            return self.value(x, i, a, binds);
                        }
                    }
                }
            }
        }
        if let K::Id(n) = &arg.k {
            if let Some(g) = self.fields.get(&(i, format!("{n}.{fname}"))) {
                return Some(*g);
            }
        }
        None
    }
    /// The function a generic parameter was given at this call, where the bound names it.
    fn bound_value(&self, x: &mut Cx, i: Di, site: &Site, pty: &T) -> Option<Di> {
        let T::Gen(g) = pty else { return None };
        let bound = x.s.i(&site.call).bound.clone()?;
        let T::Const(n) = bound.get(g)? else { return None };
        let m = x.s.d(i).m;
        x.s.find_d(m, n).filter(|d| x.s.d(*d).kind == "fn")
    }
    /// What a call gives for the parameters of its callee, as far as it stands there.
    fn child(&self, x: &mut Cx, i: Di, site: &Site, c: Di, binds: &HashMap<String, Di>) -> HashMap<String, Di> {
        let mut out = HashMap::new();
        let mut ps: Vec<(Name, T)> = x.s.signature(c).params.iter().cloned().collect();
        if site.method && ps.first().is_some_and(|p| p.0 == "self") {
            ps.remove(0);
        }
        // The parameters a closure captures stand before the declared ones.
        let skip = ps.len().saturating_sub(site.args.len());
        let mut pos = 0;
        for (an, arg) in &site.args {
            let idx = match an {
                Some(n) => ps.iter().position(|p| p.0 == *n),
                None => {
                    let t = skip + pos;
                    pos += 1;
                    Some(t)
                }
            };
            let Some((pname, pty)) = idx.and_then(|j| ps.get(j)) else { continue };
            let (pname, pty) = (*pname, pty.clone());
            if let Some(g) = self.value(x, i, arg, binds).or_else(|| self.bound_value(x, i, site, &pty)) {
                out.insert(pname.to_string(), g);
            }
            if let Some(rd) = pty.deref().decl().filter(|d| x.s.d(*d).kind == "record") {
                for (fname, _) in x.s.fields(rd).iter().cloned().collect::<Vec<_>>() {
                    if let Some(g) = self.field_value(x, i, arg, fname, binds) {
                        out.insert(format!("{pname}.{fname}"), g);
                    }
                }
            }
        }
        out
    }
}

fn binds_key(binds: &HashMap<String, Di>) -> String {
    let mut parts: Vec<String> = binds.iter().map(|(n, g)| format!("{n}={}", g.0)).collect();
    parts.sort();
    parts.join(";")
}

/// The deepest stack a call chain from `i` may need. A call through a function
/// value follows the value given at that call where it is known there (a parameter
/// given at the call, a closure given to a generic, a field built in the caller);
/// where it is not known, what may stand for the function type stands there.
///
/// The instances reachable from `i` are gathered once, as a graph, and its
/// strong components taken: the value of an instance is its frame over the
/// deepest value below it, where a step back to an instance already on the
/// way counts nothing, as the walk itself counted. Inside a component that
/// value depends only on which of its instances stand on the way, and is
/// taken exactly over those subsets: a table over the subsets of a small
/// component, and over the (instance, on-the-way) states a larger one
/// actually reaches, gathered and evaluated back from the fullest way.
/// A recursive function's measure rounds are charged once per function
/// on a way through a component, at its first instance there; later
/// instances of it on the same way stand at their base frame, the
/// measure having fallen across them.
/// A component whose states pass the cap keeps the bound of the sum over
/// its functions of their rounds times their largest instance base frame,
/// plus its largest exit below charged once, which no way through it
/// exceeds (argued at the cap).
/// A way over 1024 instances, an instance whose types'
/// text passes 4096, or a graph over two million instances is not known,
/// and the entry is refused for it. The walk is a loop over the heap: no
/// call chain is walked on the call stack, and the checker never aborts
/// on one.
fn deepest(
    x: &mut Cx,
    i: Di,
    frames: &mut Frames,
    cand: &BTreeMap<(u32, String), BTreeSet<Di>>,
    flow: &Flow,
    binds: &HashMap<String, Di>,
    types: &Bound,
    _memo: &mut HashMap<(Di, String, String, Vec<(Di, String)>), (u64, usize)>,
) -> u64 {
    struct GNode {
        i: Di,
        types: Bound,
        binds: HashMap<String, Di>,
        children: Vec<usize>,
    }
    fn own_text(types: &Bound) -> String {
        types.iter().map(|(n, t)| format!("{n}={t};")).collect()
    }
    fn instance(x: &mut Cx, ci: Di, ctypes: &Bound, cbinds: &HashMap<String, Di>) -> Option<(Bound, (Di, String, String))> {
        let gens_i = x.s.d(ci).gens.clone();
        let ct_owned = enriched(x, ctypes, &gens_i, x.s.d(ci).m);
        let own = own_text(&ct_owned);
        if own.len() > 4096 {
            return None;
        }
        let key = (ci, own, binds_key(cbinds));
        Some((ct_owned, key))
    }
    frames.unknown = None;
    // The reachable instances, each gathered once.
    let Some((root_types, root_key)) = instance(x, i, types, binds) else {
        frames.unknown = Some(format!("the instance of {} is not measured: its types stand over 4096 characters", x.s.d(i).name));
        return u64::MAX;
    };
    let mut nodes: Vec<GNode> = vec![GNode { i, types: root_types, binds: binds.clone(), children: vec![] }];
    let mut index: HashMap<(Di, String, String), usize> = HashMap::from([(root_key, 0)]);
    let mut work: Vec<usize> = vec![0];
    while let Some(idx) = work.pop() {
        if nodes.len() > 2_000_000 {
            frames.unknown = Some(format!("over two million instances stand under {}", x.s.d(i).name));
            return u64::MAX;
        }
        let (ci, ctypes, cbinds) = (nodes[idx].i, nodes[idx].types.clone(), nodes[idx].binds.clone());
        let children = deep_children(x, ci, cand, flow, &cbinds, &ctypes);
        let mut edges: Vec<usize> = vec![];
        for (g, gb, gt) in children {
            let Some((ctg, key)) = instance(x, g, &gt, &gb) else {
                frames.unknown = Some(format!("the instance of {} is not measured: its types stand over 4096 characters", x.s.d(g).name));
                return u64::MAX;
            };
            let at = match index.get(&key) {
                Some(&j) => j,
                None => {
                    let j = nodes.len();
                    index.insert(key, j);
                    nodes.push(GNode { i: g, types: ctg, binds: gb, children: vec![] });
                    work.push(j);
                    j
                }
            };
            if !edges.contains(&at) {
                edges.push(at);
            }
        }
        nodes[idx].children = edges;
    }
    // Concrete instances this walk reached stand as instances for the
    // abstract frames of other walks: a function called only generically
    // is still instantiated wherever a concrete way reaches it.
    for node in &nodes {
        if !abstract_instance(x, node.i, &node.types) {
            let list = frames.instances.entry(node.i).or_default();
            if !list.contains(&node.types) {
                list.push(node.types.clone());
            }
        }
    }
    let n = nodes.len();
    // Strong components of the instance graph (iterative Tarjan).
    let (mut order, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0usize; n], vec![false; n]);
    let mut comp_id = vec![0usize; n];
    let mut comps: Vec<Vec<usize>> = vec![];
    let (mut stack, mut count) = (vec![], 0usize);
    for start in 0..n {
        if order[start] != usize::MAX {
            continue;
        }
        let mut open: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some((v, k)) = open.pop() {
            if k == 0 {
                (order[v], low[v], on_stack[v], count) = (count, count, true, count + 1);
                stack.push(v);
            }
            if let Some(&w) = nodes[v].children.get(k) {
                open.push((v, k + 1));
                if order[w] == usize::MAX {
                    open.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(order[w]);
                }
                continue;
            }
            if low[v] == order[v] {
                let mut part = vec![];
                loop {
                    let w = stack.pop().expect("a component stands");
                    on_stack[w] = false;
                    comp_id[w] = comps.len();
                    part.push(w);
                    if w == v {
                        break;
                    }
                }
                comps.push(part);
            }
            if let Some(&(u, _)) = open.last() {
                low[u] = low[u].min(low[v]);
            }
        }
    }
    let nc = comps.len();
    // Component edges, and the longest way from the root's component in
    // instances (the sum of component sizes bounds every way's length).
    let mut comp_edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nc];
    for (v, node) in nodes.iter().enumerate() {
        for &w in &node.children {
            if comp_id[w] != comp_id[v] {
                comp_edges[comp_id[v]].insert(comp_id[w]);
            }
        }
    }
    let root_comp = comp_id[0];
    let mut down = vec![0usize; nc];
    {
        let mut seen = vec![false; nc];
        let mut post: Vec<usize> = vec![];
        let mut open = vec![(root_comp, 0usize)];
        seen[root_comp] = true;
        while let Some((c, k)) = open.pop() {
            let succ: Vec<usize> = comp_edges[c].iter().copied().collect();
            if let Some(&w) = succ.get(k) {
                open.push((c, k + 1));
                if !seen[w] {
                    seen[w] = true;
                    open.push((w, 0));
                }
                continue;
            }
            post.push(c);
        }
        for c in post {
            let below = comp_edges[c].iter().map(|&w| down[w]).max().unwrap_or(0);
            down[c] = comps[c].len() + below;
        }
    }
    if down[root_comp] > 1025 {
        frames.unknown = Some(format!("a way over 1024 instances stands under {}", x.s.d(i).name));
        return u64::MAX;
    }
    // Component values, sinks first.
    let mut topo: Vec<usize> = vec![];
    {
        let (mut indeg, mut seen) = (vec![0usize; nc], vec![false; nc]);
        for c in 0..nc {
            for &w in &comp_edges[c] {
                indeg[w] += 1;
            }
        }
        let mut ready: Vec<usize> = (0..nc).filter(|&c| indeg[c] == 0).collect();
        while let Some(c) = ready.pop() {
            if seen[c] {
                continue;
            }
            seen[c] = true;
            topo.push(c);
            for &w in &comp_edges[c] {
                indeg[w] -= 1;
                if indeg[w] == 0 {
                    ready.push(w);
                }
            }
        }
    }
    let mut values = vec![0u64; n];
    fn frame_at(x: &mut Cx, frames: &mut Frames, nodes: &[GNode], v: usize) -> u64 {
        frame_of(x, nodes[v].i, &nodes[v].types, frames).unwrap_or(u64::MAX)
    }
    fn base_at(x: &mut Cx, frames: &mut Frames, nodes: &[GNode], v: usize) -> u64 {
        frame_base(x, nodes[v].i, &nodes[v].types, frames).unwrap_or(u64::MAX)
    }
    for &c in topo.iter().rev() {
        let members = comps[c].clone();
        let size = members.len();
        let self_loop = size == 1 && nodes[members[0]].children.contains(&members[0]);
        if size == 1 && !self_loop {
            let v = members[0];
            let below = nodes[v].children.iter().map(|&w| values[w]).max().unwrap_or(0);
            values[v] = below.saturating_add(frame_at(x, frames, &nodes, v));
            continue;
        }
        let local: HashMap<usize, usize> = members.iter().enumerate().map(|(l, &v)| (v, l)).collect();
        let fr: Vec<u64> = members.iter().map(|&v| base_at(x, frames, &nodes, v)).collect();
        let mults: Vec<u64> = members.iter().map(|&v| rounds_of(x, frames, nodes[v].i)).collect();
        let exit_of = |l: usize, values: &[u64]| -> u64 {
            nodes[members[l]].children.iter().filter(|w| comp_id[**w] != c).map(|&w| values[w]).max().unwrap_or(0)
        };
        if size <= 22 {
            fn eval(
                l: usize, mask: u64, members: &[usize], nodes: &[GNode], local: &HashMap<usize, usize>,
                fr: &[u64], mults: &[u64], same: &[u64], comp_id: &[usize], c: usize, values: &[u64], memo: &mut HashMap<(usize, u64), u64>,
            ) -> u64 {
                if let Some(&v) = memo.get(&(l, mask)) {
                    return v;
                }
                let v = members[l];
                let here = mask | (1u64 << l);
                let mut below = 0u64;
                for &w in &nodes[v].children {
                    let got = if comp_id[w] == c {
                        let lw = local[&w];
                        if here & (1u64 << lw) != 0 { 0 } else { eval(lw, here, members, nodes, local, fr, mults, same, comp_id, c, values, memo) }
                    } else {
                        values[w]
                    };
                    below = below.max(got);
                }
                // The measure rounds are charged once per recursive function
                // on the way, at the largest base frame of it on the way: this
                // instance adds its base frame, plus the rounds' extra over
                // the largest same-function frame already on the way (the
                // measure having fallen across the instances between them,
                // so the rounds are spent once, at the largest frame).
                let mut prevmax = 0u64;
                let mut bits = mask & same[l];
                while bits != 0 {
                    prevmax = prevmax.max(fr[bits.trailing_zeros() as usize]);
                    bits &= bits - 1;
                }
                let wgt = fr[l].saturating_add(mults[l].saturating_sub(1).saturating_mul(fr[l].saturating_sub(prevmax)));
                let out = below.saturating_add(wgt);
                memo.insert((l, mask), out);
                out
            }
            let same: Vec<u64> = (0..size)
                .map(|l| {
                    members.iter().enumerate().filter(|(_, &m)| nodes[m].i == nodes[members[l]].i).fold(0u64, |a, (j, _)| a | (1u64 << j))
                })
                .collect();
            let mut memo: HashMap<(usize, u64), u64> = HashMap::new();
            for l in 0..size {
                values[members[l]] = eval(l, 0, &members, &nodes, &local, &fr, &mults, &same, &comp_id, c, &values, &mut memo);
            }
        } else {
            // The exact longest way through the component, gathered as
            // (instance, instances on the way) states and evaluated from
            // the fullest way back: a successor way stands over one more
            // instance, so popcount order evaluates every successor first.
            // No way through the component exceeds its frames with their
            // rounds, and a component whose states pass the cap keeps the
            // bound below, which every way respects.
            const STATE_CAP: usize = 1_000_000;
            // The fallback bound: over the functions of the component, the
            // rounds of the function times the largest base frame of any of
            // its instances, plus the largest exit below any instance,
            // charged once. Every way through the component is at
            // most this: a way's activations of a function f are never more
            // than its rounds (`rounds_of`, over the measure `deepest_round`
            // reads). Between two activations of f on a way, every call
            // that leads back into the circle is decided: with a written
            // `decreases`, `vc`'s `falls` proves the callee's measure
            // smaller than the caller's at such a call, or no larger and
            // marks the call kept, and a round of kept calls alone is
            // refused (`vc/mod.rs`, "a way round keeps its measure"); a call
            // through a handed-over function in a circle is refused in
            // `flow` ("a way round through a function that is handed
            // over"), and an inferred measure has no hidden edge at all
            // (`ways::falls`). So the sub-way from one activation of f to
            // the next falls strictly in f's own measure — with two
            // measures in mutual recursion the obligations compose as
            // integers, each call comparing the callee's measure with the
            // caller's, and the composition round to f is strict. Without
            // a written measure, `ways::falling` finds the one unsigned
            // parameter every function of the circle has, never set, that
            // every call in the circle passes on or makes smaller by a
            // constant and no round of calls passes on alone, so every
            // round falls in it. The measure stands between 0 and its
            // limit (`limit`: the `requires` bound or the type's range),
            // strictly falls between activations of f, and so f stands at
            // most limit+1 times — its rounds — whatever the instances:
            // the measure and its limit are read off the function's values
            // alone, and a generic instance changes only the frame, which
            // this bound takes at the largest over the instances. A
            // function in no circle stands once, a jump stands once (its
            // frame is replaced, not added). Each activation of f here
            // costs at most the largest such base frame, and at any moment
            // only the innermost activation's calls outside the component
            // stand below the way, so the exits are charged once, at the
            // largest exit of any instance; the sum over the functions
            // with that one exit bounds every way. The exact counts
            // above charge the same rounds once per function on a way at
            // its largest frame so far, which is never less than the
            // activations of the way cost; only this fallback may stand
            // in their place, and it must never stand below a way.
            let mut by_fn: HashMap<crate::sem::ty::Di, (u64, u64)> = HashMap::new();
            for l in 0..size {
                let e = by_fn.entry(nodes[members[l]].i).or_insert((0, mults[l]));
                e.0 = e.0.max(fr[l]);
            }
            let sum_value = by_fn.values()
                .fold(0u64, |a, (frame, mult)| a.saturating_add(frame.saturating_mul(*mult)))
                .saturating_add((0..size).map(|l| exit_of(l, &values)).max().unwrap_or(0));
            let exits: Vec<u64> = (0..size).map(|l| exit_of(l, &values)).collect();
            let words = size.div_ceil(64).max(1);
            let has = |mask: &[u64], l: usize| mask[l / 64] >> (l % 64) & 1 == 1;
            let adj: Vec<Vec<usize>> = (0..size)
                .map(|l| nodes[members[l]].children.iter().filter(|w| comp_id[**w] == c).map(|&w| local[&w]).collect())
                .collect();
            if words == 1 {
                // The same gather and count with the way as one word: a
                // state is its instance and its word, keyed packed.
                let same1: Vec<u64> = (0..size)
                    .map(|l| members.iter().enumerate().filter(|(_, &m)| nodes[m].i == nodes[members[l]].i).fold(0u64, |a, (j, _)| a | (1u64 << j)))
                    .collect();
                let mut states1: Vec<(usize, u64, u32)> = vec![];
                let mut at1: HashMap<u128, usize> = HashMap::new();
                let mut start1 = vec![usize::MAX; size];
                let mut open1: Vec<(usize, u64)> = (0..size).map(|l| (l, 0)).collect();
                let mut capped1 = false;
                while let Some((v, mask)) = open1.pop() {
                    let key = ((v as u128) << 64) | mask as u128;
                    if at1.contains_key(&key) {
                        continue;
                    }
                    if states1.len() >= STATE_CAP {
                        capped1 = true;
                        break;
                    }
                    let id = states1.len();
                    at1.insert(key, id);
                    let pop = mask.count_ones();
                    if pop == 0 {
                        start1[v] = id;
                    }
                    states1.push((v, mask, pop));
                    let nmask = mask | (1u64 << v);
                    for &w in &adj[v] {
                        if nmask >> w & 1 == 0 {
                            open1.push((w, nmask));
                        }
                    }
                }
                if capped1 {
                    for &m in &members {
                        values[m] = sum_value;
                    }
                } else {
                    let mut val1 = vec![0u64; states1.len()];
                    let mut order1: Vec<usize> = (0..states1.len()).collect();
                    order1.sort_by_key(|&s| std::cmp::Reverse(states1[s].2));
                    for s in order1 {
                        let (v, mask, _) = states1[s];
                        let nmask = mask | (1u64 << v);
                        let mut below = exits[v];
                        for &w in &adj[v] {
                            if nmask >> w & 1 == 0 {
                                below = below.max(val1[at1[&(((w as u128) << 64) | nmask as u128)]]);
                            }
                        }
                        let mut prevmax = 0u64;
                        let mut bits = mask & same1[v];
                        while bits != 0 {
                            prevmax = prevmax.max(fr[bits.trailing_zeros() as usize]);
                            bits &= bits - 1;
                        }
                        let charged = fr[v].saturating_add(mults[v].saturating_sub(1).saturating_mul(fr[v].saturating_sub(prevmax)));
                        val1[s] = below.saturating_add(charged);
                    }
                    for l in 0..size {
                        values[members[l]] = val1[start1[l]];
                    }
                }
            }
            if words != 1 {
            struct St {
                v: usize,
                mask: Vec<u64>,
                succ: Vec<usize>,
                pop: u32,
            }
            let mut states: Vec<St> = vec![];
            let mut at: HashMap<(usize, Vec<u64>), usize> = HashMap::new();
            let mut start_of = vec![usize::MAX; size];
            let mut open: Vec<(usize, Vec<u64>)> = (0..size).map(|l| (l, vec![0; words])).collect();
            let mut capped = false;
            while let Some((v, mask)) = open.pop() {
                if at.contains_key(&(v, mask.clone())) {
                    continue;
                }
                if states.len() >= STATE_CAP {
                    capped = true;
                    break;
                }
                let pop: u32 = mask.iter().map(|w| w.count_ones()).sum();
                let id = states.len();
                at.insert((v, mask.clone()), id);
                if pop == 0 {
                    start_of[v] = id;
                }
                states.push(St { v, mask: mask.clone(), succ: vec![], pop });
                let mut nmask = mask;
                nmask[v / 64] |= 1u64 << (v % 64);
                for &w in &adj[v] {
                    if !has(&nmask, w) {
                        open.push((w, nmask.clone()));
                    }
                }
            }
            if capped {
                for &m in &members {
                    values[m] = sum_value;
                }
            } else {
                for st in states.iter_mut() {
                    let mut nmask = st.mask.clone();
                    nmask[st.v / 64] |= 1u64 << (st.v % 64);
                    // A successor stands where the gather put one: outside
                    // the way with this instance added (a step back to an
                    // instance already on the way, this one included,
                    // counts nothing, as the gather counted it).
                    st.succ = adj[st.v].iter().filter(|&&w| !has(&nmask, w)).map(|&w| at[&(w, nmask.clone())]).collect();
                }
                let mut order: Vec<usize> = (0..states.len()).collect();
                order.sort_by_key(|&s| std::cmp::Reverse(states[s].pop));
                let mut val = vec![0u64; states.len()];
                let same_words: Vec<Vec<u64>> = (0..size)
                    .map(|l| {
                        let mut w = vec![0u64; words];
                        for (j, &m) in members.iter().enumerate() {
                            if nodes[m].i == nodes[members[l]].i {
                                w[j / 64] |= 1u64 << (j % 64);
                            }
                        }
                        w
                    })
                    .collect();
                for s in order {
                    let below = states[s].succ.iter().map(|&t| val[t]).max().unwrap_or(0).max(exits[states[s].v]);
                    let v = states[s].v;
                    let mut prevmax = 0u64;
                    for wi in 0..words {
                        let mut bits = states[s].mask[wi] & same_words[v][wi];
                        while bits != 0 {
                            prevmax = prevmax.max(fr[wi * 64 + bits.trailing_zeros() as usize]);
                            bits &= bits - 1;
                        }
                    }
                    let charged = fr[v].saturating_add(mults[v].saturating_sub(1).saturating_mul(fr[v].saturating_sub(prevmax)));
                    val[s] = below.saturating_add(charged);
                }
                for l in 0..size {
                    values[members[l]] = val[start_of[l]];
                }
            }
            }
        }
    }
    values[0]
}

/// The calls `i` makes, as instances: whom each may run, the givings its
/// parameters stand under there, and the types they stand under. `deepest`
/// walks these on a heap stack, so no call chain, however long its ways
/// grow, is walked on the call stack.
fn deep_children(
    x: &mut Cx,
    i: Di,
    cand: &BTreeMap<(u32, String), BTreeSet<Di>>,
    flow: &Flow,
    binds: &HashMap<String, Di>,
    types: &Bound,
) -> Vec<(Di, HashMap<String, Di>, Bound)> {
    let mut out = Vec::new();
    if let Some(sites) = flow.sites.get(&i) {
        for site in sites {
            let Some(c) = &site.callee else { continue };
            let call = &site.call;
            let d = x.s.d(*c);
            let with_raw = x.s.i(call).bound.clone();
            let with: Bound = with_raw.iter().flat_map(|b| b.iter()).map(|(n, t)| (*n, x.s.subst(t, types))).collect();
            let gens_c = x.s.d(*c).gens.clone();
            let with = enriched(x, &with, &gens_c, x.s.d(*c).m);
            if let Some(next) = &site.next {
                let of = x.s.subst(next, types);
                for g in super::ways::runs(x.s, *c, Some(&of)) {
                    out.push((g, HashMap::new(), Bound::from([("Self", of.clone())])));
                }
            } else if d.interface.is_some() {
                let b = flow.child(x, i, site, *c, binds);
                // A receiver `f.of(to)` of a `fields::[S]()` loop stands for
                // some field of the concrete `S` in the bound: every field
                // type of `S` is a receiver it may run on.
                let field_of: Option<T> = with.get("Self").and_then(|s| {
                    if !matches!(s, T::Gen(_)) {
                        return None;
                    }
                    let from_field = with.values().find_map(|v| {
                        let v = v.deref().clone();
                        (v.n() == "Field").then(|| v.arg(0).clone())
                    });
                    let from_caller = x.s.d(i).gens.iter().find_map(|(g, bounds)| {
                        bounds.iter().any(|b| b.starts_with("fields[")).then(|| types.get(g).cloned()).flatten()
                    });
                    from_field.or(from_caller)
                        .or_else(|| with.get(&crate::base::name::name("S")).cloned())
                        .or_else(|| types.get(&crate::base::name::name("S")).cloned())
                        .filter(|s| s.decl().is_some() && !s.has_gen())
                });
                if let Some(s_ty) = field_of {
                    let fields = x.s.members(&s_ty.clone());
                    if !fields.is_empty() {
                        for (_, ft) in &fields {
                            for g in super::ways::runs(x.s, *c, Some(ft)) {
                                let mut w2 = with.clone();
                                w2.insert(crate::base::name::name("Self"), ft.clone());
                                if let Some(pat) = x.s.d(g).self_type.clone() {
                                    let mut bb = Bound::new();
                                    if x.s.unify(&pat, ft, &mut bb) {
                                        for (k, v) in bb {
                                            w2.entry(k).or_insert(v);
                                        }
                                    }
                                }
                                out.push((g, b.clone(), w2));
                            }
                        }
                    } else {
                        for g in super::ways::runs(x.s, *c, with.get("Self")) {
                            out.push((g, b.clone(), with.clone()));
                        }
                    }
                } else {
                    for g in super::ways::runs(x.s, *c, with.get("Self")) {
                        out.push((g, b.clone(), with.clone()));
                    }
                }
            } else if d.node.n == "type_item" {
                match flow.value(x, i, &site.via, binds) {
                    Some(g) => {
                        let b = flow.child(x, i, site, g, binds);
                        out.push((g, b, with.clone()));
                    }
                    None => match cand.get(&(d.m.0, d.name.to_string())) {
                        Some(set) if !set.is_empty() => {
                            for g in set.clone() {
                                out.push((g, HashMap::new(), Bound::new()));
                            }
                        }
                        _ => out.push((*c, HashMap::new(), Bound::new())),
                    },
                }
            } else {
                let b = flow.child(x, i, site, *c, binds);
                out.push((*c, b, with.clone()));
            }
        }
    } else {
        // Callees of a function no module lists are read from its body.
        let own: Vec<Di> = match x.calls.get(&i) {
            Some(c) => c.iter().copied().collect(),
            None => {
                let mut v = vec![];
                if let Some(bd) = x.s.known(i).body.clone() {
                    crate::base::ast::each_expr(&bd, &mut |e| v.extend(e.call().and(x.s.i(e).func)));
                }
                v
            }
        };
        for c in own {
            let d = x.s.d(c);
            match cand.get(&(d.m.0, d.name.to_string())).filter(|_| d.node.n == "type_item") {
                Some(set) if !set.is_empty() => {
                    for g in set.clone() {
                        out.push((g, HashMap::new(), Bound::new()));
                    }
                }
                _ => out.push((c, HashMap::new(), Bound::new())),
            }
        }
    }
    out
}

/// Where memory keeps rows apart, a program of several domains says whose rows it allocates.
fn rows(x: &mut Cx, m: Mi, every: &[Arc<Decl>]) {
    let all: Vec<_> = x.s.m(m).all().into_iter().map(|i| x.s.d(i)).collect();
    let domains = all.iter().filter(|d| d.kind == "declare" && d.text().contains(":domain(")).count();
    if domains < 2 {
        return;
    }
    let faces: Vec<_> = all.iter().filter(|d| d.kind == "declare").map(|d| d.text()).collect();
    let near = |t: &str| faces.iter().any(|f| f.contains(&format!("platform[{t}]")));
    let boards = x.s.impls.iter().filter(|i| near(i.interface)).map(|i| i.target).collect::<Vec<_>>();
    let apart = every.iter().filter(|d| boards.contains(&d.name)).any(|d| d.text().contains("disturbance:.guard_rows("));
    if !apart {
        return;
    }
    let fs: Vec<&Func> = x.all.iter().filter(|f| f.d.m == m).collect();
    for f in fs {
        if !x.mine(f) {
            continue;
        }
        let mut found = vec![];
        f.each_expr(&mut |e| {
            let Some((_, args)) = e.call() else { return };
            let Some(d) = x.s.i(e).func.map(|i| x.s.d(i)) else { return };
            let of_pages = x.s.mod_name(&d) == "gabbro.pages" && d.name.starts_with("allocate");
            if of_pages && !args.iter().any(|a| a.1.any(&mut |e| matches!(e.k, K::Dot("rows_of")))) {
                found.push((e.l, d.name));
            }
        });
        for (l, n) in found {
            x.r.refuse(&f.d, l, "rows-shared", format!("pages.{n} beside a second domain"));
        }
    }
}

/// The code and the arguments in one packet are of one kernel and one device.
fn kernels(x: &mut Cx, m: Mi) {
    for i in x.s.m(m).all() {
        let d = x.s.d(i);
        if d.kind != "layout" {
            continue;
        }
        let fields = x.s.fields(i).to_vec();
        let of = |n: &str| {
            let hit = fields.iter().filter(|f| f.1.n() == "launch" && f.1.arg(2).to_string() == n);
            hit.map(|f| f.1.args()[..2].to_vec()).collect::<Vec<_>>()
        };
        let (code, given) = (of(".code"), of(".arguments"));
        // an array or a choice of them would leave open which of them the other one belongs to
        let hidden = |t: &T| t.n() != "launch" && rx(r"\blaunch\[").is(&t.to_string());
        let hidden = fields.iter().any(|f| hidden(&f.1));
        let alone = code.len().max(given.len()) > 1 || code != given;
        if hidden || alone {
            x.r.refuse_whole(&d, "kernel-mismatch", "not one code and the arguments of it");
        }
    }
}
