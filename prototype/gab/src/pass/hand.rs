//! Handing over with an atomic: the rules of section 11.4.
use super::Report;
use crate::base::ast::{expr as ast_expr, Bind, Body, Ep, Sk, K, S};
use crate::base::name::{name, Name};
use crate::sem::ty::{Di, Mi, T};
use crate::sem::{Decl, Sem};
use std::collections::BTreeSet;
use std::sync::Arc;

/// `given(places, atomic)` in a record.
struct Given {
    places: String,
    atomic: Name,
}

struct Record {
    m: Mi,
    di: Di,
    d: Arc<Decl>,
    given: Vec<Given>,
}

/// The places of a `given` as text, from the clause expression itself.
fn place_text(e: &Ep) -> String {
    match &e.k {
        K::Call(f, args) if f.id().is_some_and(|n| n == "ring") => {
            format!("ring({})", args.iter().map(|a| shown(&a.1)).collect::<Vec<_>>().join(","))
        }
        _ => shown(e),
    }
}

fn records(s: &Sem) -> Vec<Record> {
    let mut all = vec![];
    for i in s.all_mods().flat_map(|m| s.m(m).all()) {
        let d = s.d(i);
        if d.kind != "record" {
            continue;
        }
        let mut given = vec![];
        for me in d.node.all(&["member", "place"]).filter(|m| m.c[0].is(&["invariant"])) {
            let Some(x) = me.c.get(1).and_then(|c| c.node()) else { continue };
            ast_expr(x).visit(&mut |e| {
                let K::Call(f, args) = &e.k else { return };
                if !f.id().is_some_and(|n| matches!(n, "given" | "given_empty")) || args.len() < 2 {
                    return;
                }
                let atomic = match &args[1].1.k {
                    K::Id(n) => *n,
                    _ => name(last(&shown(&args[1].1))),
                };
                given.push(Given { places: place_text(&args[0].1), atomic });
            });
        }
        if !given.is_empty() {
            all.push(Record { m: d.m, di: i, d, given });
        }
    }
    all
}


/// A place or a value as text.
fn shown(e: &Ep) -> String {
    match &e.k {
        K::Id(n) | K::Lit(_, n) => n.to_string(),
        K::Fld(a, n) => format!("{}.{n}", shown(a)),
        K::Idx(a, _) => format!("{}[]", shown(a)),
        K::Un(_, a) => shown(a),
        K::Dot(n) => format!(".{n}"),
        _ => "?".into(),
    }
}

fn last(t: &str) -> &str {
    crate::sem::last_part(t)
}

/// Behind owners and borrows of memory: `own[common[Line]]` stands on `Line`.
fn unwrap_owner<'a>(t: &'a T) -> &'a T {
    match t {
        T::N(n, a, ..) if matches!(*n, "own" | "lent" | "common") && !a.is_empty() => unwrap_owner(&a[0]),
        t => t,
    }
}

/// The record an expression stands on, through the owners it is held by.
fn expr_decl(s: &Sem, e: &Ep) -> Option<Di> {
    unwrap_owner(s.i(e).ty.deref()).decl()
}

/// The record a field receiver stands on (`Place` in `place.state`, `Line` in `self.line.tail`).
fn base_decl(s: &Sem, e: &Ep) -> Option<Di> {
    match &e.k {
        K::Fld(a, _) | K::Idx(a, _) => expr_decl(s, a),
        _ => None,
    }
}

/// The root and its name of a place (`self` in `self.line.tail`).
fn root_of<'a>(e: &'a Ep) -> Option<(Name, &'a Ep)> {
    match &e.k {
        K::Id(n) => Some((*n, e)),
        K::Fld(a, _) | K::Idx(a, _) | K::Un(_, a) => root_of(a),
        _ => None,
    }
}

/// An operation on an atomic, and the statements that come before it on its way.
#[derive(Clone)]
struct Op<'a> {
    l: usize,
    what: Name,
    on: String,
    recv: Ep,
    args: Vec<String>,
    before: Vec<&'a Arc<S>>,
}

impl Op<'_> {
    fn arg(&self, i: usize) -> &str {
        self.args.get(i).map_or("", |a| a)
    }
}

const OPERATIONS: [&str; 13] = [
    "compare_exchange_weak", "load", "store", "compare_exchange", "exchange", "fetch_add", "fetch_sub", "fetch_or",
    "fetch_and", "add", "sub", "or", "and",
];

/// Every expression with the statements before it.
fn walk<'a>(b: &'a [Arc<S>], before: &mut Vec<&'a Arc<S>>, f: &mut dyn FnMut(&'a Ep, &[&'a Arc<S>])) {
    let start = before.len();
    for s in b {
        s.exprs().into_iter().for_each(|e| e.visit(&mut |e| f(e, before)));
        s.bodies().into_iter().for_each(|b| walk(b, before, f));
        before.push(s);
    }
    before.truncate(start);
}

fn operations(b: &[Arc<S>]) -> Vec<Op<'_>> {
    let mut all = vec![];
    walk(b, &mut vec![], &mut |e, before| {
        if let Some((on, what, args)) = super::method_call(e).filter(|c| OPERATIONS.contains(&c.1)) {
            let args = args.iter().map(|a| shown(&a.1)).collect();
            all.push(Op { l: e.l, what, on: shown(on), recv: on.clone(), args, before: before.to_vec() });
        }
    });
    all
}

/// Statements that every way takes.
fn plain<'a>(all: &'a [&Arc<S>]) -> impl Iterator<Item = &'a Arc<S>> + 'a {
    let divides = |s: &S| {
        matches!(s.k, Sk::If { .. } | Sk::Loop(_) | Sk::Match { .. } | Sk::With { .. } | Sk::Block(_) | Sk::Repeated { .. })
    };
    all.iter().copied().filter(move |s| !divides(s))
}

pub fn run(s: &mut Sem) -> Report {
    super::worlds_run(s, |s, w, _| run_world(s, w))
}

fn run_world(s: &mut Sem, w: &[(usize, bool)]) -> Report {
    let mut r = Report::new("hand");
    let functions: Vec<(Di, Arc<Decl>)> =
        super::functions(s).into_iter().filter(|i| s.active_in(*i, w)).map(|i| (i, s.d(i))).collect();
    let (mut records, mut n) = (records(s), 0);
    records.retain(|q| s.active_in(q.di, w));
    let bodies: Vec<_> =
        functions.iter().filter_map(|f| Some((f.0, &f.1, s.known(f.0).body.clone()?))).collect();
    // The operations on atomics and the record types an expression may stand on, walked
    // once for every body, not once per record with a `given`: a body that never mentions
    // the record can neither touch its places nor operate on its atomic.
    let ops_all: Vec<Vec<Op>> = bodies.iter().map(|(_, _, b)| operations(b)).collect();
    // The record types a function's clauses mention, walked once: a clause
    // that names no place of the record is read without an order nowhere.
    let clause_mentions: Vec<BTreeSet<Di>> = functions
        .iter()
        .map(|(i, _)| {
            let mut set = BTreeSet::new();
            for (_, c) in &s.known(*i).clauses {
                c.visit(&mut |x| {
                    if let Some(d) = expr_decl(s, x) {
                        set.insert(d);
                    }
                });
            }
            set
        })
        .collect();
    let mentions: Vec<BTreeSet<Di>> = bodies
        .iter()
        .map(|(_, _, b)| {
            let mut set = BTreeSet::new();
            for st in b.iter() {
                st.visit(&mut |st| {
                    st.exprs().into_iter().for_each(|e| {
                        e.visit(&mut |x| {
                            if let Some(d) = expr_decl(s, x) {
                                set.insert(d);
                            }
                        })
                    })
                });
            }
            set
        })
        .collect();
    for q in &records {
        // A plain place of this record may be touched in any module that can name it, so neither
        // the taken-first scan nor the collection of stores stops at the record's own module.
        for (j, (_, d, body)) in bodies.iter().enumerate() {
            if mentions[j].contains(&q.di) {
                taken_first(&mut r, s, q, d, body);
            }
        }
        clauses_taken_first(&mut r, s, q, &functions, &clause_mentions);
        let atomics: BTreeSet<Name> = q.given.iter().map(|g| g.atomic).collect();
        for a in atomics {
            let mut all = vec![];
            for (j, (fi, d, _)) in bodies.iter().enumerate() {
                if !mentions[j].contains(&q.di) {
                    continue;
                }
                // The name of the atomic is not enough (`state` stands in many records): the
                // receiver has to be a record of this type.
                let of_record = |o: &Op| last(&o.on) == a && base_decl(s, &o.recv) == Some(q.di);
                all.extend(ops_all[j].iter().filter(|o| of_record(o)).map(|o| (*fi, *d, (*o).clone())));
            }
            n += all.len();
            check_atomic(&mut r, q, a, &all);
            if !all.iter().any(|o| o.2.what.starts_with("compare_exchange")) {
                ends(&mut r, s, q, a, &all, &bodies, &mentions);
            }
        }
    }
    r.summary = format!("{} records with given, {n} operations on their atomics", records.len());
    r
}

/// Does the record `end` hold a common owner of `q` in a private field, by its declared field types?
fn holds_end(s: &mut Sem, end: Di, q: Di) -> bool {
    let ed = s.d(end);
    if ed.kind != "record" {
        return false;
    }
    let fields = s.fields(end);
    fields.iter().any(|(fname, fty)| {
        let public = ed.node.all(&["member"]).any(|m| m.names().first() == Some(fname) && m.pub_vis() > 0);
        if public {
            return false;
        }
        let T::N(n, args, ..) = fty.deref() else { return false };
        if *n != "own" || args.is_empty() {
            return false;
        }
        match args[0].deref() {
            T::N(n2, args2, ..) => *n2 == "common" && args2.first().is_some_and(|x| x.deref().decl() == Some(q)),
            _ => false,
        }
    })
}

/// The end an operation reaches through, by the declared type of its root: `None` alone with the
/// record, `Some(end)` through a `&mut` of that end, and nothing when it reaches it no other way.
fn held_end(s: &mut Sem, di: Di, o: &Op, q: &Record) -> Option<Option<Di>> {
    let (root, root_ep) = root_of(&o.recv)?;
    // The type the root was declared with, from the signature sem made of it (`Self` already
    // stands for its type there); a local root keeps the type sem gave the expression.
    let sig_pt = s.signature(di).params.iter().find(|p| p.0 == root).map(|p| p.1.clone());
    let info_pt = s.i(root_ep).ty.clone();
    let pt = sig_pt.filter(|t| !t.is_nil()).or_else(|| (!info_pt.is_nil()).then_some(info_pt))?;
    // Whoever has the record alone, by `&mut` or by value, is giver and taker.
    if matches!(&pt, T::Ref(mode, inner) if *mode == "mut" && inner.decl() == Some(q.di))
        || matches!(&pt, T::N(n, args, ..) if *n == "own" && args.first().is_some_and(|x| x.deref().decl() == Some(q.di)))
    {
        return Some(None);
    }
    let T::Ref(mode, inner) = &pt else { return None };
    if *mode != "mut" {
        return None;
    }
    let held = inner.decl()?;
    if s.d(held).m != q.m || !holds_end(s, held, q.di) {
        return None;
    }
    Some(Some(held))
}

/// Rule 1: who gives by `a`, and who takes by a load of it, holds an end, a linear value that is made once.
fn ends(
    r: &mut Report,
    s: &mut Sem,
    q: &Record,
    a: Name,
    all: &[(Di, &Arc<Decl>, Op)],
    bodies: &[(Di, &Arc<Decl>, Arc<Body>)],
    mentions: &[BTreeSet<Di>],
) {
    // Which end stands for each operation first, so that a second end is refused wherever the
    // first stands in the text: the end is the one made once in the function that builds the
    // record, when one of them is.
    let mut helds: Vec<Option<Option<Di>>> = vec![];
    for (di, _, o) in all {
        let relevant = o.what == "store" || (o.what == "load" && o.arg(0) == ".acquire");
        helds.push(if relevant { held_end(s, *di, o, q) } else { Some(None) });
    }
    let mut preferred: std::collections::BTreeMap<&str, Di> = std::collections::BTreeMap::new();
    let mut made_ok: std::collections::BTreeMap<Di, bool> = std::collections::BTreeMap::new();
    for ((_, _, o), h) in all.iter().zip(&helds) {
        let Some(Some(e)) = h else { continue };
        let ok = *made_ok.entry(*e).or_insert_with(|| made_check(s, q, *e, bodies, mentions));
        let cur = preferred.entry(o.what).or_insert(*e);
        if ok && !made_ok.get(cur).copied().unwrap_or(false) {
            *cur = *e;
        }
    }
    let mut checked: BTreeSet<Di> = BTreeSet::new();
    for ((_, d, o), h) in all.iter().zip(&helds) {
        if o.what != "store" && !(o.what == "load" && o.arg(0) == ".acquire") {
            continue;
        }
        match h {
            None => {
                r.refuse(d, o.l, "handover-conflict", format!("{a}.{}: not through a &mut of an end", o.what))
            }
            Some(None) => {}
            Some(Some(e)) => {
                if preferred[o.what] != *e {
                    r.refuse(
                        d,
                        o.l,
                        "handover-conflict",
                        format!("{a}.{}: {} is a second end for it", o.what, s.d(*e).name),
                    );
                }
                checked.insert(*e);
            }
        }
    }
    // Each end is walked once, however many operations reach it.
    for e in checked {
        made_once(r, s, q, e, bodies, mentions);
    }
}

/// Does this call make a value of the record `of`: a construction of it sem saw, or a function of
/// that record that gives one back (its `new` and kin).
fn makes(s: &Sem, e: &Ep, of: Di) -> bool {
    if !matches!(e.k, K::Call(..)) {
        return false;
    }
    let info = s.i(e);
    if info.ctor == Some(of) {
        return true;
    }
    let result = info.ty.deref();
    if result.is_ref() || result.decl() != Some(of) {
        return false;
    }
    let Some(f) = info.func else { return false };
    let fd = s.d(f);
    let od = s.d(of);
    fd.m == od.m && fd.owner == Some(od.name)
}

/// Whether a body builds the record, and whether it makes the end inside a loop.
fn made_flags(s: &Sem, q: &Record, end: Di, body: &[Arc<S>]) -> (bool, bool) {
    let (mut record, mut again) = (false, false);
    for st in body.iter() {
        st.visit(&mut |st| st.exprs().into_iter().for_each(|e| e.visit(&mut |e| record |= makes(s, e, q.di))));
        st.visit(&mut |st| {
            if matches!(st.k, Sk::Loop(_)) {
                let mut inner =
                    |x: &S| x.exprs().into_iter().for_each(|e| e.visit(&mut |e| again |= makes(s, e, end)));
                st.visit(&mut inner);
            }
        });
    }
    (record, again)
}

/// Whether the end is made in a function that builds the record and not in a loop, wherever
/// else it may also be made (those makings made_once refuses at their own places).
fn made_check(s: &Sem, q: &Record, end: Di, bodies: &[(Di, &Arc<Decl>, Arc<Body>)], mentions: &[BTreeSet<Di>]) -> bool {
    let mut ok = false;
    for ((_, _, body), seen) in bodies.iter().zip(mentions) {
        // A body that builds neither the record nor the end says nothing here.
        if !seen.contains(&q.di) || !seen.contains(&end) {
            continue;
        }
        let (record, again) = made_flags(s, q, end, body);
        if record && !again {
            walk(body, &mut vec![], &mut |e, _| ok |= makes(s, e, end));
        }
    }
    ok
}

/// An end is made in one place, in the function that builds the record, and not in a loop.
fn made_once(r: &mut Report, s: &Sem, q: &Record, end: Di, bodies: &[(Di, &Arc<Decl>, Arc<Body>)], mentions: &[BTreeSet<Di>]) {
    let end_name = s.d(end).name;
    let mut count = 0;
    for ((_, d, body), seen) in bodies.iter().zip(mentions) {
        // A body that never mentions the end makes none of it.
        if !seen.contains(&end) {
            continue;
        }
        let (record, again) = made_flags(s, q, end, body);
        walk(body, &mut vec![], &mut |e, _| {
            if makes(s, e, end) {
                count += 1;
                if count > 1 || again || !record {
                    r.refuse(d, e.l, "handover-conflict", format!("{end_name} is made where {} is not built once", q.d.name));
                }
            }
        });
    }
}

fn check_atomic(r: &mut Report, q: &Record, a: Name, all: &[(Di, &Arc<Decl>, Op)]) {
    let of = |what: &'static str| all.iter().filter(move |o| o.2.what == what);
    let expected: BTreeSet<&str> = of("compare_exchange").map(|o| o.2.arg(0)).collect();
    let grows = q.given.iter().filter(|g| g.atomic == a).all(|g| g.places.contains("ring"));
    for (_, d, o) in all {
        let mut bad = |n: Name, t: String| r.refuse(d, o.l, n, t);
        match o.what {
            "store" => stored(o, a, &expected, &mut bad),
            "load" if o.arg(0) == ".acquire" && !grows => {
                bad("handover-conflict", format!("a load of {a} takes places that an old value gives wrongly"));
            }
            "compare_exchange" | "compare_exchange_weak" if !matches!(o.arg(2), ".acquire" | ".acquire_release") => {
                bad("race-possible", format!("the winner of {a} takes with {}", o.arg(2)));
            }
            "load" | "compare_exchange" | "compare_exchange_weak" => {}
            w => bad("handover-conflict", format!("{w} of {a} hands over nothing by the rules")),
        }
    }
}

/// A store gives the places back: by the winner of an exchange, or by the only one who stores.
fn stored(o: &Op, a: Name, expected: &BTreeSet<&str>, bad: &mut dyn FnMut(Name, String)) {
    let mut won = None;
    for s in plain(&o.before) {
        s.visit(&mut |s| {
            s.exprs().into_iter().for_each(|e| {
                e.visit(&mut |e| {
                    if let Some((on, "compare_exchange" | "compare_exchange_weak", args)) = super::method_call(e) {
                        if shown(on) == o.on {
                            won = args.get(1).map(|a| shown(&a.1));
                        }
                    }
                })
            })
        });
    }
    match won {
        Some(v) if expected.contains(v.as_str()) => {
            bad("handover-conflict", format!("{a}: another operation leaves the value {v} of the winner"));
        }
        Some(_) => {}
        None if !expected.is_empty() => {
            bad("handover-conflict", format!("{a} is stored without having won an exchange"));
        }
        None => {}
    }
    if o.arg(1) != ".release" {
        bad("order-invalid", format!("{a}.store with {}", o.arg(1)));
    }
}

/// The plain places of a record that its `given` clauses name.
fn given_data(q: &Record) -> BTreeSet<String> {
    let first_name = |p: &str| {
        let p = p.strip_prefix("ring(").map_or(p, |x| x);
        let n: String = p.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
        (!n.is_empty()).then_some(n)
    };
    q.given.iter().filter_map(|g| first_name(&g.places)).collect()
}

/// A plain access to a place the atomic gives: an element of a given plain array, or a given
/// plain field of a record of this type, however the record was reached (a field of a field, an
/// array element). The field node under an index is visited after the index (pre-order): its own
/// visit must not count as a second, plain access.
fn is_data_access(e: &Ep, s: &Sem, q: &Record, data: &BTreeSet<String>, index_bases: &mut BTreeSet<u32>) -> bool {
    match &e.k {
        K::Idx(a, _) if matches!(&a.k, K::Fld(b, n) if data.contains(*n) && expr_decl(s, b) == Some(q.di)) => {
            if let K::Fld(..) = &a.k {
                index_bases.insert(a.id);
            }
            true
        }
        K::Fld(a, n) if data.contains(*n) && !index_bases.contains(&e.id) && expr_decl(s, a) == Some(q.di) => true,
        _ => false,
    }
}

/// Whether the place reaches a given plain field through fields, indices and borrows.
fn reaches_data(e: &Ep, s: &Sem, q: &Record, data: &BTreeSet<String>) -> bool {
    match &e.k {
        K::Fld(a, n) => (data.contains(*n) && expr_decl(s, a) == Some(q.di)) || reaches_data(a, s, q, data),
        K::Idx(a, _) => reaches_data(a, s, q, data),
        K::Un(_, a) => reaches_data(a, s, q, data),
        _ => false,
    }
}

fn borrow_of(val: &Ep, s: &Sem, q: &Record, data: &BTreeSet<String>, borrows: &BTreeSet<Name>) -> bool {
    match &val.k {
        K::Un(_, a) => reaches_data(a, s, q, data),
        K::Id(n) => borrows.contains(n),
        _ => false,
    }
}

/// The taken state and the borrow locals (names bound to `&` of a given place) after the
/// statements that every way takes, in order.
fn held_state(before: &[&Arc<S>], s: &Sem, q: &Record, data: &BTreeSet<String>) -> (bool, BTreeSet<Name>) {
    let (mut taken, mut borrows) = (false, BTreeSet::new());
    for st in plain(before) {
        match &st.k {
            Sk::Let { b: Bind::Name { n, .. }, v: Some(val), .. } => {
                if borrow_of(val, s, q, data, &borrows) {
                    borrows.insert(*n);
                } else {
                    borrows.remove(n);
                }
            }
            Sk::Assign { p, v, .. } => {
                if let K::Id(n) = &p.k {
                    if borrow_of(v, s, q, data, &borrows) {
                        borrows.insert(*n);
                    } else {
                        borrows.remove(n);
                    }
                }
            }
            _ => {}
        }
        st.visit(&mut |x| {
            x.exprs().into_iter().for_each(|e| e.visit(&mut |e| takes(q, e, &mut taken)));
        });
    }
    (taken, borrows)
}

/// The places that an atomic gives are touched only after they were taken with it. A borrow of
/// such a place kept in a local is touched where the local is used, so a write through it after
/// the giving store is an access like any other.
fn taken_first(r: &mut Report, s: &Sem, q: &Record, d: &Decl, body: &[Arc<S>]) {
    let data = given_data(q);
    let mut index_bases: BTreeSet<u32> = BTreeSet::new();
    let mut has_borrow_local = false;
    for st in body {
        st.visit(&mut |st| match &st.k {
            Sk::Let { v: Some(val), .. } | Sk::Assign { v: val, .. } => {
                has_borrow_local |= reaches_data(val, s, q, &data);
            }
            _ => {}
        });
    }
    walk(body, &mut vec![], &mut |e, before| {
        if is_data_access(e, s, q, &data, &mut index_bases) {
            let mut taken = false;
            for s in plain(before) {
                s.visit(&mut |s| s.exprs().into_iter().for_each(|e| e.visit(&mut |e| takes(q, e, &mut taken))));
            }
            if !taken {
                r.refuse(d, e.l, "race-possible", format!("{} without having taken it", shown(e)));
            }
            return;
        }
        if has_borrow_local {
            if let K::Id(n) = &e.k {
                let (taken, borrows) = held_state(before, s, q, &data);
                if borrows.contains(n) && !taken {
                    r.refuse(d, e.l, "race-possible", format!("{} without having taken it", shown(e)));
                }
            }
        }
    });
}

/// A clause is read by the caller, before any taking in the body it stands on: a given plain
/// place in a clause is read without an order (11.4).
fn clauses_taken_first(r: &mut Report, s: &Sem, q: &Record, functions: &[(Di, Arc<Decl>)], clause_mentions: &[BTreeSet<Di>]) {
    let data = given_data(q);
    if data.is_empty() {
        return;
    }
    for ((i, d), seen) in functions.iter().zip(clause_mentions) {
        if !seen.contains(&q.di) {
            continue;
        }
        for (_, c) in &s.known(*i).clauses {
            let mut index_bases: BTreeSet<u32> = BTreeSet::new();
            c.visit(&mut |e| {
                if is_data_access(e, s, q, &data, &mut index_bases) {
                    r.refuse(d, e.l, "race-possible", format!("{} in a clause, before it was taken", shown(e)));
                }
            });
        }
    }
}

fn takes(q: &Record, e: &Ep, taken: &mut bool) {
    let Some((on, what, args)) = super::method_call(e) else { return };
    if !q.given.iter().any(|g| g.atomic == last(&shown(on))) {
        return;
    }
    match what {
        "load" if args.first().is_some_and(|a| a.1.is_dot("acquire")) => *taken = true,
        "compare_exchange" | "compare_exchange_weak" => *taken = true,
        "store" => *taken = false,
        _ => {}
    }
}
