//! Orders that a program must keep: one entry per device, tags of one direction, durable writes, last answers.
use super::super::{dotted, method_call, root, Func};
use super::Cx;
use crate::base::ast::{self, Bind, Body, Ep, Sk, K, S};
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::sem::ty::Mi;
use std::collections::{BTreeMap, BTreeSet};

pub fn check(x: &mut Cx) {
    // The functions of each program module, grouped once: asking per module
    // would walk every function for every module.
    let mut by_module: BTreeMap<Mi, Vec<Func>> = BTreeMap::new();
    for f in &x.all {
        by_module.entry(f.d.m).or_default().push(f.clone());
    }
    for m in x.programs.clone() {
        let mine: Vec<Func> = by_module
            .get(&m)
            .into_iter()
            .flatten()
            .filter(|f| f.body.is_some() && x.mine(f))
            .cloned()
            .collect();
        one_entry(x, m, &mine);
        one_direction(x, m, &mine);
        for f in &mine {
            f.each(&mut |s| {
                if let Sk::With { guards, b, .. } = &s.k {
                    if let Some(n) = guards.first().and_then(|g| durable(x, m, &g.1)) {
                        durable_order(x, f, n, b);
                    }
                }
            });
            persist_scopes(x, f);
            answers(x, f);
        }
    }
}

/// The declarations of the module whose text matches.
fn declared(x: &Cx, m: Mi, is: impl Fn(&str) -> bool) -> BTreeSet<Name> {
    let all = x.s.m(m).all().into_iter().map(|i| x.s.d(i)).filter(|d| d.kind == "declare");
    all.filter(|d| is(&d.text())).map(|d| d.name).collect()
}

/// Two entries that run at the same time do not share a device; tests run one after the other.
fn one_entry(x: &mut Cx, m: Mi, mine: &[Func]) {
    let devices = declared(x, m, |t| rx(r":device\[").is(t));
    let mut used: BTreeMap<String, Vec<&Func>> = BTreeMap::new();
    for entry in mine.iter().filter(|f| f.on().is_some_and(|o| o.0 != "test")) {
        let mut all = BTreeSet::new();
        for f in mine {
            if f.i != entry.i && !x.reaches(entry.i, f.i) {
                continue;
            }
            f.each_expr(&mut |e| all.extend(device(x, m, e, &devices)));
        }
        all.into_iter().for_each(|n| used.entry(n).or_default().push(entry));
    }
    for (n, by) in used.iter().filter(|u| u.1.len() > 1) {
        let names: Vec<Name> = by.iter().map(|f| f.d.name).collect();
        x.r.refuse_whole(&by[1].d, "race-possible", format!("{n} in {}", names.join(" and ")));
    }
}

fn device(x: &mut Cx, m: Mi, e: &Ep, devices: &BTreeSet<Name>) -> Option<String> {
    match &e.k {
        K::Id(n) => devices.contains(n).then(|| n.to_string()),
        K::Fld(a, n) if x.s.i(e).ty.deref().n() == "device" => {
            let of = x.s.find_d(m, a.id()?)?;
            (x.s.d(of).kind == "declare").then(|| format!("{}.{n}", a.id().unwrap()))
        }
        _ => None,
    }
}

/// A tag that comes back is not taken for one of the other side.
fn one_direction(x: &mut Cx, m: Mi, mine: &[Func]) {
    let contexts = declared(x, m, |t| t.contains(":tag_context") && !t.contains("both_sides:true"));
    let (mut made, mut checked) = (BTreeSet::new(), BTreeMap::new());
    for f in mine {
        f.each_expr(&mut |e| {
            let Some((_, what @ ("tag" | "sign" | "verify" | "verify_from"), args)) = method_call(e) else { return };
            for n in args.iter().filter_map(|a| a.1.id()).filter(|n| contexts.contains(n)) {
                if what.starts_with("verify") {
                    checked.entry(n).or_insert((f, e.l));
                } else {
                    made.insert(n);
                }
            }
        });
    }
    for (n, (f, l)) in checked {
        if made.contains(n) {
            x.r.refuse(&f.d, l, "key-misuse", n);
        }
    }
}

fn durable(x: &Cx, m: Mi, guard: &Ep) -> Option<Name> {
    let n = root(guard.call()?.0)?;
    let d = x.s.d(*x.s.m(m).d.get(n)?);
    (d.kind == "static" && d.text().contains("durable[")).then_some(n)
}

/// A `persist` or `write_back` names a part of the region under the guard that
/// stands around it, or of what a parameter stands for.
fn persist_scopes(x: &mut Cx, f: &Func) {
    let params: BTreeSet<Name> = f.sig.params.iter().map(|p| p.0).collect();
    fn walk(x: &mut Cx, f: &Func, params: &BTreeSet<Name>, guards: &mut Vec<(Name, Name)>, b: &Body) {
        for s in b {
            for e in s.exprs() {
                e.visit(&mut |e| {
                    let Some((recv, what @ ("persist" | "write_back"), args)) = method_call(e) else { return };
                    let Some(a) = args.first().map(|a| &a.1) else { return };
                    let inner = if let K::Un(_, a) = &a.k { a } else { a };
                    let (part_root, home) = (root(inner), root(recv));
                    let ok = part_root.is_some_and(|r| params.contains(&r))
                        || guards.iter().any(|(st, v)| Some(*v) == part_root && Some(*st) == home);
                    if !ok {
                        x.r.refuse(&f.d, e.l, "crash-unsafe", format!("{} is not part of the guarded region", dotted(inner)));
                    }
                });
            }
            match &s.k {
                Sk::With { guards: gs, b, e, .. } => {
                    let pushed = match (gs.first().and_then(|g| durable(x, f.d.m, &g.1)), gs.first().and_then(|g| g.0)) {
                        (Some(st), Some(v)) => {
                            guards.push((st, v));
                            true
                        }
                        _ => false,
                    };
                    walk(x, f, params, guards, b);
                    if pushed {
                        guards.pop();
                    }
                    if let Some(e) = e {
                        walk(x, f, params, guards, e);
                    }
                }
                Sk::If { a, e, .. } => {
                    walk(x, f, params, guards, a);
                    if let Some(e) = e {
                        walk(x, f, params, guards, e);
                    }
                }
                Sk::Loop(l) => {
                    walk(x, f, params, guards, &l.b);
                    if let Some(e) = &l.e {
                        walk(x, f, params, guards, e);
                    }
                }
                Sk::Match { arms, .. } => {
                    for arm in arms {
                        walk(x, f, params, guards, &arm.b);
                    }
                }
                Sk::Block(b) | Sk::Defer { b, .. } => walk(x, f, params, guards, b),
                Sk::Repeated { b, e, .. } => {
                    walk(x, f, params, guards, b);
                    if let Some((_, e)) = e {
                        walk(x, f, params, guards, e);
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(body) = &f.body {
        walk(x, f, &params, &mut vec![], body);
    }
}

/// A store and the parts of the guarded memory that a crash may still lose.
fn durable_order(x: &mut Cx, f: &Func, whole: Name, b: &Body) {
    let covers = |part: &str, t: &str| {
        t.strip_prefix(part).is_some_and(|r| r.is_empty() || r.starts_with('.') || r.starts_with('['))
    };
    let mut stored: Vec<(String, usize)> = vec![];
    ast::each(b, &mut |s| {
        for e in s.exprs() {
            e.visit(&mut |e| {
                let Some((_, what @ ("write_back" | "persist"), args)) = method_call(e) else { return };
                let Some(a) = args.first().map(|a| &a.1) else { return };
                let part = dotted(if let K::Un(_, a) = &a.k { a } else { a });
                stored.retain(|(t, _)| !covers(&part, t));
                if what == "persist" {
                    for (t, l) in stored.drain(..) {
                        x.r.refuse(&f.d, l, "crash-unsafe", format!("{t} is stored before {part} is durable"));
                    }
                }
            });
        }
        if let Sk::Assign { p, .. } = &s.k {
            if root(p) != Some(whole) {
                stored.push((dotted(p), s.l));
            }
        }
    });
    for (t, l) in stored {
        x.r.refuse(&f.d, l, "crash-unsafe", format!("{t} is never made durable"));
    }
}

/// Of several answers to one question only the last decides.
fn answers(x: &mut Cx, f: &Func) {
    let mut asked: BTreeMap<Name, Option<Name>> = BTreeMap::new();
    let mut last: BTreeMap<Option<Name>, Name> = BTreeMap::new();
    f.each(&mut |s: &S| {
        let mut all = vec![];
        s.exprs().into_iter().for_each(|e| e.visit(&mut |e| all.push(e.clone())));
        match &s.k {
            Sk::If { .. } | Sk::Match { .. } => {
                for n in all.iter().filter_map(|e| e.id()) {
                    let newer = asked.get(n).and_then(|q| last.get(q)).filter(|l| **l != n);
                    if newer.is_some() {
                        x.r.refuse(&f.d, s.l, "answer-stale", n);
                    }
                }
            }
            Sk::Let { b: Bind::Name { n, .. }, v: Some(v), .. } => {
                for e in &all {
                    if let Some((q, "ask", _)) = method_call(e) {
                        asked.insert(n, root(q));
                        break;
                    }
                    if let Some(q) = e.id().and_then(|e| asked.get(e)).filter(|_| dotted(v).contains(".wait")) {
                        last.insert(*q, n);
                        asked.insert(n, *q);
                        break;
                    }
                }
            }
            _ => {}
        }
    });
}
