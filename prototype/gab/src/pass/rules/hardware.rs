//! Facts of a board outside its description, registers of a question, unconfined devices, widths, shares.
use super::super::{dotted, method_call, Func};
use super::Cx;
use crate::base::ast::K;
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::ty::*;
use crate::sem::{Decl, Sem};
use std::collections::BTreeSet;
use std::sync::Arc;

pub fn check(x: &mut Cx) {
    for m in x.programs.clone() {
        let all: Vec<(Di, Arc<Decl>)> = x.s.m(m).all().into_iter().map(|i| (i, x.s.d(i))).collect();
        let declared: Vec<&Arc<Decl>> = all.iter().map(|d| &d.1).filter(|d| d.kind == "declare").collect();
        board_facts(x, m, &declared);
        shares(x, &declared);
        ready_within_memory(x, &declared);
        size_names(x, &all);
        for (i, d) in &all {
            atomic_widths(x, *i, d);
            if d.kind == "declare" {
                pipeline(x, d);
                quiet_reads(x, d);
            }
        }
        registers(x, m, &declared);
    }
}

fn board_facts(x: &mut Cx, m: Mi, declared: &[&Arc<Decl>]) {
    let mut files = x.s.m(m).sources.iter().map(|i| x.s.srcs[*i].file);
    if files.any(|f| f.starts_with("platform")) || declared.iter().any(|d| d.text().contains(":platform(")) {
        return;
    }
    for d in declared {
        let t = d.text();
        let fact = [r":device\[.*\]\([^)]*(window|ports):", r":interrupt\([^)]*number:", r":accelerator\([^)]*window:"];
        if fact.iter().any(|p| rx(p).is(&t)) {
            x.r.refuse_whole(d, "platform-fact-outside", "a fact of the board stands in its description");
        }
    }
}

/// `ready` of a domain is part of its `memory`: more ready bytes than the
/// domain may hold cannot be given before the entry begins.
fn ready_within_memory(x: &mut Cx, declared: &[&Arc<Decl>]) {
    for d in declared {
        let text = d.text();
        if !(text.contains(": domain(") || text.contains(":domain(")) {
            continue;
        }
        let Some(node) = d.node.one("arguments") else { continue };
        let mut memory: Option<i128> = None;
        let mut ready: Option<i128> = None;
        for (n, e) in crate::base::ast::args(&node) {
            if n == Some(name("memory")) {
                memory = x.s.const_value(&e, d.m, 0);
            } else if n == Some(name("ready")) {
                ready = x.s.const_value(&e, d.m, 0);
            }
        }
        if let (Some(mem), Some(rdy)) = (memory, ready) {
            if rdy > mem {
                x.r.refuse_whole(d, "budget-exceeded", format!("ready of {rdy} over memory of {mem}"));
            }
        }
    }
}

/// `KiB`, `MiB`, `GiB` and `TiB` are constants of the core, known
/// everywhere; a program does not give these names itself.
fn size_names(x: &mut Cx, all: &[(Di, Arc<Decl>)]) {
    for (_, d) in all {
        if x.s.m(d.m).name.to_string().starts_with("gabbro") {
            continue;
        }
        if [name("KiB"), name("MiB"), name("GiB"), name("TiB")].contains(&d.name) {
            x.r.refuse_whole(d, "name-twice", format!("{}", d.name));
        }
    }
}

fn shares(x: &mut Cx, declared: &[&Arc<Decl>]) {
    let share = |d: &Decl| {
        let t = d.text();
        rx(r":domain\(.*share:(\d+)").cap(&t).map_or(0, |c| c.g(1).parse::<u64>().unwrap())
    };
    let all: u64 = declared.iter().map(|d| share(d)).sum();
    if let Some(d) = declared.iter().find(|d| all > 100 && share(d) > 0) {
        x.r.refuse_whole(d, "budget-exceeded", format!("shares of {all}"));
    }
}

fn atomic_widths(x: &mut Cx, i: Di, d: &Decl) {
    let fields = match d.kind {
        "static" => vec![(d.name, x.s.typ(d.node.the("type"), d.m, &d.gen_names(), None))],
        "record" | "layout" => x.s.fields(i).to_vec(),
        _ => return,
    };
    let double = x.s.m(d.m).text.contains(".atomic_double");
    for (n, t) in &fields {
        if let Some(t) = wide_atomic(x.s, t, double) {
            x.r.refuse_whole(d, "atomic-width", format!("{n}: {t}"));
        }
    }
}

/// An atomic of more than 8 bytes, or of 16 where the program asks for that.
fn wide_atomic(s: &mut Sem, t: &T, double: bool) -> Option<T> {
    if t.n() == "atomic" && s.size(t.arg(0)).unwrap_or(0) > if double { 16 } else { 8 } {
        return Some(t.clone());
    }
    match t {
        T::N(_, a, ..) => a.iter().find_map(|t| wide_atomic(s, t, double)),
        T::Array(_, t) | T::Slice(t) => wide_atomic(s, t, double),
        _ => None,
    }
}

/// What the vertex stage gives is what the fragment stage takes.
fn pipeline(x: &mut Cx, d: &Decl) {
    let t = d.text();
    if !t.contains("pipeline(") {
        return;
    }
    let stages: Vec<Di> = {
        let names = rx(r"(?:vertex|fragment):(\w+)").all(&t);
        names.iter().filter_map(|c| x.s.find_d(d.m, c.g(1))).collect()
    };
    let [first, second] = stages[..] else { return };
    let (given, taken) = (x.s.signature(first).result.clone(), x.s.signature(second).params.first().cloned());
    let taken = taken.map_or("nothing".into(), |t| t.1.to_string());
    if given.to_string() != taken {
        x.r.refuse_whole(d, "kernel-mismatch", format!("{given} against {taken}"));
    }
    // The vertex stage gives one clip position, beside what it interpolates.
    let placed = given.decl().is_some_and(|g| x.s.fields(g).iter().any(|(_, t)| t.n() == "clip_position"));
    if !placed {
        x.r.refuse_whole(d, "kernel-mismatch", format!("{given} has no clip_position"));
    }
}

/// A machine with devices, drivers or parties promises that only accesses of the program reach device memory.
fn quiet_reads(x: &mut Cx, d: &Decl) {
    let t = d.text();
    let machine = t.contains(":platform(") && !hosted(x, d, 8);
    let module = x.s.m(d.m).text.clone();
    let others = ["device[", "driver[", ": party", "accelerator("].iter().any(|w| module.contains(w)) || t.contains("buses:");
    if machine && others && !t.contains(".device_reads_quiet") {
        x.r.refuse_whole(d, "capability-missing", ".device_reads_quiet, which a machine with devices promises");
    }
}

/// Does a system stand below the program? Said here or by the description that this one is like.
fn hosted(x: &mut Cx, d: &Decl, deep: usize) -> bool {
    let t = d.text();
    let like = rx(r"[(,]like:(\w+)").cap(&t).and_then(|c| match x.s.find(d.m, c.g(1)) {
        Some(crate::sem::Named::D(i)) => Some(i),
        Some(crate::sem::Named::M(m)) => x.s.m(m).d.get(c.g(1)).copied(),
        None => None,
    });
    t.contains("boot:.hosted") || deep > 0 && like.is_some_and(|i| {
            let below = x.s.d(i).clone();
            hosted(x, &below, deep - 1)
        })
}

fn registers(x: &mut Cx, m: Mi, declared: &[&Arc<Decl>]) {
    let mut managed: BTreeSet<String> = BTreeSet::new();
    for d in declared {
        let t = d.text();
        if let Some(c) = rx(r":question\[.*\(.*?start:\.(\w+).*to([\w.]+);").cap(&t) {
            managed.insert(format!("{}.{}", c.g(2), c.g(1)));
        }
    }
    let confined = x.s.m(m).text.contains(".enable_transfers(");
    let in_memory: BTreeSet<Name> =
        declared.iter().filter(|d| d.text().contains("in_memory:true")).map(|d| d.name).collect();
    let fs: Vec<&Func> = x.all.iter().filter(|f| f.d.m == m).collect();
    for f in fs {
        if !x.mine(f) {
            continue;
        }
        let tests = f.on().is_some_and(|o| o.0 == "test");
        f.each_expr(&mut |e| {
            // A device in plain memory and its other side belong to tests.
            if let Some((r, "show" | "seen", _)) = method_call(e).filter(|c| x.s.i(c.0).ty.deref().n() == "register") {
                let root = name(dotted(r).split('.').next().unwrap());
                if !tests || !in_memory.contains(&root) {
                    x.r.refuse(&f.d, e.l, "register-access", dotted(r));
                }
            }
            if let K::Id(n) = e.k {
                if !tests && in_memory.contains(&n) {
                    x.r.refuse(&f.d, e.l, "register-access", format!("{n} is for tests"));
                }
            }
            if let Some((r, "start", _)) = method_call(e) {
                if managed.contains(&dotted(r)) {
                    x.r.refuse(&f.d, e.l, "register-access", dotted(r));
                }
            }
            if let K::Lend(what, to, use_) = &e.k {
                let held: T = x.s.i(what).ty.clone();
                let outside = matches!(use_.k, K::Dot("watched"));
                let t = held.deref();
                if outside && (x.s.atomic_inside(t) || t.args().iter().any(|t| x.s.atomic_inside(t))) {
                    x.r.refuse(&f.d, e.l, "memory-kind", format!("{held} holds an atomic"));
                }
                let t: &T = x.s.i(to).ty.deref();
                let device: (Name, Name) = (t.n(), t.arg(0).n());
                if device == ("own", "device") && !confined {
                    x.r.refuse(&f.d, e.l, "device-unconfined", dotted(to));
                }
            }
        });
    }
}
