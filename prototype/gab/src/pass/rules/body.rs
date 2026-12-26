//! Statements and expressions that no body may hold: secret values that steer time, places that are none.
use super::Cx;
use crate::base::ast::{self, Ep, Loop, Sk, K, S};
use crate::base::name::Name;
use crate::base::tree::{Node, X};
use crate::sem::ty::T;
use crate::sem::Sem;
use std::collections::BTreeSet;

pub fn check(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let mut found: Vec<(usize, Name, String)> = vec![];
        let mut locals: BTreeSet<Name> = f.sig.params.iter().map(|p| p.0).collect();
        f.each(&mut |s| {
            if let Sk::Let { b: ast::Bind::Name { n, .. }, .. } = &s.k {
                locals.insert(n);
            }
        });
        constants(&f.d.node, &locals, &mut found);
        f.each(&mut |s| statement(x.s, s, &locals, &mut found));
        f.each_expr(&mut |e| expression(x.s, e, &mut found));
        waits_in_reader(x, &f, &mut found);
        for (l, n, t) in found {
            x.r.refuse(&f.d, l, n, t);
        }
    }
}

type Found = Vec<(usize, Name, String)>;

/// Lengths and ranges in types name no variable.
fn constants(n: &Node, locals: &BTreeSet<Name>, found: &mut Found) {
    let length = n.n == "type" && n.c[0].is(&["["]) && n.c.get(1).is_some_and(|c| c.is_node("expr"));
    if length || n.n == "type" && n.c.iter().any(|c| c.is_node("range")) {
        n.all(&["expr", "range"]).for_each(|y| free_names(y, &mut "", locals, found));
    }
    n.c.iter().filter_map(X::node).for_each(|c| constants(c, locals, found));
}

fn free_names(n: &Node, before: &mut Name, locals: &BTreeSet<Name>, found: &mut Found) {
    for c in &n.c {
        match c {
            X::N(c) => free_names(c, before, locals, found),
            X::T(t) => {
                if t.t == "IDENT" && *before != "." && locals.contains(t.s) {
                    found.push((t.l, "not-constant", t.s.into()));
                }
                *before = t.t;
            }
        }
    }
}

pub fn is_secret(s: &Sem, e: &Ep) -> bool {
    s.i(e).ty.n() == "secret"
}

/// The values that say how often a loop runs.
pub fn times(x: &Loop) -> Vec<&Ep> {
    let mut all: Vec<&Ep> = x.clauses.iter().filter(|c| c.0 == "bounded").map(|c| &c.1).collect();
    all.extend(&x.c);
    if let Some(K::Rng(_, a, b)) = x.src.as_ref().map(|s| &s.k) {
        all.extend([a, b]);
    }
    all
}

/// Every exit out of the block itself: `return`, `?`, and a jump to a loop outside. `inside` has the loops within, each with
/// its label and whether a `break` of it stays inside.
fn leaves(b: &[std::sync::Arc<S>], inside: &mut Vec<(Option<Name>, bool)>, bad: &mut dyn FnMut(usize, &str)) {
    for y in b {
        match &y.k {
            Sk::Return { .. } => bad(y.l, "return"),
            Sk::Jump { word, label } => {
                let target = inside.iter().rev().find(|x| label.is_none() || x.0 == *label);
                if !target.is_some_and(|x| x.1 || **word == *"continue") {
                    bad(y.l, word);
                }
            }
            _ => {}
        }
        for e in y.exprs() {
            e.visit(&mut |x| {
                if matches!(x.k, K::Try(_)) {
                    bad(x.l, "?");
                }
            });
        }
        if let Sk::Loop(z) = &y.k {
            inside.push((z.label, true));
            leaves(&z.b, inside, bad);
            inside.pop();
            z.e.iter().for_each(|e| leaves(e, inside, bad));
        } else {
            y.bodies().into_iter().for_each(|b| leaves(b, inside, bad));
        }
    }
}

fn statement(s: &Sem, x: &S, locals: &BTreeSet<Name>, found: &mut Found) {
    let mut bad = |l: usize, n: Name, t: &str| found.push((l, n, t.to_string()));
    match &x.k {
        Sk::Defer { b, .. } => leaves(b, &mut vec![], &mut |l, t| bad(l, "exit-impossible", t)),
        Sk::Loop(y) if y.on.is_some() => {
            // `continue` ends the pass alone; `break` leaves the loop.
            leaves(&y.b, &mut vec![(y.label, false)], &mut |l, t| bad(l, "exit-impossible", t));
        }
        Sk::Assign { p, .. } => {
            let place = matches!(p.k, K::Id(_) | K::Fld(..) | K::Idx(..) | K::Idxn(..) | K::Un("*", _));
            if !place {
                bad(x.l, "not-a-place", "the left side is no place");
            }
        }
        Sk::If { c, when: true, .. } => c.visit(&mut |y| {
            if let Some(n) = y.id().filter(|n| locals.contains(n)) {
                bad(x.l, "not-constant", n);
            }
        }),
        Sk::If { c, .. } if is_secret(s, c) => bad(x.l, "secret-timing", "branch"),
        Sk::Match { e, .. } if is_secret(s, e) => bad(x.l, "secret-timing", "match"),
        Sk::Loop(y) if times(y).into_iter().any(|e| is_secret(s, e)) => bad(x.l, "secret-timing", "loop"),
        Sk::Let { v: Some(v), .. } if matches!(v.k, K::Id(_) | K::Fld(..)) => {
            let t = &s.i(v).ty;
            if super::decl::is_large(s, t) {
                bad(x.l, "large-copy", &t.to_string());
            }
        }
        _ => {}
    }
}

fn expression(s: &Sem, x: &Ep, found: &mut Found) {
    let mut bad = |n: Name, t: &str| found.push((x.l, n, t.to_string()));
    match &x.k {
        K::Un(o @ ("&mut" | "&out"), a) if matches!(a.k, K::Lit(..) | K::Bin(..)) => bad("not-a-place", o),
        K::Idx(_, i) if !i.is_range() && is_secret(s, i) => bad("secret-timing", "index"),
        K::Bin(o, a, b) if is_secret(s, a) || is_secret(s, b) => match *o {
            "+?" | "-?" | "*?" => bad("secret-timing", "failure"),
            "/" | "%" => bad("secret-timing", "division"),
            _ => {}
        },
        K::Call(_, args) => {
            let info = s.i(x);
            if !info.error.is_nil() && args.iter().any(|a| is_secret(s, &a.1)) && fails_by_secret(s, info.func) {
                bad("secret-timing", "failure");
            }
            let Some(g) = info.func.map(|g| s.d(g)).filter(|g| g.owner == Some("atomic")) else { return };
            // An owner lies in one place: it is exchanged and never read or written over.
            let of = info.receiver.as_ref().map(|r| s.i(r).ty.deref().arg(0).clone());
            if of.is_some_and(|t| s.movable_only(&t)) {
                if g.name != "swap" {
                    bad("type-mismatch", &format!("{} of an atomic that owns", g.name));
                } else if !args.iter().any(|a| matches!(a.1.k, K::Dot("acquire_release" | "sequential"))) {
                    bad("order-invalid", "an owner that is exchanged without `.acquire_release`");
                }
                return;
            }
            for (_, a) in args {
                let wrong = match (g.name, &a.k) {
                    ("load", K::Dot(n)) => matches!(*n, "release" | "acq_rel"),
                    ("store", K::Dot(n)) => matches!(*n, "acquire" | "acq_rel"),
                    _ => false,
                };
                if wrong {
                    bad("order-invalid", &format!("{} with {}", g.name, a.kind()));
                }
            }
        }
        _ => {}
    }
}

/// Can the function fail by what a secret argument holds? One that is not made for secrets is refused elsewhere.
fn fails_by_secret(s: &Sem, g: Option<crate::sem::ty::Di>) -> bool {
    let Some(g) = g else { return true };
    let d = s.d(g);
    let labels = |t: &T| t.to_string().contains("secret");
    let made = d.has("constant_time") || s.constant_time.contains(&g);
    let takes = s.known(g).sig.as_ref().is_some_and(|q| q.params.iter().any(|p| labels(&p.1)));
    d.owner != Some("reveal") && (made || takes)
}

fn waits_in_reader(x: &mut Cx, f: &super::super::Func, found: &mut Found) {
    let mut calls = vec![];
    f.each(&mut |y| {
        let Sk::With { guards, b, .. } = &y.k else { return };
        let reader = |g: &Ep| {
            let i = x.s.i(g);
            let of = i.func.map(|g| x.s.d(g));
            i.ty.deref().n() == "section" && of.is_some_and(|d| x.s.mod_name(&d) == "gabbro.readers")
        };
        if guards.iter().any(|g| reader(&g.1)) {
            ast::each_expr(b, &mut |e| calls.extend(e.call().and(x.s.i(e).func).map(|g| (e.l, g))));
        }
    });
    for (l, g) in calls {
        if x.uses(g).contains("wait") {
            found.push((l, "wait-misplaced", x.s.d(g).name.into()));
        }
    }
}
