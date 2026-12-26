//! Functions that take labelled arguments: the body once more, with labels on all that the parameters hold.
use super::super::Func;
use super::body::times;
use super::Cx;
use crate::base::ast::{Ep, Sk, K};
use crate::base::name::Name;
use crate::sem::ty::*;
use crate::sem::{Decl, Sem, Sig};
use std::collections::BTreeSet;
use std::sync::Arc;

pub fn check(x: &mut Cx) {
    let marked = x.all.iter().filter(|f| f.d.has("constant_time") && x.mine(f)).map(|f| f.i);
    let all: BTreeSet<Di> = marked.chain(x.s.constant_time.iter().copied()).collect();
    for i in all {
        let d = x.s.d(i);
        if d.body.is_none() {
            continue;
        }
        let (copy, errors) = labelled_copy(x.s, i, &d);
        for e in errors {
            x.r.refuse_whole(&d, "secret-timing", e);
        }
        let mut found = vec![];
        copy.each(&mut |s| {
            let bad = match &s.k {
                Sk::If { c, when: false, .. } if secret(x.s, c) => "branch",
                Sk::Match { e, .. } if secret(x.s, e) => "branch",
                Sk::Loop(y) if times(y).into_iter().any(|e| secret(x.s, e)) => "loop",
                _ => return,
            };
            found.push((s.l, bad.to_string()));
        });
        copy.each_expr(&mut |e| found.extend(expression(x.s, e, i).map(|t| (e.l, t))));
        for (l, t) in found {
            x.r.refuse(&d, l, "secret-timing", format!("with labelled arguments: {t}"));
        }
    }
}

/// The function with labels on its parameters, and what the checker says about its times.
fn labelled_copy(s: &mut Sem, i: Di, d: &Decl) -> (Func, Vec<String>) {
    let sig = s.signature(i);
    let label = |t: &T| labelled(s, t);
    let result = if sig.result.is_unit() || sig.result.is_never() { sig.result.clone() } else { label(&sig.result) };
    let params = sig.params.iter().map(|(n, t)| (*n, label(t))).collect();
    let sig = Arc::new(Sig { params, result, error: sig.error.clone() });
    let copy = s.add_decl(Decl { clauses: vec![], ..d.clone() });
    s.k(copy).sig = Some(sig);
    let before = s.errs.len();
    let f = Func::of(s, copy);
    let new = s.errs.split_off(before);
    (f, new.into_iter().filter(|e| e.name == "secret-timing").map(|e| e.to_string()).collect())
}

fn labelled(s: &Sem, t: &T) -> T {
    match t {
        T::Ref(..) | T::Slice(_) | T::Array(..) | T::Tuple(_) => t.map(&mut |t| labelled(s, t)),
        T::Gen(_) | T::N("bool" | "vec" | "mask", ..) => s.core_t("secret", vec![t.clone(), constant(".secret")]),
        T::N(n, ..) if is_int(n) => s.core_t("secret", vec![t.clone(), constant(".secret")]),
        _ => t.clone(),
    }
}

fn secret(s: &Sem, e: &Ep) -> bool {
    s.i(e).ty.deref().n() == "secret"
}

/// Functions of the library whose time does not depend on what they are given.
fn is_steady(s: &Sem, g: Di) -> bool {
    let d = s.d(g);
    let module = s.mod_name(&d);
    let word: [Name; 9] = ["select", "wrap", "bits_as", "min", "max", "copy", "fill", "copy_from", "replace"];
    let library = matches!(module, "gabbro.bits" | "gabbro.cipher" | "gabbro.simd") || word.contains(&d.name);
    crate::sem::is_std(module) && library || d.has("constant_time") || s.constant_time.contains(&g)
}

fn expression(s: &Sem, e: &Ep, own: Di) -> Option<String> {
    let bad = match &e.k {
        K::Idx(_, i) if !i.is_range() && secret(s, i) => "index",
        K::Bin("+?" | "-?" | "*?", a, b) if secret(s, a) || secret(s, b) => "failure or division",
        K::Bin("/" | "%", _, b) if secret(s, b) => "failure or division",
        K::Call(_, args) if args.iter().any(|a| secret(s, &a.1)) => {
            let info = s.i(e);
            if let Some(g) = info.func.filter(|g| *g != own && !is_steady(s, *g)) {
                let labels = |q: &Arc<Sig>| q.params.iter().any(|p| p.1.to_string().contains("secret"));
                if !s.known(g).sig.as_ref().is_some_and(labels) {
                    return Some(format!("{} is not marked @constant_time", s.d(g).name));
                }
            }
            if info.error.is_nil() {
                return None;
            }
            "failure"
        }
        _ => return None,
    };
    Some(bad.into())
}
