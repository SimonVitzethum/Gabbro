//! Ways through a body: variables written before they are read, `&out` written on every way, recursion that ends,
//! loops that go on.
use super::super::Func;
use super::ways::Ways;
use super::Cx;
use crate::base::ast::{self, Body, Ep, Sk, K};
use crate::base::name::Name;
use crate::sem::ty::Di;
use crate::sem::Sem;
use std::collections::{BTreeMap, BTreeSet};

pub fn check(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) || f.body.is_none() {
            continue;
        }
        super::written::check(x, &f);
        recursion(x, &f);
        progress(x, &f);
    }
}

/// Is no way of running code leading to `i`? Then what only clauses name
/// takes no stack and its measure needs no limit.
pub fn clause_only(x: &mut Cx, i: Di) -> bool {
    fn code(x: &mut Cx, i: Di) -> bool {
        let d = x.s.d(i);
        (d.public || d.on.is_some())
            && x.s.signature(i).result != crate::sem::ty::T::Int
            && !super::decl::without_code(x, i)
    }
    let mut seen: BTreeSet<Di> = BTreeSet::new();
    let mut open: Vec<Di> = (0..x.s.decls.len() as u32).map(Di).filter(|i| x.s.d(*i).kind == "fn" && code(x, *i)).collect();
    while let Some(g) = open.pop() {
        if !seen.insert(g) {
            continue;
        }
        open.extend(x.ways.to.get(&g).into_iter().flatten().copied());
    }
    !seen.contains(&i)
}

fn recursion(x: &mut Cx, f: &Func) {
    if !x.ways.recursive(f.i) {
        return;
    }
    let round = x.ways.beside(f.i);
    if f.d.has("tail") {
        let mut left = None;
        f.each(&mut |s| {
            let back = |e: &Ep| e.call().is_some() && x.s.i(e).func.is_some_and(|g| round.contains(&g));
            let whole = |e: &Ep| match &e.k {
                K::Try(e) => back(e),
                _ => back(e),
            };
            let jump = matches!(&s.k, Sk::Return { v: Some(v), .. } if whole(v));
            for e in s.exprs() {
                let inner = |e: &Ep| e.parts().into_iter().any(|p| p.any(&mut |e| back(e)));
                let below = match &e.k {
                    K::Try(c) if jump => inner(c),
                    _ if jump => inner(e),
                    _ => e.any(&mut |e| back(e)),
                };
                if below && left.is_none() {
                    left = Some(e.l);
                }
            }
        });
        if let Some(l) = left {
            x.r.refuse(&f.d, l, "attribute-impossible", "work is left after the call");
        }
    }
    let written = |i: &Di| {
        let own = x.s.d(*i).clauses.iter().any(|c| c.0 == "decreases");
        own || !super::ways::stated(x.s, *i, "decreases").is_empty()
    };
    let falling = x.ways.falling(x.s, f.i);
    if falling.is_none() {
        let mut open: Vec<String> = round.iter().filter(|i| !written(i)).map(|i| Ways::title(x.s, *i)).collect();
        open.sort();
        open.dedup();
        if open.len() > 4 {
            let more = format!("{} more", open.len() - 3);
            open.truncate(3);
            open.push(more);
        }
        if let Some(l) = x.ways.hidden(f.i) {
            let text = format!("a way round through a function that is handed over or that `for` calls: {}", x.ways.way(x.s, f.i));
            x.r.refuse(&f.d, l, "no-measure", text);
            return;
        }
        if open.is_empty() {
            // Each has its own; whether they fall is decided with the clauses.
        } else {
            // One circle is one finding: at its first function without a measure, or at its first function where only
            // a type or an interface lacks one.
            let body = |i: &&Di| x.s.known(**i).body.is_some();
            let place = |i: &&Di| (x.s.d(**i).at.0, x.s.d(**i).at.1, x.s.d(**i).at.2);
            let first = round.iter().filter(body).filter(|i| !written(i)).min_by_key(place);
            let first = first.or_else(|| round.iter().filter(body).min_by_key(place));
            if first == Some(&f.i) {
                let text = match round.len() {
                    1 => "it calls itself".to_string(),
                    _ => format!("a way round without a measure in {}: {}", open.join(", "), x.ways.way(x.s, f.i)),
                };
                x.r.refuse_whole(&f.d, "no-measure", text);
            }
            return;
        }
    }
    // each call that is not a jump takes a frame, so the measure has a limit that the entry can add up
    // One that only clauses name takes no stack: no way leads to it from a
    // public function or an entry over calls of running code (a helper that
    // only clauses name is no way there), so a result for clauses alone is
    // exempt there, and nowhere else.
    let from = |all: &BTreeMap<Di, BTreeSet<Di>>| all.iter().any(|(g, to)| to.contains(&f.i) && !round.contains(g));
    let codeless = (x.s.signature(f.i).result == crate::sem::ty::T::Int || super::decl::without_code(x, f.i))
        && (super::limits::stack_plant() == 6 || clause_only(x, f.i));
    let runs = f.d.public || from(&x.ways.to) || !from(&x.calls);
    if runs && !f.d.has("tail") && !codeless && super::ways::deepest_round(x, f).is_none() {
        x.r.refuse_whole(&f.d, "stack-too-small", "its measure has no limit, so neither has its stack");
    }
}

/// A loop without a bound waits, leaves or does something that others see.
fn progress(x: &mut Cx, f: &Func) {
    let mut endless = vec![];
    f.each(&mut |s| {
        if let Sk::Loop(y) = &s.k {
            if y.kind == "loop" && !y.clauses.iter().any(|c| c.0 == "bounded") {
                let (moves, calls) = inside(x.s, &y.b);
                if !moves {
                    endless.push((s.l, calls));
                }
            }
        }
    });
    for (l, calls) in endless {
        const SEEN: [&str; 7] = ["wait", "ask", "clock", "switch", "lock", "join", "send"];
        if !calls.into_iter().any(|g| x.uses(g).iter().any(|u| SEEN.contains(u))) {
            x.r.refuse(&f.d, l, "loop-without-progress", "nothing in it waits, leaves or is seen outside");
        }
    }
}

/// Does the body go on by its form, and the functions it calls otherwise.
fn inside(s: &Sem, b: &Body) -> (bool, Vec<Di>) {
    let (mut moves, mut calls) = (false, vec![]);
    ast::each(b, &mut |y| {
        moves |= matches!(y.k, Sk::Return { .. } | Sk::Jump { word: "break", .. } | Sk::With { .. });
    });
    ast::each_expr(b, &mut |e| {
        if e.call().is_none() {
            return;
        }
        let info = s.i(e);
        match info.func {
            None => moves = true,
            Some(g) => {
                let d = s.d(g);
                let never = info.never || s.known(g).sig.as_ref().is_some_and(|q| q.result.is_never());
                moves |= never || d.owner == Some("atomic") || d.name.starts_with("wait");
                calls.push(g);
            }
        }
    });
    (moves, calls)
}
