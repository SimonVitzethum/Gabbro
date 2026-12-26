//! Every clause of a signature of the library can be met: `requires` by some arguments, `ensures` by some result for every argument that satisfies `requires`.
use crate::vc::fast::{HashMap, HashSet};
use super::{convert, prog::*, solve::*, step::CLAUSE_STEPS, term::*, value::*, run::*, walk::*};
use crate::pass::Report;
use crate::sem::{Refusal, Sem};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    rc::Rc,
};
pub fn run(s: &Sem) -> Report {
    let p = &std::sync::Arc::new(convert::program(&mut s.clone()));
    let o = &Rc::new(Opt { limit: CLAUSE_STEPS, verbose: false, join: true, templates: std::sync::Arc::new(Templates::new()) });
    let mut report = Report::new("sat");
    let mut tot: BTreeMap<String, usize> = BTreeMap::new();
    for (d, x) in p.decls_all().iter().enumerate() {
        // A function with a body keeps its clauses by that body.
        if x.body.is_some() || !p.m(x.m).std || x.sig.is_none() || !x.cl.iter().any(|c| c.0.starts_with("ensures") || &*c.0 == "requires") {
            continue;
        }
        let mut v = Vc::new(p.clone(), d, o.clone(), Rc::new(RefCell::default()));
        let mut say = |k: String, wrong: bool| {
            if wrong {
                let text = format!("{}: {k}", p.full(d));
                let file = crate::base::name::name(&x.at.0);
                let site = crate::mutate::site_for_vc("clause-unmet");
                if !crate::mutate::is_muted(site) { report.refusals.push(Refusal { file, line: x.at.1 as usize, name: "clause-unmet", text, site }); }
            }
            *tot.entry(k).or_default() += 1;
        };
        if let Err(z) = one(&mut v, d, &mut say) {
            say(format!("unmodelled {}", z.chars().take(60).collect::<String>()), false);
        }
    }
    report.summary = tot.iter().map(|(k, n)| format!("{n} {k}")).collect::<Vec<_>>().join(", ");
    report
}
fn one(v: &mut Vc, d: usize, say: &mut dyn FnMut(String, bool)) -> R<()> {
    let p = v.p.clone();
    let x = p.d(d);
    let sg = x.sig.clone().ok_or("signature")?;
    let mut st = St::new(x.m);
    let cx = st.cx.clone();
    let a: Vec<Val> = sg.0.iter().map(|q| v.fresh(&Some(q.1.clone()), &cx)).collect();
    let b: Bind = HashMap::default();
    let mut s2 = v.callst(d, &a, &b, &st);
    let mut old = s2.clone();
    old.old = None;
    s2.old = None;
    for q in v.clauses(d, "requires") {
        let g = v.truth(&q, &mut s2)?;
        st.pc.push(g);
    }
    let r = v.prove(&st, tru(false));
    say(format!("requires {}", if r == Ans::Proved { "never true" } else { "can be true" }), r == Ans::Proved);
    if r == Ans::Proved {
        return Ok(());
    }
    s2.old = Some(Rc::new(old));
    let k0 = number();
    let base: HashSet<T> = v.so.facts.iter().copied().collect();
    for (i, q) in sg.0.iter().enumerate() {
        if is_mut(&q.1) {
            let n = v.mutate(d, i, &a[i], &None, &mut st, &q.1)?;
            s2.env.insert(q.0.clone(), n);
        }
    }
    s2.res = Some(v.fresh(&Some(sg.1.clone()), &cx));
    s2.err = sg.2.as_ref().map(|t| v.fresh(&Some(t.clone()), &cx));
    for kind in ["ensures", "ensures else"] {
        let mut g = vec![];
        for q in v.clauses(d, kind) {
            g.push(v.truth(&q, &mut s2)?);
        }
        if g.is_empty() {
            continue;
        }
        let g = and(g);
        let mut s = st.clone();
        s.pc.push(g);
        let r = v.prove(&s, tru(false));
        say(format!("{kind} {} by some values", if r == Ans::Proved { "never met" } else { "met" }), r == Ans::Proved);
        if sg.2.is_some() && kind == "ensures" {
            say("ensures of an operation that may fail".into(), false);
            continue;
        }
        if v.clauses(d, kind).iter().any(|q| txt(q).contains(&format!("{}(", x.name))) {
            say("ensures about the function itself".into(), false);
            continue;
        }
        // no choice of the results satisfies it
        let late = |t: &T| matches!(&node(*t).op, Op::Const(c) if c.rsplit_once('!').and_then(|z| z.1.chars().take_while(|q| q.is_ascii_digit()).collect::<String>().parse::<u32>().ok()).map_or(false, |n| n > k0));
        let has = |f: T| {
            let mut u = vec![];
            unknowns(f, &mut HashSet::default(), &mut u);
            u.into_iter().filter(|t| late(t)).collect::<Vec<T>>()
        };
        let own: Vec<T> = v.so.facts.iter().copied().filter(|f| !base.contains(f) && !has(*f).is_empty()).collect();
        let mut all = own.clone();
        all.push(g);
        let all = and(all);
        let mut names = has(all);
        names.sort();
        names.dedup();
        if contents(all, k0) || names.is_empty() || names.iter().any(|t| sort(*t) == Sort::V) || own.iter().any(|f| node(*f).quant) {
            say(format!("{kind} about handles only"), false);
            continue;
        }
        let mut m = HashMap::default();
        let mut qs = vec![];
        for t in names {
            let q = bound(sort(t));
            m.insert(t, q);
            qs.push(q);
        }
        let no = forall(qs, not(replace(all, &mut m)));
        let mut so = Solver::new(CLAUSE_STEPS, super::step::CLAUSE_SIZE);
        so.sums = v.so.sums.clone();
        for f in v.so.facts.iter().filter(|f| !own.contains(f)) {
            so.fact(*f);
        }
        let mut pc = st.pc.clone();
        pc.push(no);
        let r = so.sat(&pc);
        // An ensures over the ends of a type parameter speaks of a width the search does not know:
        // a breaking assignment there is no assignment of a type, so it stays open here.
        let mut us = vec![];
        unknowns(all, &mut HashSet::default(), &mut us);
        let symbolic = us.iter().any(|t| matches!(&node(*t).op, Op::Const(c) if c.starts_with("bits.")));
        say(
            format!(
                "{kind} for all arguments: {}",
                match r {
                    Ans::Proved => "met",
                    Ans::Refuted if !symbolic => "NOT met",
                    _ => "open",
                }
            ),
            r == Ans::Refuted && !symbolic,
        );
    }
    Ok(())
}

/// Does it speak of the elements of a value made after `k0`? They are a function here, which no quantifier binds.
fn contents(t: T, k0: u32) -> bool {
    let n = node(t);
    matches!(&n.op, Op::App(c) if c.split('!').skip(1).any(|z| {
        z.chars().take_while(|q| q.is_ascii_digit()).collect::<String>().parse::<u32>().is_ok_and(|n| n > k0)
    })) || n.a.iter().any(|t| contents(*t, k0))
}
