//! Loops that halve their measure or double a variable of their condition (section 22.8): the pass gets an `assert`
//! at its end and before each `continue`, and the conditions decide it.
use super::functions;
use crate::base::ast::{each, Sk, K};
use crate::base::name::Name;
use crate::base::tree::{Node, Np, X};
use crate::sem::ty::Di;
use crate::sem::{Decl, Sem};
use std::collections::BTreeSet;
use std::sync::Arc;

/// The numbers of the loops.
#[derive(Default)]
pub struct Halving {
    pub halved: BTreeSet<u32>,
    /// Loops whose measure `b - v` may have a `v` below 0, so it can be more than `b`.
    pub below: BTreeSet<u32>,
}

struct Candidate {
    of: u32,
    changed: Di,
    /// The question is whether what is subtracted is a number from 0 on.
    sign: bool,
}

/// The loops of functions with `costs` that take at most as many passes as a number has bits, and with `sign_only` in
/// all functions only the question whether a variable can be below 0.
pub fn find(s: &mut Sem, sign_only: bool) -> Halving {
    let mut all = vec![];
    for i in functions(s) {
        let d = s.d(i);
        let Some(body) = s.known(i).body.clone().filter(|_| sign_only || d.costs.is_some()) else { continue };
        each(&body, &mut |x| {
            if let Sk::Loop(y) = &x.k {
                if y.kind != "for" && !y.clauses.iter().any(|c| c.0 == "bounded") {
                    all.push((x.id, x.l, d.clone()));
                }
            }
        });
    }
    let (mut asked, mut below) = (vec![], BTreeSet::new());
    // The loops of one body by their line, walked once per function instead of
    // once per loop in it.
    let mut loops_of: std::collections::HashMap<usize, Np> = std::collections::HashMap::new();
    let mut loops_for: Option<*const Decl> = None;
    for (of, l, d) in all {
        if !std::ptr::eq(loops_for.unwrap_or(std::ptr::null()), &*d) {
            loops_of = loops_by_line(d.body.as_ref().unwrap());
            loops_for = Some(&*d);
        }
        let Some(node) = loops_of.get(&l).cloned() else { continue };
        for (measure, claim) in if sign_only { vec![] } else { claims(&node) } {
            if let Some(changed) = with_claim(s, &d, &node, &measure, &claim) {
                asked.push(Candidate { of, changed, sign: false });
            }
        }
        for v in subtracted(&node) {
            match with_claim(s, &d, &node, &v, "before_ >= 0") {
                Some(changed) => asked.push(Candidate { of, changed, sign: true }),
                None => _ = below.insert(of),
            }
        }
    }
    if std::env::var_os("GAB_HOLD_DEBUG").is_some() {
        CLAIM_STATS.with(|c| {
            let (n, a, b, d) = c.get();
            eprintln!("hold-debug claims {n} asked {} parse {a:.2}s rebuild {b:.2}s effects {d:.2}s", asked.len());
        });
    }
    let ids: Vec<Di> = asked.iter().map(|c| c.changed).collect();
    let proved = crate::vc::proved(s, &ids, |kind, what| kind == "assert" && what.contains("before_"));
    let of = |sign: bool, holds: bool| {
        let these = asked.iter().filter(|c| c.sign == sign && proved.contains(&c.changed) == holds);
        these.map(|c| c.of).collect::<BTreeSet<u32>>()
    };
    below.extend(of(true, false));
    Halving { halved: of(false, true), below }
}

/// What the measure of the loop subtracts, `v` in `b - v` or in the condition `v < b`, as text.
fn subtracted(n: &Np) -> Vec<String> {
    let clause = n.all(&["bounded", "invariant", "decreases"]).find(|c| c.c[0].is(&["decreases"]));
    let measured = clause.and_then(|c| Some(c.c[1].node()?.spaced()));
    let Some(text) = measured.clone().or_else(|| Some(n.one("expr")?.spaced())) else { return vec![] };
    let (mut depth, mut parts) = (0, vec![(String::new(), String::new())]);
    for w in text.split(' ') {
        match w {
            "(" | "[" => depth += 1,
            ")" | "]" => depth -= 1,
            _ => {}
        }
        if depth == 0 && matches!(w, "+" | "-" | "<" | "<=") {
            parts.push((w.into(), String::new()));
        } else {
            let last = &mut parts.last_mut().unwrap().1;
            last.push_str(w);
            last.push(' ');
        }
    }
    let literal = |x: &str| x.trim().bytes().all(|b| b.is_ascii_digit() || b == b'_');
    match measured {
        Some(_) => parts.into_iter().filter(|p| p.0 == "-" && !literal(&p.1)).map(|p| p.1).collect(),
        // `v < b`, as the search for a measure reads it.
        None if parts.len() > 1 && parts.iter().any(|p| p.0.starts_with('<')) => {
            let end = parts.iter().position(|p| p.0.starts_with('<')).unwrap();
            let words: Vec<String> = parts[..end].iter().map(|p| format!("{} {}", p.0, p.1)).collect();
            Some(words.concat()).filter(|x| !literal(x)).into_iter().collect()
        }
        None => vec![],
    }
}

/// The loops of a body by the line they stand at, in one walk.
fn loops_by_line(body: &Np) -> std::collections::HashMap<usize, Np> {
    fn collect(n: &Np, out: &mut std::collections::HashMap<usize, Np>) {
        if n.n == "loop_stmt" {
            out.entry(n.l).or_insert_with(|| n.clone());
        }
        for c in n.c.iter().filter_map(X::node) {
            collect(c, out);
        }
    }
    let mut out = std::collections::HashMap::new();
    collect(body, &mut out);
    out
}

/// The value before the pass, and what holds of it after: what is left halves, or a variable doubles.
fn claims(n: &Np) -> Vec<(String, String)> {
    let halves = |m: String| (m.clone(), format!("2 * ({m}) <= before_"));
    let clause = |k: &str| {
        let c = n.all(&["bounded", "invariant", "decreases"]).find(|c| c.c[0].is(&[k]))?;
        Some(c.c[1].node()?.spaced())
    };
    let condition = n.one("expr").map(crate::base::ast::expr);
    let (mut all, measure) = (vec![], clause("decreases"));
    let measured = measure.is_some();
    all.extend(measure.map(halves));
    let Some(K::Bin(o, a, b)) = condition.as_ref().map(|c| &c.k) else { return all };
    let Some(v) = a.id() else { return all };
    if !measured {
        match *o {
            "<" => all.push(halves(format!("{} - {v}", super::dotted(b)))),
            ">" | "!=" if matches!(b.k, K::Lit(_, "0")) => all.push(halves(v.into())),
            _ => {}
        }
    }
    all.push((v.into(), format!("before_ >= 0 && {v} >= 2 * before_ + 1")));
    all
}

fn statements(s: &Sem, text: &str) -> Vec<X> {
    let tree = s.reader.read(&format!("fn f() {{ {text} }}")).expect("statements");
    let mut found = vec![];
    tree.visit(&mut |n| {
        if n.n == "block" && found.is_empty() {
            found = n.c[1..n.c.len() - 1].to_vec();
        }
    });
    found
}

thread_local! {
    static CLAIM_STATS: std::cell::Cell<(u64, f32, f32, f32)> = const { std::cell::Cell::new((0, 0.0, 0.0, 0.0)) };
}

/// The function with the claim in its loop, where that has types.
fn with_claim(s: &mut Sem, d: &Decl, node: &Np, measure: &str, claim: &str) -> Option<Di> {
    let dbg = std::env::var_os("GAB_HOLD_DEBUG").is_some();
    let t0 = std::time::Instant::now();
    let first = statements(s, &format!("let before_ = {measure};"));
    let last = statements(s, &format!("assert {claim};"));
    let t1 = t0.elapsed().as_secs_f32();
    let edit = Edit { target: node, first, last };
    let body = edit.outside(d.body.as_ref()?);
    let t2 = t0.elapsed().as_secs_f32();
    let errors = s.errs.len();
    let i = s.add_decl(Decl { body: Some(body), costs: None, ..d.clone() });
    s.effects(i);
    if dbg {
        CLAIM_STATS.with(|c| {
            let (n, a, b, d) = c.get();
            c.set((n + 1, a + t1, b + (t2 - t1), d + (t0.elapsed().as_secs_f32() - t2)));
        });
    }
    let fine = s.errs.len() == errors;
    s.errs.truncate(errors);
    fine.then_some(i)
}

struct Edit<'a> {
    target: &'a Np,
    first: Vec<X>,
    last: Vec<X>,
}

fn rebuilt(n: &Np, c: Vec<X>) -> Np {
    Arc::new(Node { n: n.n, c, l: n.l, mutable: n.mutable, steps: n.steps })
}

impl Edit<'_> {
    fn outside(&self, n: &Np) -> Np {
        let below = |x: &X| match x {
            X::N(c) if Arc::ptr_eq(c, self.target) => X::N(self.looped(c)),
            X::N(c) => X::N(self.outside(c)),
            x => x.clone(),
        };
        rebuilt(n, n.c.iter().map(below).collect())
    }
    fn looped(&self, n: &Np) -> Np {
        let mut changed = false;
        let part = |x: &X| match x.node() {
            Some(b) if b.n == "block" && !std::mem::replace(&mut changed, true) => {
                let (open, close) = (&b.c[0], &b.c[b.c.len() - 1]);
                let own = b.c[1..b.c.len() - 1].iter().map(|x| self.inside(x));
                let all = [open.clone()].into_iter().chain(self.first.clone()).chain(own);
                X::N(rebuilt(b, all.chain(self.last.clone()).chain([close.clone()]).collect()))
            }
            _ => x.clone(),
        };
        rebuilt(n, n.c.iter().map(part).collect())
    }
    /// Before a `continue` of this loop the claim holds too. A loop inside has its own.
    fn inside(&self, x: &X) -> X {
        let Some(n) = x.node().filter(|n| n.n != "loop_stmt") else { return x.clone() };
        if n.n == "statement" && n.c[0].is(&["continue"]) {
            let brace = |t: Name| X::T(crate::base::gram::Tok { t, s: t, l: n.l });
            let c = [brace("{")].into_iter().chain(self.last.clone()).chain([x.clone(), brace("}")]).collect();
            let block = Arc::new(Node { n: "block", c, l: n.l, mutable: false, steps: 0 });
            return X::N(rebuilt(n, vec![X::N(block)]));
        }
        X::N(rebuilt(n, n.c.iter().map(|x| self.inside(x)).collect()))
    }
}
