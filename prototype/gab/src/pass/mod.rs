//! The passes that read the checked program.
pub mod approx;
pub mod auth;
pub mod bor;
pub mod closed;
mod halves;
pub mod hand;
pub mod programs;
pub mod prose;
pub mod rules;
pub mod sig;
pub mod steps;
pub mod text;

use crate::base::ast::{self, Args, Body, Ep, K, S};
use crate::base::name::Name;
use crate::sem::ty::{Di, Mi, T};
use crate::sem::{Decl, Refusal, Sem, Sig, Uses};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// What a pass found.
/// One fact a pass proved at a place, for the emitter: structure read from
/// the proved statement itself. Atoms are the names the proving pass speaks
/// (vc term text, borrow paths); the emitter matches them to its places.
/// How long a fact holds: at its place (`file`, `line`, `decl`) and, for
/// every kind, until a name in its atoms is written in a place that reaches
/// it. Entry facts (kind `entry`) hold from the declaration's entry to the
/// same limit. Disjoint facts (kind `disjoint`, from bor) hold while both
/// loans stand, between the lines their text names.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Fact {
    /// Two atoms are equal (lengths included).
    Eq(String, String),
    /// The left atom is at most the right.
    Le(String, String),
    /// The left atom is below the right.
    Lt(String, String),
    /// Two atoms differ.
    Ne(String, String),
    /// The atom (text) is a multiple of the second (text, usually a numeral).
    Multiple(String, String),
    /// A proved statement no smaller shape was read from: its text.
    Holds(String),
}

/// A condition the vc proved or inferred, at its place. `decl` is the
/// declaration index: the checker, the converted program and the emitter
/// number declarations alike (`vc::convert::at`).
#[derive(Clone, Debug)]
pub struct ProvedFact {
    pub file: String,
    pub line: i64,
    pub decl: usize,
    pub kind: String,
    pub fact: Fact,
}

pub struct Report {
    pub pass: &'static str,
    pub refusals: Vec<Refusal>,
    /// What the pass proved, for the emitter: never a hope, never an
    /// undecided condition. Empty unless the pass fills it (vc, bor).
    pub facts: Vec<ProvedFact>,
    /// Lines that are no refusals: they are shown on request.
    pub notes: Vec<String>,
    pub summary: String,
}

impl Report {
    pub fn new(pass: &'static str) -> Report {
        Report { pass, refusals: vec![], facts: vec![], notes: vec![], summary: String::new() }
    }
    /// A refusal inside a declaration, each once.
    #[track_caller]
    pub fn refuse(&mut self, d: &Decl, l: usize, name: Name, text: impl std::fmt::Display) {
        self.refuse_at(d, d.at.1 + l, name, text);
    }
    /// A refusal of the declaration itself.
    #[track_caller]
    pub fn refuse_whole(&mut self, d: &Decl, name: Name, text: impl std::fmt::Display) {
        self.refuse(d, d.at.2, name, text);
    }
    #[track_caller]
    fn refuse_at(&mut self, d: &Decl, line: usize, name: Name, text: impl std::fmt::Display) {
        let loc = std::panic::Location::caller();
        let site = crate::mutate::site_at(loc.file(), loc.line());
        self.refuse_site(d, line, name, text, site);
    }
    /// A refusal whose place was recorded earlier (lanes/device collect first, flush here):
    /// muting was already decided at the collecting place, so no caller check happens here.
    pub fn refuse_site(&mut self, d: &Decl, line: usize, name: Name, text: impl std::fmt::Display, site: u32) {
        if crate::mutate::is_muted(site) {
            return;
        }
        let owner = d.owner.map_or(String::new(), |o| format!("{o}."));
        let text = format!("{owner}{}: {text}", d.name);
        let r = Refusal { file: d.at.0, line, name, text, site };
        if !self.refusals.contains(&r) {
            self.refusals.push(r);
        }
    }
}

/// Run one pass under each choice of the `when` conditions some declaration reaches,
/// merging the refusals (each once). Without a `when` there is one choice.
pub fn worlds_run(s: &mut Sem, one: impl FnMut(&mut Sem, &[(usize, bool)], bool) -> Report) -> Report {
    let mut one = one;
    let mut acc: Option<Report> = None;
    for (first, w) in s.when_worlds().into_iter().enumerate().map(|(i, w)| (i == 0, w)) {
        s.prepare_world(&w);
        let r = one(s, &w, first);
        match &mut acc {
            None => acc = Some(r),
            Some(a) => {
                for x in r.refusals {
                    if !a.refusals.contains(&x) {
                        a.refusals.push(x);
                    }
                }
                for n in r.notes {
                    if !a.notes.contains(&n) {
                        a.notes.push(n);
                    }
                }
            }
        }
    }
    s.restore_when();
    acc.expect("one world at least")
}

/// The declarations of every module and the methods that stand in it, module by module.
/// The methods are grouped by their module once: asking per module would walk every
/// method for every module, in every pass that lists the functions.
pub fn declarations_all(s: &Sem) -> Vec<Di> {
    let mut by_module: BTreeMap<Mi, Vec<Di>> = BTreeMap::new();
    for k in &s.method_order {
        let i = s.methods[k];
        by_module.entry(s.decls[i.0 as usize].m).or_default().push(i);
    }
    let mut all = vec![];
    for m in s.all_mods() {
        all.extend(s.m(m).all());
        if let Some(methods) = by_module.get(&m) {
            all.extend(methods.iter().copied());
        }
    }
    all
}

/// All functions, each once: those of modules, methods, implementations.
pub fn functions(s: &Sem) -> Vec<Di> {
    let mut seen = BTreeSet::new();
    let of_modules = declarations_all(s);
    // Both sides of a `when`: the body no name resolves to is checked like the other.
    let branches = s.branches.iter().flat_map(|(a, b)| a.iter().chain(b).copied());
    let all = of_modules.into_iter().chain(branches).chain((0..s.decls.len() as u32).map(Di).filter(|i| s.decls[i.0 as usize].implements.is_some()));
    // A function that an interface writes with a body is checked there, whether or not a program uses it.
    let written = declared_functions(s).into_iter().filter(|i| s.decls[i.0 as usize].body.is_some());
    all.chain(written).filter(|i| s.decls[i.0 as usize].kind == "fn" && seen.insert(*i)).collect()
}

/// The functions that interfaces declare.
pub fn declared_functions(s: &Sem) -> Vec<Di> {
    let all = s.all_mods().flat_map(|m| s.m(m).all()).filter(|i| s.d(*i).kind == "interface");
    all.flat_map(|i| s.d(i).parts.clone()).map(|p| p.1).filter(|f| s.d(*f).kind == "fn").collect()
}

/// The names after `from` in the result of a function.
pub fn sources(d: &Decl) -> Vec<Name> {
    let mut all = vec![];
    if let Some(r) = &d.result {
        r.visit(&mut |n| {
            if let Some(k) = n.c.iter().position(|c| c.is(&["from"])) {
                let rest = &n.c[k + 1..];
                let named: Vec<Name> = rest.iter().filter(|c| c.is(&["IDENT", "self"])).map(|c| c.s()).collect();
                let nodes = rest.iter().filter_map(|c| c.node()).map(|n| crate::base::name::name(&n.text()));
                if named.is_empty() { all.extend(nodes) } else { all.extend(named) }
            }
        });
    }
    all
}

/// Does the type hold a borrow that writes?
pub fn writes(t: &T) -> bool {
    match t {
        T::Ref(m, t) => *m == "mut" || writes(t),
        T::Tuple(p) => p.iter().any(|x| writes(&x.1)),
        T::N(_, a, ..) => a.iter().any(writes),
        _ => false,
    }
}

/// A function with what every pass asks about it.
#[derive(Clone)]
pub struct Func {
    pub i: Di,
    pub d: Arc<Decl>,
    pub sig: Arc<Sig>,
    pub body: Option<Arc<Body>>,
    pub uses: Arc<Uses>,
}

impl Func {
    pub fn of(s: &mut Sem, i: Di) -> Func {
        let (uses, sig) = (s.effects(i), s.signature(i));
        Func { i, d: s.d(i), sig, body: s.known(i).body.clone(), uses }
    }
    pub fn each(&self, f: &mut dyn FnMut(&S)) {
        self.body.iter().for_each(|b| ast::each(b, f));
    }
    pub fn each_expr(&self, f: &mut dyn FnMut(&Ep)) {
        self.body.iter().for_each(|b| ast::each_expr(b, f));
    }
    /// The word of the clause `on`, and what stands in its brackets.
    pub fn on(&self) -> Option<(Name, &[(Option<Name>, Ep)])> {
        let on = self.d.on.as_ref()?;
        match &on.k {
            K::Call(f, a) => Some((f.id()?, a)),
            _ => Some((on.id()?, &[])),
        }
    }
    pub fn on_kind(&self) -> Name {
        self.on().map_or("", |o| o.0)
    }
}

/// Every function, of a program and of the library alike: a body of the library is ordinary Gabbro text and
/// goes through the same passes as a body of a program. Which declarations stand in a module whose text is
/// signatures only (`gabbro.*`, `std.text`) is said where it matters, at the rule that needs a body.
pub fn all_functions(s: &mut Sem) -> Vec<Func> {
    functions(s).into_iter().map(|i| Func::of(s, i)).collect()
}

/// The modules of the programs.
pub fn programs(s: &Sem) -> Vec<Mi> {
    s.all_mods().filter(|m| !s.m(*m).is_std()).collect()
}

/// The variable or static that a place begins with.
pub fn root(e: &Ep) -> Option<Name> {
    match &e.k {
        K::Id(n) => Some(n),
        K::Fld(a, _) | K::Idx(a, _) | K::Un(_, a) | K::Gen(a, _) | K::Idxn(a, _) => root(a),
        _ => None,
    }
}

/// A place as text: `a.b[].c`.
pub fn dotted(e: &Ep) -> String {
    match &e.k {
        K::Id(n) => n.to_string(),
        K::Fld(a, n) => format!("{}.{n}", dotted(a)),
        K::Idx(a, _) => format!("{}[]", dotted(a)),
        K::Call(a, _) | K::Gen(a, _) | K::Try(a) | K::OrElse(a, _) => dotted(a),
        _ => e.kind().to_string(),
    }
}

/// Where a call names a method: the value and the name.
pub fn method_call(e: &Ep) -> Option<(&Ep, Name, &Args)> {
    let (f, a) = e.call()?;
    match &f.k {
        K::Fld(x, n) => Some((x, n, a)),
        _ => None,
    }
}
