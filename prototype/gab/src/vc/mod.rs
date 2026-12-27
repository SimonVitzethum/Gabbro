//! The conditions of a typed program and their decision.
//!
//! `convert` makes the typed program, `run` walks the ways through each function and writes down what must hold,
//! `solve` decides: `dec`, `prod`, `simplex` search, `cert` checks every proof by itself, `eval` every
//! counterexample.
pub mod attack;
pub mod audit;
mod big;
mod cert;
pub mod convert;
mod dec;
mod eval;
mod fast;
mod flat;
mod num;
mod prod;
pub mod prog;
pub mod ring;
mod sha256;
pub mod store;
pub mod vecfuzz;
mod run;
pub mod sat;
mod simplex;
mod solve;
mod step;
mod term;
mod value;
mod walk;
mod word;

use crate::sem::ty::Di;
use crate::base::name::Name;
use crate::pass::Report;
use crate::sem::{Refusal, Sem};
use prog::Prog;
use run::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use crate::vc::fast::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

/// What is asked for.
#[derive(Clone)]
pub struct Flags {
    /// Only functions whose name contains this.
    pub function: Option<String>,
    pub module: Option<String>,
    /// Only the files given, not the document.
    pub files_only: bool,
    /// Keeps for every condition what proved it.
    pub verbose: bool,
    /// Ways are joined where they meet.
    pub join: bool,
    /// Shows how many conditions each function had, and those that took the most steps.
    pub steps: bool,
    /// The steps for one condition.
    pub limit: usize,
    pub threads: usize,
    /// The digest of the grammar, from `check::run`; zero where no document is read.
    pub grammar: [u8; 32],
}

impl Default for Flags {
    fn default() -> Flags {
        let (function, module) = (None, None);
        let (files_only, verbose, join, steps) = (false, false, true, false);
        Flags { function, module, files_only, verbose, join, steps, limit: step::CLAUSE_STEPS, threads: 14, grammar: [0; 32] }
    }
}

/// A condition at a place: file, line, function, kind, what it says.
type Place = (String, i64, String, String, String);

struct Row {
    at: Place,
    out: Out,
    note: String,
    steps: usize,
}

#[derive(Clone, Copy)]
enum Job {
    Fn(usize),
    /// A constant with its first value.
    Static(usize),
    /// A function used as a value.
    Value(usize),
}

#[derive(Default)]
struct Found {
    jobs: usize,
    questions: usize,
    rows: Vec<Row>,
    notes: Vec<String>,
    /// Calls that keep the measure: file and line, from which function to which.
    kept: Vec<(String, i64, String, String)>,
    /// Proved facts with their place, for the emitter. A job replayed from
    /// the store contributes none (its rows still count for the merge).
    facts: Vec<(Place, crate::pass::ProvedFact)>,
    /// Entry facts per appearance: (declaration, file, line, facts).
    entry: Vec<(usize, String, i64, Vec<crate::pass::Fact>)>,
    /// Declarations whose job a store replay answered: their entry facts
    /// are not known here and are dropped at the merge.
    replayed: Vec<usize>,
}

fn jobs(p: &Prog, o: &Flags) -> Vec<Job> {
    let only = |file: &str| o.files_only && file == "SYNTAX";
    let module = |m: usize| o.module.as_ref().is_none_or(|x| *p.m(m).name == **x);
    let named = |d: usize| o.function.as_ref().is_none_or(|x| p.full(d).contains(x.as_str()));
    let want = |d: &usize| named(*d) && module(p.d(*d).m) && !only(&p.d(*d).at.0);
    let mut seen = HashSet::default();
    let functions = p.order_all().iter().copied().filter(|d| seen.insert(*d) && want(d)).map(Job::Fn);
    let mut all: Vec<Job> = functions.collect();
    // The longest first, so that no thread has one left when the others are done.
    all.sort_by_cached_key(|j| {
        let mut n = 0;
        if let Job::Fn(d) = j {
            p.d(*d).body.iter().for_each(|b| walk::walk(b, &mut |_| n += 1));
        }
        std::cmp::Reverse(n)
    });
    all.extend(p.statics_all().iter().copied().filter(want).map(Job::Static));
    if o.function.is_none() {
        let own = |(_, _, w, _, m): &prog::FnValue| !only(&w.0) && module(*m);
        all.extend((0..p.fnvalues_all().len()).filter(|i| own(&p.fnvalues_all()[*i])).map(Job::Value));
    }
    all
}

type Notes = Rc<RefCell<Shared>>;

/// Which job a key is for: the kind, the names of its declarations and their modules, and the
/// digest of each declaration itself. Names alone are not the job: two declarations of one
/// module can bear one name (an implementation written twice), and then only what they say
/// tells them apart. Places in the program are not in it beyond that digest, so work before a
/// job cannot lend it another job's key; what the job read is checked separately, read for read.
fn job_identity(p: &Prog, job: Job) -> Vec<u8> {
    fn hs(v: &mut Vec<u8>, s: &str) {
        v.extend((s.len() as u64).to_le_bytes());
        v.extend(s.as_bytes());
    }
    fn hu(v: &mut Vec<u8>, x: u64) {
        v.extend(x.to_le_bytes());
    }
    let mut v = vec![];
    match job {
        Job::Fn(d) | Job::Static(d) => {
            v.push(u8::from(matches!(job, Job::Static(_))));
            let decl = p.d(d);
            hs(&mut v, &p.m(decl.m).name);
            hs(&mut v, &decl.owner);
            hs(&mut v, &decl.name);
            v.extend(p.decl_digest_of(d));
        }
        Job::Value(i) => {
            v.push(2);
            let (g, f, w, l, m) = &p.fnvalues_all()[i];
            hs(&mut v, &p.m(*m).name);
            hs(&mut v, &p.full(*g));
            hs(&mut v, &p.full(*f));
            hs(&mut v, &w.0);
            hu(&mut v, w.1 as u64);
            hu(&mut v, *l as u64);
            v.extend(p.decl_digest_of(*g));
            v.extend(p.decl_digest_of(*f));
        }
    }
    v
}

fn one(p: &Arc<Prog>, o: &Rc<Opt>, job: Job, steps: bool, grammar: &[u8; 32], use_store: bool) -> Found {
    term::reset();
    // The store of jobs: off for the certificates pass, which must see every proof, under
    // QLOG, whose notes belong to the run then, and where the caller asks for no store. A stored
    // run is replayed only when every read it made of the typed program finds the same digest
    // in this one — readings it made are written down by the accessors of `Prog`, so a change
    // the walk would feel changes a digest, and a change it would not feel cannot change the
    // answer. A miss runs the job with its reads written down and keeps them beside the answer,
    // with the template it left for its callers, so a replay leaves the same one behind.
    let store = if use_store {
        store::global().filter(|_| store::enabled() && std::env::var_os("QLOG").is_none() && !audit::active())
    } else {
        None
    };
    let key = store.as_ref().map(|s| s.job_key(grammar, &job_identity(p, job), o.limit, o.verbose, o.join, steps));
    if let (Some(s), Some(k)) = (&store, &key) {
        for (reads, r) in s.get_all(k) {
            if p.verify_reads(&reads) {
                store::HITS.fetch_add(1, Relaxed);
                solve::QUERIES.fetch_add(r.asked, Relaxed);
                solve::MOST.fetch_max(r.most, Relaxed);
                if let Job::Fn(d) = job {
                    if let Some(t) = &r.template {
                        o.templates.defer(d, std::sync::Arc::new(t.clone()));
                    }
                }
                return Found {
                    jobs: 1,
                    questions: r.questions,
                    rows: r.rows.into_iter().map(|x| Row { at: x.at, out: x.out, note: x.note, steps: x.steps }).collect(),
                    notes: r.notes,
                    kept: r.kept,
                    // The facts and entry facts stand in the store with the answer, so a
                    // replayed job compiles exactly as the fresh walk did.
                    facts: r.facts,
                    entry: r.entry,
                    replayed: match job {
                        Job::Fn(d) | Job::Static(d) => vec![d],
                        Job::Value(i) => vec![p.fnvalues_all()[i].1],
                    },
                };
            }
        }
        store::MISSES.fetch_add(1, Relaxed);
    }
    solve::job_reset();
    if key.is_some() {
        p.begin();
    }
    let f = run_job(p, o, job, steps);
    let reads = if key.is_some() { p.end() } else { vec![] };
    let (asked, most) = solve::job_counts();
    if let (Some(s), Some(k)) = (&store, &key) {
        let template = match job {
            Job::Fn(d) => o.templates.encoded(d),
            _ => None,
        };
        let reply = store::Reply {
            questions: f.questions,
            asked,
            most,
            // The note on the time a job took is of this run, not of the answer.
            notes: f.notes.iter().filter(|n| !n.starts_with("slow ")).cloned().collect(),
            rows: f.rows.iter().map(|r| store::JobRow { at: r.at.clone(), out: r.out, note: r.note.clone(), steps: r.steps }).collect(),
            kept: f.kept.clone(),
            template,
            facts: f.facts.clone(),
            entry: f.entry.clone(),
        };
        s.put(k, &reads, &reply);
    }
    f
}

fn run_job(p: &Arc<Prog>, o: &Rc<Opt>, job: Job, steps: bool) -> Found {
    term::reset();
    let sh: Notes = Rc::default();
    let mut notes = vec![];
    match job {
        Job::Fn(d) => {
            verify(p, d, o, &sh, false, true);
            relabel(p, d, o, &sh);
            // A function of an implementation is given for the part of its interface, which
            // is what a caller through the interface may assume.
            if let Some(iface) = p.d(d).imp {
                if let Some((_, part)) = p.d(iface).fns.iter().find(|(n, _)| *n == p.d(d).name) {
                    let mut v = Vc::new(p.clone(), d, o.clone(), sh.clone());
                    let _ = v.conform(*part, d, p.d(d).line);
                }
            }
            // A condition that nothing but a caller can establish, and that no caller ever establishes, is
            // said where it stands: the function is unused as far as its conditions go.
            let x = p.d(d);
            // Given as a value it is called through that value, and a generic parameter's
            // calls are owed at the calls that give it (`of_through`).
            let as_value = p.fnvalues_all().iter().any(|v| v.1 == d);
            let unused = sh.borrow().done.get(&d).is_some_and(|done| {
                !done.inferred.is_empty()
                    && !as_value
                    && !p.called_at(d)
                    && !x.public
                    && x.on.is_none()
                    && x.imp.is_none()
            });
            if unused {
                let n = sh.borrow().done.get(&d).map_or(0, |done| done.inferred.len());
                notes.push(format!("unused {}: {} inferred conditions and no caller", p.full(d), n));
            }
            if let Some((s, steps)) = sh.borrow().own.get(&d).filter(|x| x.0 > 5.0) {
                notes.push(format!("slow {} {}: {s:.0} s, {steps} steps", p.d(d).at.0, p.full(d)));
            }
            notes.extend(dead_ends(p, d, &sh.borrow()));
        }
        Job::Static(d) => first_value(p, d, o, &sh),
        Job::Value(i) => as_value(p, i, o, &sh),
    }
    let s = sh.borrow();
    if let Some((what, n)) = s.ways.last().filter(|_| steps) {
        notes.push(format!("conditions {n:06} {what}"));
    }
    let rows: Vec<Row> = s.obs.iter().map(|b| {
        let d = p.d(b.d);
        let at = (d.at.0.to_string(), d.at.1 + b.l, p.full(b.d), b.kind.to_string(), b.what.clone());
        Row { at, out: b.r, note: b.note.clone(), steps: b.steps }
    }).collect();
    let facts: Vec<(Place, crate::pass::ProvedFact)> = s.obs.iter().filter(|b| matches!(b.r, Out::Proved | Out::Inferred)).flat_map(|b| {
        let d = p.d(b.d);
        let at = (d.at.0.to_string(), d.at.1 + b.l, p.full(b.d), b.kind.to_string(), b.what.clone());
        let fs: Vec<crate::pass::Fact> = if b.facts.is_empty() {
            vec![crate::pass::Fact::Holds(b.what.clone())]
        } else {
            b.facts.clone()
        };
        fs.into_iter().map(move |fact| {
            (
                at.clone(),
                crate::pass::ProvedFact { file: at.0.clone(), line: at.1, decl: b.d, kind: b.kind.to_string(), fact },
            )
        }).collect::<Vec<_>>()
    }).collect();
    let entry: Vec<(usize, String, i64, Vec<crate::pass::Fact>)> = s.entry_facts.iter().map(|(d, fs)| {
        let dd = p.d(*d);
        (*d, dd.at.0.to_string(), dd.line, fs.clone())
    }).collect();
    let kept = s.kept.iter().map(|(a, b, l)| (p.d(*a).at.0.to_string(), (p.d(*a).at.1).saturating_add(*l).max(0), p.full(*a), p.full(*b)));
    Found { jobs: 1, questions: s.queries, rows, notes, facts, entry, replayed: vec![], kept: kept.collect() }
}

/// Ends of a function that no run reaches. What a called function says of itself is noted there.
fn dead_ends(p: &Prog, d: usize, s: &Shared) -> Option<String> {
    let v = s.done.get(&d)?;
    let dead: Vec<i64> = v.ends.iter().filter(|e| e.1).map(|e| p.d(d).at.1 + e.0).collect();
    let word = if dead.len() < v.ends.len() { "dead" } else { "VACUOUS" };
    let text = || format!("{word} {} {} {dead:?} of {}", p.full(d), p.d(d).at.0, v.ends.len());
    (!dead.is_empty()).then(text)
}

fn first_value(p: &Arc<Prog>, d: usize, o: &Rc<Opt>, sh: &Notes) {
    let mut v = Vc::new(p.clone(), d, o.clone(), sh.clone());
    let mut st = value::St::new(p.d(d).m);
    let x = p.d(d).val.clone().expect("a value");
    let done = v.ev(&x, &mut st).and_then(|val| v.range(&mut st, &p.d(d).ty, &val, x.l, &p.d(d).name));
    if let Err(z) = done {
        v.note("model", p.d(d).line, Out::Unmodelled, z);
    }
}

fn as_value(p: &Arc<Prog>, i: usize, o: &Rc<Opt>, sh: &Notes) {
    let (g, f, w, l, _) = &p.fnvalues_all()[i];
    let mut v = Vc::new(p.clone(), *f, o.clone(), sh.clone());
    if let Err(z) = v.conform(*g, *f, l - p.d(*f).at.1 + w.1) {
        v.note("model", *l, Out::Unmodelled, z);
    }
}

/// A refuted condition that no early pass of a loop breaks lacks a fact about the loop.
fn relabel(p: &Arc<Prog>, d: usize, o: &Rc<Opt>, sh: &Notes) {
    let about_loops = |k: &str| matches!(k, "loop start" | "loop pass" | "measure" | "model");
    let bad: Vec<usize> = {
        let s = sh.borrow();
        let refuted = |b: &Ob| b.d == d && b.r == Out::Refuted && !b.given && !about_loops(b.kind);
        (0..s.obs.len()).filter(|k| refuted(&s.obs[*k])).collect()
    };
    if bad.is_empty() || !p.d(d).body.as_ref().is_some_and(|b| walk::has_loop(b)) {
        return;
    }
    let kept = sh.borrow_mut().done.remove(&d);
    let n = sh.borrow().obs.len();
    let done = verify(p, d, o, sh, true, true);
    let complete = done.as_ref().is_some_and(|dn| dn.full_unroll);
    let mut s = sh.borrow_mut();
    if let Some(k) = kept {
        s.done.insert(d, k);
    }
    let unrolled = s.obs.split_off(n);
    let mut repaired = false;
    for k in bad {
        let b = s.obs[k].clone();
        let mut same = unrolled.iter().filter(|q| q.kind == b.kind && q.l == b.l && q.what == b.what).peekable();
        if same.peek().is_some() && same.all(|q| q.r == Out::Proved) {
            if complete {
                // The unrolled round reached every way and proved the
                // condition on all of them: the abstract round's refusal
                // was its own generalisation, not the program's.
                s.obs[k] = Ob { r: Out::Proved, ..b };
                repaired = true;
            } else {
                if b.kind != "check" {
                    s.obs[k] = Ob { kind: "clause", what: format!("{} {}", b.kind, b.what), ..b };
                }
            }
        }
    }
    if repaired {
        let obs: Vec<Ob> = s.obs.iter().filter(|o| o.d == d).cloned().collect();
        drop(s);
        o.templates.repair(d, obs);
    }
}

fn name(r: Out) -> &'static str {
    match r {
        Out::Proved => "proved",
        Out::Inferred => "inferred",
        Out::Unmodelled => "unmodelled",
        Out::Unknown => "not decided",
        Out::Form => "a product or quotient of two unknowns beyond the clauses, whose fact an `if` or a `check` supplies",
        Out::Mixed => "facts of two kinds",
        Out::Large => "not looked at",
        Out::Refuted => "refuted",
    }
}

/// The jobs in rounds, each round a list of groups of functions that call each other: a function in a later
/// round only calls functions of earlier rounds, and inside a group the calls stay inside. What a callee says
/// is then already known when its callers are verified, on every thread alike: a group runs on one thread in
/// a fixed order, the most called first, and its templates count from one job to the next.
fn rounds(p: &Prog, all: &[Job]) -> Vec<Vec<Vec<Job>>> {
    let mut fns: Vec<usize> = vec![];
    let mut rest: Vec<Job> = vec![];
    for j in all {
        match j {
            Job::Fn(d) => fns.push(*d),
            j => rest.push(*j),
        }
    }
    let inside: HashSet<usize> = fns.iter().copied().collect();
    let mut edges: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for d in &fns {
        let mut to = vec![];
        for b in &p.d(*d).body {
            walk::walk(b, &mut |a| {
                if let walk::At::E(e) = a {
                    if let crate::vc::prog::K::Call(c) = &e.k {
                        to.extend(c.fun.iter().copied());
                    }
                }
            });
        }
        if p.d(*d).body.is_none() {
            to.extend(p.fnvalues_all().iter().filter(|v| p.full(v.0) == p.full(*d)).map(|v| v.1));
        }
        to.retain(|f| inside.contains(f) && *f != *d);
        to.sort_unstable();
        to.dedup();
        edges.insert(*d, to);
    }
    // Strongly connected rounds by Kosaraju, first the finishing order of a depth-first walk.
    let (mut seen, mut order) = (HashSet::default(), vec![]);
    for start in &fns {
        if !seen.insert(*start) {
            continue;
        }
        let mut todo = vec![(*start, 0usize)];
        while let Some(top) = todo.last_mut() {
            let (d, i) = *top;
            if i < edges[&d].len() {
                let f = edges[&d][i];
                top.1 += 1;
                if seen.insert(f) {
                    todo.push((f, 0));
                }
            } else {
                order.push(d);
                todo.pop();
            }
        }
    }
    let mut rev: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (d, to) in &edges {
        for f in to {
            rev.entry(*f).or_default().push(*d);
        }
    }
    let (mut comp, mut which) = (vec![], HashMap::default());
    for start in order.iter().rev() {
        if which.contains_key(start) {
            continue;
        }
        let id = comp.len();
        let (mut members, mut todo) = (vec![], vec![*start]);
        which.insert(*start, id);
        while let Some(d) = todo.pop() {
            members.push(d);
            for f in rev.get(&d).into_iter().flatten() {
                // One that has its component already keeps it.
                if !which.contains_key(f) {
                    which.insert(*f, id);
                    todo.push(*f);
                }
            }
        }
        comp.push(members);
    }
    fn level(c: usize, comp: &[Vec<usize>], which: &HashMap<usize, usize>, edges: &BTreeMap<usize, Vec<usize>>, memo: &mut Vec<Option<usize>>) -> usize {
        if let Some(l) = memo[c] {
            return l;
        }
        memo[c] = Some(0);
        let mut best = 0usize;
        for d in &comp[c] {
            for f in &edges[d] {
                let g = which[f];
                if g != c {
                    best = best.max(level(g, comp, which, edges, memo) + 1);
                }
            }
        }
        memo[c] = Some(best);
        best
    }
    let mut memo = vec![None; comp.len()];
    let mut by_level: BTreeMap<usize, BTreeMap<usize, Vec<Job>>> = BTreeMap::new();
    for j in all {
        if let Job::Fn(d) = j {
            let c = which[d];
            by_level.entry(level(c, &comp, &which, &edges, &mut memo)).or_default().entry(c).or_default().push(*j);
        }
    }
    let mut rounds: Vec<Vec<Vec<Job>>> = by_level
        .into_values()
        .map(|groups| {
            groups
                .into_values()
                .map(|mut group| {
                    if group.len() > 1 {
                        let mut called: HashMap<usize, usize> = HashMap::default();
                        for j in &group {
                            if let Job::Fn(d) = j {
                                for f in &edges[d] {
                                    *called.entry(*f).or_default() += 1;
                                }
                            }
                        }
                        group.sort_by_key(|j| {
                            let d = if let Job::Fn(d) = j { *d } else { 0 };
                            std::cmp::Reverse(called.get(&d).copied().unwrap_or(0))
                        });
                    }
                    group
                })
                .collect()
        })
        .collect();
    if !rest.is_empty() {
        rounds.push(rest.into_iter().map(|j| vec![j]).collect());
    }
    rounds
}

/// Every thread has its own terms, but the converted program is the same for all of them and is made
/// once. A group of jobs that call each other runs
/// on one thread in its order, and each job's template counts for the next; groups have no calls between them.
fn worker(p: &std::sync::Arc<Prog>, o: &Flags, next: &AtomicUsize, groups: &[Vec<Job>], templates: &std::sync::Arc<run::Templates>) -> Found {
    let p = p.clone();
    let opt = Rc::new(Opt { limit: o.limit, verbose: o.verbose, join: o.join, templates: templates.clone() });
    let mut found = Found::default();
    while let Some(group) = groups.get(next.fetch_add(1, Relaxed)) {
        templates.clear_immediate();
        for job in group {
            let begun = Instant::now();
            let f = one(&p, &opt, *job, o.steps, &o.grammar, true);
            if std::env::var("QLOG").is_ok_and(|v| v == "time") {
                let what = match job {
                    Job::Fn(d) | Job::Static(d) => p.full(*d),
                    Job::Value(i) => format!("value {i}"),
                };
                eprintln!("job {:.3} {what}", begun.elapsed().as_secs_f32());
            }
            found.jobs += 1;
            found.questions += f.questions;
            found.rows.extend(f.rows);
            found.notes.extend(f.notes);
            found.kept.extend(f.kept);
            found.facts.extend(f.facts);
            found.entry.extend(f.entry);
            found.replayed.extend(f.replayed);
        }
        templates.clear_immediate();
    }
    if solve::counting() {
        solve::count_now().show("thread-total");
    }
    found
}

/// The refusal that stands for a condition that is not proved.
fn refusal(kind: &str, what: &str, r: Out) -> Name {
    if r == Out::Large {
        return "clause-undecided";
    }
    if r == Out::Unknown {
        return "clause-undecided";
    }
    if r == Out::Mixed {
        return "clause-undecided";
    }
    let clause = matches!(kind, "assert" | "conform" | "clause" | "loop pass" | "loop start" | "invariant" | "measure")
        || matches!(kind, "requires" | "ensures" | "ensures else") && !what.contains("copy_from");
    if r == Out::Form && clause {
        return "clause-undecided";
    }
    if r == Out::Unmodelled {
        return "tool-model";
    }
    match kind {
        "requires" | "size" if kind == "size" || what.contains("copy_from") => "length-mismatch",
        "apart" | "jobs" => "borrow-conflict",
        "overflow" | "conversion" | "range" => "overflow-possible",
        "index" => "index-unproven",
        "division" => "division-by-zero",
        "shift" => "overflow-possible",
        "requires" => "requires-unproven",
        "ensures" | "ensures else" => "ensures-unproven",
        "assert" => "assert-unproven",
        "conform" => "contract-mismatch",
        "clause" | "loop pass" | "loop start" => "clause-needed",
        "invariant" => "invariant-broken",
        "measure" => "no-measure",
        "lanes" => "passes-conflict",
        "unwritten" => "read-before-write",
        "out" => "out-unwritten",
        "value-leaked" => "value-leaked",
        _ => "tool-model",
    }
}

/// Every condition of the programs.
pub fn run(s: &Sem, o: &Flags) -> Report {
    let t = Instant::now();
    // Each function is asked under each choice of the conditions it reaches, in a
    // program converted under that choice; a function that reaches none is asked once.
    let mut found: Vec<Found> = vec![];
    let mut ran: HashSet<(u8, usize, Vec<(usize, bool)>)> = HashSet::default();
    let mut ran_value: HashSet<(usize, usize, String, i64, Vec<(usize, bool)>)> = HashSet::default();
    for w in s.when_worlds() {
        let mut sw = s.clone();
        sw.prepare_world(&w);
        let main = std::sync::Arc::new(convert::program(&mut sw.clone()));
        let mut js = jobs(&main, o);
        // A job runs once for each of its choices that this world satisfies.
        let matched = |s: &Sem, d: usize| -> Option<Vec<(usize, bool)>> {
            s.configs_for(Di(d as u32)).into_iter().find(|cfg| cfg.iter().all(|(k, v)| w.iter().any(|(kk, vv)| kk == k && vv == v)))
        };
        js.retain(|j| match *j {
            Job::Fn(d) => matched(s, d).map_or(false, |cfg| ran.insert((0, d, cfg))),
            Job::Static(d) => matched(s, d).map_or(false, |cfg| ran.insert((1, d, cfg))),
            Job::Value(i) => {
                let v = &main.fnvalues_all()[i];
                matched(s, v.1).map_or(false, |cfg| ran_value.insert((v.0, v.1, v.2 .0.to_string(), v.3, cfg)))
            }
        });
        if js.is_empty() {
            continue;
        }
        let templates = std::sync::Arc::new(run::Templates::new());
        let groups = rounds(&main, &js);
        for group in &groups {
            if group.is_empty() {
                continue;
            }
            let next = AtomicUsize::new(0);
            let mut level: Vec<Found> = std::thread::scope(|scope| {
                let start = |_| {
                    let work = std::thread::Builder::new().stack_size(1 << 28);
                    work.spawn_scoped(scope, || worker(&main, o, &next, group, &templates)).expect("a thread")
                };
                let threads: Vec<_> = (0..o.threads.clamp(1, 14)).map(start).collect();
                threads.into_iter().map(|t| t.join().expect("a run")).collect()
            });
            templates.commit();
            found.append(&mut level);
        }
    }
    let mut dear: Vec<(usize, String)> = vec![];
    let (mut n, mut questions, mut decisions) = (0, 0, 0);
    let (mut lines, mut rows) = (vec![], BTreeMap::<Place, (Out, String)>::new());
    let mut kept = BTreeSet::new();
    let mut facts_raw: Vec<(Place, crate::pass::ProvedFact)> = vec![];
    let mut entry_raw: Vec<(usize, String, i64, Vec<crate::pass::Fact>)> = vec![];
    let mut replayed_raw: Vec<usize> = vec![];
    for f in found {
        kept.extend(f.kept);
        facts_raw.extend(f.facts);
        entry_raw.extend(f.entry);
        replayed_raw.extend(f.replayed);
        (n, questions, decisions) = (n + f.jobs, questions + f.questions, decisions + f.rows.len());
        lines.extend(f.notes);
        dear.extend(f.rows.iter().map(|r| (r.steps, format!("{}:{} {}: {}", r.at.0, r.at.1, r.at.2, r.at.4))));
        for r in f.rows {
            let worst = rows.entry(r.at).or_insert((r.out, r.note.clone()));
            if r.out.rank() > worst.0.rank() {
                *worst = (r.out, r.note);
            }
        }
    }
    lines.sort();
    lines.dedup();
    dear.sort_by(|a, b| b.cmp(a));
    dear.dedup();
    let most = dear.first().map_or(0, |d| d.0);
    lines.extend(dear.iter().take(12).filter(|_| o.steps).map(|(n, what)| format!("steps {n:>9} {what}")));
    let mut report = Report::new("vc");
    // A fact stands only where every answer at its place, over all jobs and
    // worlds, was proved or inferred (the merged row above).
    {
        let mut seen = std::collections::HashSet::new();
        let mut kept_facts = vec![];
        for (at, pf) in facts_raw {
            let ok = matches!(rows.get(&at).map(|x| x.0), Some(Out::Proved | Out::Inferred));
            if ok && seen.insert((pf.file.clone(), pf.line, pf.decl, pf.kind.clone(), pf.fact.clone())) {
                kept_facts.push(pf);
            }
        }
        report.facts = kept_facts;
    }
    // Entry facts: kept where every walk of the declaration seeded them.
    // A replayed walk returns the stored set, which the reads have just
    // verified against this program, so it counts like a fresh walk.
    {
        let mut by_decl: std::collections::HashMap<usize, Vec<(String, i64, std::collections::HashSet<crate::pass::Fact>)>> = std::collections::HashMap::new();
        for (d, file, line, fs) in entry_raw {
            by_decl.entry(d).or_default().push((file, line, fs.into_iter().collect()));
        }
        let mut have: std::collections::HashSet<(String, i64, usize, String, crate::pass::Fact)> =
            report.facts.iter().map(|pf| (pf.file.clone(), pf.line, pf.decl, pf.kind.clone(), pf.fact.clone())).collect();
        for (d, sets) in by_decl {
            let Some((file, line, first)) = sets.first() else { continue };
            let mut inter = first.clone();
            for (_, _, s2) in &sets[1..] {
                inter = inter.intersection(s2).cloned().collect();
            }
            for fact in inter {
                let pf = crate::pass::ProvedFact { file: file.clone(), line: *line, decl: d, kind: "entry".into(), fact: fact.clone() };
                if have.insert((pf.file.clone(), pf.line, d, pf.kind.clone(), fact)) {
                    report.facts.push(pf);
                }
            }
        }
    }
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    for ((file, l, f, kind, what), (r, note)) in &rows {
        *count.entry(name(*r)).or_default() += 1;
        let text = format!("{f}: {kind} {}: {}", name(*r), what.chars().take(150).collect::<String>());
        let note = if note.is_empty() { String::new() } else { format!(" ({note})") };
        if kind == "check" {
            if matches!(r, Out::Proved | Out::Inferred) {
                lines.push(format!("{file}:{l}: needless check: {text}{note}"));
            } else if matches!(r, Out::Refuted) {
                lines.push(format!("{file}:{l}: a check that values break (test it with an if): {text}{note}"));
            }
            continue;
        }
        if matches!(r, Out::Proved | Out::Inferred) {
            lines.push(format!("{file}:{l}: {text}{note}"));
            continue;
        }
        let (file, line) = (crate::base::name::name(file), *l as usize);
        let nm = refusal(kind, what, *r);
        let site = crate::mutate::site_for_vc(nm);
        if !crate::mutate::is_muted(site) { report.refusals.push(Refusal { file, line, name: nm, text: text + &note, site }); }
    }
    // Calls that keep their measure and lead round among themselves.
    let mut round = kept.clone();
    loop {
        while let Some(out) = round.iter().find(|k| !round.iter().any(|n| n.2 == k.3)).cloned() {
            round.remove(&out);
        }
        // Each edge left has a next one, so following them comes back to one passed before.
        let Some(mut at) = round.first().cloned() else { break };
        let mut way: Vec<(String, i64, String, String)> = vec![];
        while !way.contains(&at) {
            let next = round.iter().find(|n| n.2 == at.3).cloned().expect("a next edge");
            way.push(std::mem::replace(&mut at, next));
        }
        way.drain(..way.iter().position(|k| *k == at).unwrap_or(0));
        way.iter().for_each(|k| drop(round.remove(k)));
        let Some(first) = way.iter().filter(|k| k.1 > 0).min().cloned() else { continue };
        let at = way.iter().position(|k| *k == first).unwrap_or(0);
        way.rotate_left(at);
        let names: Vec<&str> = way.iter().map(|k| &*k.2).chain([&*first.2]).collect();
        let text = format!("{}: a way round keeps its measure: {}", first.2, names.join(" -> "));
        let site = crate::mutate::site_for_vc("no-measure(round)");
        if !crate::mutate::is_muted(site) { report.refusals.push(Refusal { file: crate::base::name::name(&first.0), line: first.1 as usize, name: "no-measure", text, site }); }
    }
    let count: Vec<String> = count.iter().map(|x| format!("{} {}", x.0, x.1)).collect();
    report.notes = lines;
    report.summary = format!(
        "{n} functions, {} conditions at places ({decisions} decisions): {}; {questions} questions, {} asked, \
         at most {} expressions and \
         {most} steps for one, {:.1} s",
        rows.len(),
        count.join(", "),
        solve::QUERIES.load(Relaxed),
        solve::MOST.load(Relaxed),
        t.elapsed().as_secs_f32()
    );
    report
}

/// Those of the functions whose conditions of a kind are all proved, and that have one.
pub fn proved(s: &Sem, functions: &[Di], about: fn(&str, &str) -> bool) -> BTreeSet<Di> {
    if functions.is_empty() {
        return BTreeSet::new();
    }
    // The converted program, shared between the copies of this `Sem` until a
    // choice of the `when` conditions or a new declaration changes what it reads.
    let p = {
        let hit = s.prog_cache.lock().expect("program cache").as_ref().filter(|(g, _)| *g == s.prog_gen).map(|(_, p)| p.clone());
        match hit {
            Some(p) => p,
            None => {
                let p = std::sync::Arc::new(convert::program(&mut s.clone()));
                let mut cache = s.prog_cache.lock().expect("program cache");
                if cache.as_ref().is_none_or(|(g, _)| *g <= s.prog_gen) {
                    *cache = Some((s.prog_gen, p.clone()));
                }
                p
            }
        }
    };
    // The jobs in rounds, as in `run`: a template counts only from the round
    // after its own, groups run whole on one thread in their fixed order,
    // and how many threads share a round changes only who computes a
    // group, never what it sees (speed8 point 3). The earlier form cut the
    // functions into contiguous chunks per thread and committed each
    // chunk's templates when its thread ended: what a caller saw depended
    // on the chunking, hence on the thread count.
    let templates = std::sync::Arc::new(run::Templates::new());
    templates.clear_immediate();
    let jobs: Vec<Job> = functions.iter().map(|i| Job::Fn(i.0 as usize)).collect();
    let groups = rounds(&p, &jobs);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 8);
    let mut all = BTreeSet::new();
    for level in &groups {
        let next = AtomicUsize::new(0);
        let got: Vec<BTreeSet<Di>> = std::thread::scope(|scope| {
            let next_ref = &next;
            let start = |_| {
                let (p, templates) = (p.clone(), templates.clone());
                let work = std::thread::Builder::new().stack_size(1 << 28);
                work.spawn_scoped(scope, move || {
                    let o = Rc::new(Opt { limit: step::CLAUSE_STEPS, verbose: false, join: true, templates: templates.clone() });
                    let mut out = BTreeSet::new();
                    while let Some(group) = level.get(next_ref.fetch_add(1, Relaxed)) {
                        templates.clear_immediate();
                        for job in group {
                            let Job::Fn(d) = *job else { continue };
                            let found = one(&p, &o, Job::Fn(d), false, &[0; 32], false);
                            let mut asked = found.rows.iter().filter(|r| about(&r.at.3, &r.at.4)).peekable();
                            if asked.peek().is_some() && asked.all(|r| r.out == Out::Proved) {
                                out.insert(Di(d as u32));
                            }
                        }
                        templates.clear_immediate();
                    }
                    out
                }).expect("a thread")
            };
            let handles: Vec<_> = (0..threads.min(level.len().max(1))).map(start).collect();
            handles.into_iter().map(|h| h.join().expect("a run")).collect()
        });
        templates.commit();
        for g in got {
            all.extend(g);
        }
    }
    all
}
