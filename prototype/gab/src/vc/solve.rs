//! The decision of one condition: facts, the way to the place, a goal. Every "it holds" has a certificate that another program part
//! has checked, every "it is false" has values with which all formulas were computed.
use crate::vc::fast::HashSet;
use super::{audit, cert, dec::*, term::*};
use std::{
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ans {
    Proved,
    Refuted,
    Unknown,
    /// Only the true value of a product or a word excludes the values.
    Form,
    /// The values break a fact of another kind.
    Mixed,
    Large,
}
/// The most expressions that a condition had.
pub static MOST: AtomicUsize = AtomicUsize::new(0);
pub static QUERIES: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    /// What one job asked, on its thread, for the store of answers.
    static JOB_QUERIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static JOB_MOST: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub fn job_reset() {
    JOB_QUERIES.with(|q| q.set(0));
    JOB_MOST.with(|m| m.set(0));
}

pub fn job_counts() -> (usize, usize) {
    (JOB_QUERIES.with(|q| q.get()), JOB_MOST.with(|m| m.get()))
}
/// Conditions of one function: more are a sign that its ways multiply.
pub const MOST_CONDITIONS: usize = 20_000;
pub struct Solver {
    pub facts: Vec<T>,
    seen: HashSet<T>,
    pub asked: usize,
    /// The steps that one condition may take, and those that the last one took.
    pub limit: usize,
    /// The different expressions that a condition may have, those of the facts, and the most of one condition.
    pub size: usize,
    parts: HashSet<T>,
    pub took: usize,
    /// The steps of all conditions so far, and those that a function may take.
    pub total: usize,
    pub whole: usize,
    pub note: String,
    /// The sums over parts of arrays that the conditions name: each is an unknown, its true value is computed from these.
    pub sums: Vec<Sum>,
    /// The values with which the last condition was found false.
    model: Option<super::eval::Model>,
    /// The question before, for the counting of repeated facts.
    prev_facts: Vec<T>,
    prev_all: Vec<T>,
    prev_g: Option<T>,
    prev_set: bool,
    /// Questions of this solver that were already asked, for the counting of duplicates.
    seen_questions: HashSet<Question>,
}
/// `is` stands for the sum of `el` with `i` from `lo` up to `hi`.
#[derive(Clone, Copy)]
pub struct Sum {
    pub is: T,
    pub i: T,
    pub el: T,
    pub lo: T,
    pub hi: T,
}
/// The widest part that a refutation adds up, and how often values are looked for again.
const WIDEST: i64 = 24;
const AGAIN: usize = 12;
const SMALL: i64 = 4;
type Question = (Vec<T>, Option<T>, Vec<T>, usize);
thread_local! {
    /// Questions that reached the limit. A function is gone through several times: asked again, they would reach it again.
    static LONG: std::cell::RefCell<crate::vc::fast::HashMap<Question, (usize, String)>> = Default::default();
    /// Questions decided with a certificate or with values. The same
    /// question (same facts, goal and limit) is decided the same way by
    /// the search, and the certificate resp. the values carry over, so a
    /// repeat on this thread takes the stored answer.
    static CACHE: std::cell::RefCell<crate::vc::fast::HashMap<Question, (Ans, usize, String, Option<super::eval::Model>)>> = Default::default();
    static ARRAY_CACHE: std::cell::RefCell<crate::vc::fast::HashMap<T, HashSet<String>>> = Default::default();
    static COUNTS_CACHE: std::cell::RefCell<crate::vc::fast::HashMap<T, bool>> = Default::default();
    static ORDERS_CACHE: std::cell::RefCell<crate::vc::fast::HashMap<T, bool>> = Default::default();
}
/// Terms are numbers of the table: with a new table the questions are others.
pub fn forget() {
    LONG.take();
    CACHE.take();
    ARRAY_CACHE.take();
    COUNTS_CACHE.take();
    ORDERS_CACHE.take();
}

/// The `QLOG` mode of this process, read once.
pub fn qlog() -> &'static str {
    static ON: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    ON.get_or_init(|| std::env::var("QLOG").unwrap_or_default()).as_str()
}
/// Counting, with `QCOUNT=1`: what the search did, not how long it took. Nothing depends on it.
pub fn counting() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("QCOUNT").is_ok())
}
/// The counts of one thread of the search.
#[derive(Default, Clone, Copy)]
pub struct Counts {
    pub questions: usize,
    pub ask_rounds: usize,
    pub repeat_facts: usize,
    pub repeat_all: usize,
    pub long_hits: usize,
    pub open: usize,
    pub pivots: usize,
    pub rows: usize,
    pub entries: usize,
    pub prod: usize,
    pub cert_needed: usize,
    pub cert_given: usize,
    pub certs: usize,
    pub pc_len: usize,
    pub facts_len: usize,
    pub cone_len: usize,
    pub cone_pc: usize,
    pub ring_len: usize,
    pub ring_pc: usize,
    pub dup_questions: usize,
    pub cache_hits: usize,
    pub goal_in_facts: usize,
}
impl Counts {
    fn add(&mut self, o: &Counts) {
        self.questions += o.questions;
        self.ask_rounds += o.ask_rounds;
        self.repeat_facts += o.repeat_facts;
        self.repeat_all += o.repeat_all;
        self.long_hits += o.long_hits;
        self.open += o.open;
        self.pivots += o.pivots;
        self.rows += o.rows;
        self.entries += o.entries;
        self.prod += o.prod;
        self.cert_needed += o.cert_needed;
        self.cert_given += o.cert_given;
        self.certs += o.certs;
        self.pc_len += o.pc_len;
        self.facts_len += o.facts_len;
        self.cone_len += o.cone_len;
        self.cone_pc += o.cone_pc;
        self.ring_len += o.ring_len;
        self.ring_pc += o.ring_pc;
        self.dup_questions += o.dup_questions;
        self.cache_hits += o.cache_hits;
        self.goal_in_facts += o.goal_in_facts;
    }
    fn sub(&self, o: &Counts) -> Counts {
        Counts {
            questions: self.questions - o.questions,
            ask_rounds: self.ask_rounds - o.ask_rounds,
            repeat_facts: self.repeat_facts - o.repeat_facts,
            repeat_all: self.repeat_all - o.repeat_all,
            long_hits: self.long_hits - o.long_hits,
            open: self.open - o.open,
            pivots: self.pivots - o.pivots,
            rows: self.rows - o.rows,
            entries: self.entries - o.entries,
            prod: self.prod - o.prod,
            cert_needed: self.cert_needed - o.cert_needed,
            cert_given: self.cert_given - o.cert_given,
            certs: self.certs - o.certs,
            pc_len: self.pc_len - o.pc_len,
            facts_len: self.facts_len - o.facts_len,
            cone_len: self.cone_len - o.cone_len,
            cone_pc: self.cone_pc - o.cone_pc,
            ring_len: self.ring_len - o.ring_len,
            ring_pc: self.ring_pc - o.ring_pc,
            dup_questions: self.dup_questions - o.dup_questions,
            cache_hits: self.cache_hits - o.cache_hits,
            goal_in_facts: self.goal_in_facts - o.goal_in_facts,
        }
    }
    pub fn show(&self, what: &str) {
        eprintln!(
            "qcount {what} questions={} rounds={} repeat_facts={} repeat_all={} long_hits={} open={} pivots={} rows={} entries={} prod={} certs={} cert_needed={} cert_given={} pc={} facts={} cone={} cone_pc={} ring={} ring_pc={} dup={} cache={} goal_in_facts={}",
            self.questions,
            self.ask_rounds,
            self.repeat_facts,
            self.repeat_all,
            self.long_hits,
            self.open,
            self.pivots,
            self.rows,
            self.entries,
            self.prod,
            self.certs,
            self.cert_needed,
            self.cert_given,
            self.pc_len,
            self.facts_len,
            self.cone_len,
            self.cone_pc,
            self.ring_len,
            self.ring_pc,
            self.dup_questions,
            self.cache_hits,
            self.goal_in_facts
        );
    }
}
thread_local! {
    static COUNT: std::cell::RefCell<Counts> = Default::default();
    /// For each `verify` that is running: its start counts and what the verifies inside it added.
    static STACK: std::cell::RefCell<Vec<(Counts, Counts)>> = Default::default();
}
fn bump(f: impl FnOnce(&mut Counts)) {
    if counting() {
        COUNT.with(|c| f(&mut c.borrow_mut()));
    }
}
/// Start of a counted `verify`: the counts now and an empty account for what runs inside.
pub fn count_begin() {
    if counting() {
        STACK.with(|s| {
            let now = COUNT.with(|c| *c.borrow());
            s.borrow_mut().push((now, Counts::default()));
        });
    }
}
/// End of a counted `verify`: what it and what ran inside it did, in this order.
pub fn count_end() -> (Counts, Counts) {
    if !counting() {
        return (Counts::default(), Counts::default());
    }
    let now = COUNT.with(|c| *c.borrow());
    let (start, inside) = STACK.with(|s| s.borrow_mut().pop().expect("a counted verify"));
    let total = now.sub(&start);
    let own = total.sub(&inside);
    STACK.with(|s| {
        if let Some(top) = s.borrow_mut().last_mut() {
            top.1.add(&total);
        }
    });
    (own, total)
}
/// The counts of this thread from the beginning.
pub fn count_now() -> Counts {
    COUNT.with(|c| *c.borrow())
}
/// Names under which unknowns of a term meet: a constant by its name, a use of a function by the function's name, so
/// that the same function at other places is one name. Bounds, the indices of properties, are no names.
fn cone_keys(t: T, seen: &mut HashSet<T>, out: &mut HashSet<String>) {
    if !seen.insert(t) {
        return;
    }
    let n = node(t);
    match &n.op {
        Op::Const(c) => {
            out.insert(format!("c:{c}"));
        }
        Op::App(f) => {
            out.insert(format!("a:{f}"));
        }
        _ => {}
    }
    for c in n.a.iter() {
        cone_keys(*c, seen, out);
    }
}
fn keys_of(t: T) -> HashSet<String> {
    let mut out = HashSet::default();
    cone_keys(t, &mut HashSet::default(), &mut out);
    out
}
/// How many of `all` and of the facts the goal reaches through common names, in one ring after another:
/// the first ring (what shares a name with the goal itself) and all rings.
fn cone_count(all: &[T], facts: &[T], g: Option<T>) -> (usize, usize, usize, usize) {
    let Some(g) = g else { return (all.len(), facts.len(), all.len(), facts.len()) };
    let mut near = keys_of(g);
    let mut left: Vec<(bool, HashSet<String>)> = all
        .iter()
        .map(|t| (true, keys_of(*t)))
        .chain(facts.iter().map(|t| (false, keys_of(*t))))
        .collect();
    let (mut npc, mut nfact, mut first) = (0, 0, None);
    loop {
        let (hit, rest): (Vec<_>, Vec<_>) = left.into_iter().partition(|(_, k)| k.iter().any(|x| near.contains(x)));
        if hit.is_empty() {
            let (rpc, rfa) = first.unwrap_or((0, 0));
            return (rpc, rfa, npc, nfact);
        }
        for (is_pc, k) in &hit {
            if *is_pc {
                npc += 1;
            } else {
                nfact += 1;
            }
            near.extend(k.iter().cloned());
        }
        if first.is_none() {
            first = Some((npc, nfact));
        }
        left = rest;
    }
}
impl Solver {
    pub fn new(limit: usize, size: usize) -> Solver {
        Solver { facts: vec![], seen: HashSet::default(), asked: 0, total: 0, whole: usize::MAX, limit, size, parts: HashSet::default(), took: 0, note: String::new(), sums: vec![], model: None, prev_facts: vec![], prev_all: vec![], prev_g: None, prev_set: false, seen_questions: HashSet::default() }
    }
    pub fn fact(&mut self, f: T) {
        if !is_true(f) && self.seen.insert(f) {
            self.facts.push(f);
            self.count(f, &mut None);
            if let Some(top) = of_heap(f) {
                self.fact(top);
            }
        }
    }
    /// `Refuted` where the conditions hold together with all facts
    pub fn sat(&mut self, pc: &[T]) -> Ans {
        self.ask(pc, None)
    }
    /// Notes the expressions of a formula, beside those of the facts where a set is given.
    fn count(&mut self, t: T, own: &mut Option<HashSet<T>>) {
        let new = match own {
            Some(own) => !self.parts.contains(&t) && own.insert(t),
            None => self.parts.insert(t),
        };
        if new {
            node(t).a.iter().for_each(|x| self.count(*x, own));
        }
    }
    pub fn prove(&mut self, pc: &[T], g: T) -> Ans {
        self.took = 0;
        if is_true(g) || pc.contains(&g) {
            return Ans::Proved;
        }
        if counting() && self.facts.contains(&g) {
            bump(|c| c.goal_in_facts += 1);
        }
        if self.asked > MOST_CONDITIONS {
            return Ans::Unknown;
        }
        if self.total > self.whole {
            self.note = "the steps of the function".into();
            return Ans::Unknown;
        }
        self.asked += 1;
        let mut own = Some(HashSet::default());
        pc.iter().chain([&g]).for_each(|t| self.count(*t, &mut own));
        let size = self.parts.len() + own.map_or(0, |s| s.len());
        MOST.fetch_max(size, Relaxed);
        JOB_MOST.with(|m| m.set(m.get().max(size)));
        if size > self.size {
            self.note = format!("{size} expressions");
            return Ans::Large;
        }
        self.ask(pc, Some(g))
    }
    /// A sum is an unknown of its own for the search. Values that make a condition false count only when each sum is what the
    /// terms add up to; where one is not, what it is with these bounds is given as a fact and the search goes on.
    fn ask(&mut self, pc: &[T], g: Option<T>) -> Ans {
        let (known, mut pc) = (self.facts.len(), pc.to_vec());
        let mut spent = 0;
        let mut narrow = false;
        let mut answer = Ans::Mixed;
        for round in 0..AGAIN {
            bump(|c| c.ask_rounds += 1);
            let r = self.once(&pc, g);
            spent += self.took;
            if r != Ans::Refuted {
                // Under a bound that nobody gave, only values that were found say something.
                answer = if narrow { Ans::Mixed } else { r };
                break;
            }
            let model = self.model.take().expect("values");
            let (mut wrong, mut wide) = (vec![], vec![]);
            for s in &self.sums {
                let (lo, hi) = (model.ev(s.lo), model.ev(s.hi));
                let (Some(l), Some(h)) = (lo.big().small(), hi.big().small()) else {
                    wide.push(*s);
                    continue;
                };
                if h - l > WIDEST {
                    wide.push(*s);
                    continue;
                }
                let at = |k: i64| replace(s.el, &mut crate::vc::fast::HashMap::from_iter([(s.i, int(k))]));
                let sum = (l..h).fold(int(0), |x, k| add(x, at(k)));
                if model.ev(sum) != model.ev(s.is) {
                    wrong.push(imp(and(vec![eq(s.lo, int(l)), eq(s.hi, int(h))]), eq(s.is, sum)));
                }
            }
            if wrong.is_empty() && wide.is_empty() {
                // The evaluator has the last word: the values must make every fact true and the goal not true,
                // computed exactly. What it does not confirm is not decided, never refuted.
                let confirmed = pc.iter().chain(self.facts.iter()).all(|f| model.truth(*f))
                    && g.map_or(true, |g| !model.truth(g));
                answer = if confirmed { r } else { Ans::Mixed };
                break;
            }
            self.facts.extend(wrong);
            if !narrow && (!wide.is_empty() || round > 3) {
                // Small parts at the begin of the arrays: there each sum is what a few terms add up to.
                narrow = true;
                for s in self.sums.clone() {
                    let at = |k: i64| replace(s.el, &mut crate::vc::fast::HashMap::from_iter([(s.i, int(k))]));
                    pc.extend([le(int(0), s.lo), le(s.lo, int(SMALL)), le(s.hi, int(SMALL))]);
                    for (l, h) in (0..=SMALL).flat_map(|l| (l..=SMALL).map(move |h| (l, h))) {
                        let sum = (l..h).fold(int(0), |x, k| add(x, at(k)));
                        self.facts.push(imp(and(vec![eq(s.lo, int(l)), eq(s.hi, int(h))]), eq(s.is, sum)));
                    }
                }
            }
        }
        self.facts.truncate(known);
        self.took = spent;
        answer
    }
    fn once(&mut self, pc: &[T], g: Option<T>) -> Ans {
        QUERIES.fetch_add(1, Relaxed);
        JOB_QUERIES.with(|q| q.set(q.get() + 1));
        bump(|c| c.questions += 1);
        let t = std::time::Instant::now();
        let mut all = pc.to_vec();
        pc.iter().for_each(|t| tops(*t, &mut all));
        let pc = &all[..];
        let key = (all.clone(), g, self.facts.clone(), self.limit);
        if counting() {
            let dup = !self.seen_questions.insert(key.clone());
            bump(|c| c.dup_questions += usize::from(dup));
            let (same_facts, same_all) = (self.prev_set && self.prev_facts == self.facts, self.prev_set && self.prev_all == all && self.prev_g == g && self.prev_facts == self.facts);
            let (rpc, rfa, cpc, cfa) = cone_count(&all, &self.facts, g);
            let (plen, flen) = (all.len(), self.facts.len());
            bump(|c| {
                c.repeat_facts += usize::from(same_facts);
                c.repeat_all += usize::from(same_all);
                c.pc_len += plen;
                c.facts_len += flen;
                c.cone_pc += cpc;
                c.cone_len += cfa;
                c.ring_pc += rpc;
                c.ring_len += rfa;
            });
            self.prev_facts = self.facts.clone();
            self.prev_all = all.clone();
            self.prev_g = g;
            self.prev_set = true;
        }
        if let Some(old) = LONG.with_borrow(|x| x.get(&key).cloned()) {
            bump(|c| c.long_hits += 1);
            (self.took, self.note) = old;
            return Ans::Unknown;
        }
        if let Some((ans, took, note, model)) = CACHE.with_borrow(|x| {
            x.get(&key)
                .map(|(a, tk, n, m)| (*a, *tk, n.clone(), m.as_ref().map(|mm| mm.fork())))
        }) {
            bump(|c| c.cache_hits += 1);
            self.took = took;
            self.total += took;
            self.note = note;
            self.model = model;
            return ans;
        }
        let mut d = Dec::new(self.limit);
        if let Some(g) = g {
            d.give(not(g));
        }
        for t in pc {
            d.give(*t);
        }
        let e = d.run(&self.facts);
        if counting() {
            let (rows, entries) = d.sx.shape();
            let (open, pivots, prod) = (d.open_calls, d.sx.pivots, d.prod_calls);
            bump(|c| {
                c.open += open;
                c.pivots += pivots;
                c.rows += rows;
                c.entries += entries;
                c.prod += prod;
            });
        }
        self.took = d.spent();
        self.total += self.took;
        self.note = d.note.clone();
        self.model = d.model.take();
        let (w, n) = (self.took, d.given.len());
        let parts = d.steps_done.clone();
        let qlog = qlog();
        let ks = if qlog == "3" && e == End::Steps { d.kinds() } else { String::new() };
        let gs = if qlog == "2" { d.given.clone() } else { vec![] };
        let given: Option<HashSet<T>> = if e == End::Holds || !qlog.is_empty() {
            Some(g.map(not).into_iter().chain(pc.iter().copied()).chain(self.facts.iter().copied()).collect())
        } else {
            None
        };
        let r = match e {
            End::Holds => {
                let p = d.proof();
                audit::certificate(&p);
                let t = cert::Checker::run(&p).unwrap_or_else(|e| panic!("the certificate fails: {e}"));
                if counting() {
                    let (needed, given_n) = (t.from.len(), given.as_ref().map_or(0, HashSet::len));
                    bump(|c| {
                        c.certs += 1;
                        c.cert_needed += needed;
                        c.cert_given += given_n;
                    });
                }
                if let Some(x) = t.from.iter().find(|x| !given.as_ref().expect("given for Holds").contains(x)) {
                    panic!("a condition that nobody gave: {}", tshow(*x));
                }
                Ans::Proved
            }
            End::False if two_kinds(g, pc, &self.facts) => Ans::Mixed,
            End::False => Ans::Refuted,
            End::Form => Ans::Form,
            End::Mixed => Ans::Mixed,
            End::Steps => {
                LONG.with_borrow_mut(|x| x.insert(key.clone(), (self.took, self.note.clone())));
                Ans::Unknown
            }
        };
        if matches!(r, Ans::Proved | Ans::Refuted) {
            let m = if r == Ans::Refuted { self.model.as_ref().map(|mm| mm.fork()) } else { None };
            CACHE.with_borrow_mut(|x| x.insert(key, (r, self.took, self.note.clone(), m)));
        }
        if !qlog.is_empty() {
            let s = t.elapsed().as_secs_f32();
            if s > 0.0005 || matches!(r, Ans::Unknown | Ans::Form | Ans::Mixed) {
                eprintln!(
                    "   question {r:?} {e:?} {s:.4} s, {w} steps {} {} {} {}, {n} given of {}: {} {}",
                    parts.literals,
                    parts.coefficients,
                    parts.terms,
                    parts.pairs,
                    given.as_ref().map_or(0, HashSet::len),
                    self.note,
                    g.map_or(String::new(), tshow).chars().take(300).collect::<String>()
                );
                if !ks.is_empty() {
                    eprintln!("{ks}");
                }
                for g in gs {
                    eprintln!("        {}", tshow(g));
                }
            }
        }
        r
    }
}
/// Do facts about the arrays of the goal say something of their order and something of their contents as a whole? The
/// contents are an unknown of their own here, so values that were found prove nothing then.
fn arrays_of(t: T) -> HashSet<String> {
    let mut all = vec![];
    unknowns(t, &mut HashSet::default(), &mut all);
    all.into_iter()
        .filter_map(|x| match &node(x).op {
            Op::Const(n) => n.strip_prefix("elements ").map(|b| format!("{b}[]")),
            Op::App(n) if n.ends_with("[]") => Some(n.to_string()),
            _ => None,
        })
        .collect()
}
fn cached_arrays(t: T) -> HashSet<String> {
    if let Some(x) = ARRAY_CACHE.with_borrow(|x| x.get(&t).cloned()) {
        return x;
    }
    let x = arrays_of(t);
    ARRAY_CACHE.with_borrow_mut(|c| c.insert(t, x.clone()));
    x
}
fn cached_counts(t: T) -> bool {
    if let Some(x) = COUNTS_CACHE.with_borrow(|x| x.get(&t).copied()) {
        return x;
    }
    let x = counts(t);
    COUNTS_CACHE.with_borrow_mut(|c| c.insert(t, x));
    x
}
fn cached_orders(t: T) -> bool {
    if let Some(x) = ORDERS_CACHE.with_borrow(|x| x.get(&t).copied()) {
        return x;
    }
    let x = orders(t);
    ORDERS_CACHE.with_borrow_mut(|c| c.insert(t, x));
    x
}
fn two_kinds(g: Option<T>, pc: &[T], facts: &[T]) -> bool {
    let Some(g) = g else { return false };
    let mut open: Vec<(T, HashSet<String>)> = pc.iter().chain(facts).map(|t| (*t, cached_arrays(*t))).collect();
    let (mut near, mut kinds) = (cached_arrays(g), (cached_counts(g), cached_orders(g)));
    loop {
        let (hit, rest): (Vec<_>, Vec<_>) = open.into_iter().partition(|(_, a)| a.iter().any(|x| near.contains(x)));
        if hit.is_empty() {
            return kinds.0 && kinds.1;
        }
        for (t, a) in hit {
            if !(kinds.0 && kinds.1) {
                kinds = (kinds.0 || cached_counts(t), kinds.1 || cached_orders(t));
            }
            near.extend(a);
        }
        open = rest;
    }
}
/// Does the term, or a part of it, have the property? Each part is looked at once.
fn within(t: T, p: &dyn Fn(&Op) -> bool, seen: &mut HashSet<T>) -> bool {
    let n = node(t);
    seen.insert(t) && (p(&n.op) || n.a.iter().any(|x| within(*x, p, seen)))
}
fn counts(t: T) -> bool {
    within(t, &|o| matches!(o, Op::Const(c) if c.starts_with("elements ")), &mut HashSet::default())
}
fn orders(t: T) -> bool {
    within(t, &|o| matches!(o, Op::All(v) if v.len() == 2), &mut HashSet::default())
}

fn tops(t: T, all: &mut Vec<T>) {
    let n = node(t);
    match n.op {
        Op::And => n.a.iter().for_each(|x| tops(*x, all)),
        _ => all.extend(of_heap(t)),
    }
}

/// `forall i in 1 ..< h: x(i) <= x((i - 1) / 2)` says of every `i` up to `h` that `x(i) <= x(0)`, since the place above is
/// a smaller one until it is 0; the same with `>=`.
fn of_heap(f: T) -> Option<T> {
    let n = node(f);
    let Op::All(vs) = &n.op else { return None };
    let [v] = vs[..] else { return None };
    let body = node(n.a[0]);
    let (Op::Or, [guard, x]) = (&body.op, &body.a[..]) else { return None };
    let within = node(*guard);
    let range = node(*within.a.first().filter(|_| within.op == Op::Not)?);
    let (Op::And, [low, high]) = (&range.op, &range.a[..]) else { return None };
    let at = |t: T, by: T| replace(t, &mut crate::vc::fast::HashMap::from_iter([(v, by)]));
    let below = node(*node(*high).a.first().filter(|_| node(*high).op == Op::Not)?);
    let (Op::Le, [end, i]) = (&below.op, &below.a[..]) else { return None };
    if *low != le(int(1), v) || *i != v || at(*end, int(0)) != *end {
        return None;
    }
    let y = node(*x);
    let (Op::Le, [a, b]) = (&y.op, &y.a[..]) else { return None };
    let above = div(sub(v, int(1)), int(2));
    let first = if at(*a, above) == *b {
        le(*a, at(*a, int(0)))
    } else if at(*b, above) == *a {
        le(at(*b, int(0)), *b)
    } else {
        return None;
    };
    Some(forall(vec![v], or(vec![*guard, first])))
}
