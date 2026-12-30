//! The conditions of one body: values with unknowns are carried through it, ways that meet are joined, and every condition is decided at its place.
mod written;
mod call;
mod expr;
mod loops;
mod place;
mod stmt;
mod value;
mod whole;
pub use value::may_be_nan;
use crate::vc::fast::{HashMap, HashSet};
use super::{prog::*, solve::*, step::{CLAUSE_STEPS, FUNCTION_STEPS}, term::*, value::*, walk::*, word};
use std::{
    cell::RefCell,
    rc::Rc,
    sync::Arc,
};
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Out {
    Proved,
    Inferred,
    Refuted,
    Unknown,
    /// More of a product than the clauses know.
    Form,
    /// Facts of two kinds.
    Mixed,
    /// More expressions than the policy allows.
    Large,
    Unmodelled,
}
#[derive(Clone)]
pub struct Ob {
    pub d: usize,
    pub kind: &'static str,
    pub l: i64,
    pub r: Out,
    pub what: String,
    pub note: String,
    /// What the decision took.
    pub steps: usize,
    /// It speaks only of variables of `for` and of what the function was given.
    pub given: bool,
    /// Structure read from the goal where proved or inferred, for the
    /// emitter; empty where the goal was not decided or not read.
    pub facts: Vec<crate::pass::Fact>,
}
#[derive(Clone)]
pub enum Entry {
    Gen(Str),
    Arg(usize, Vec<Str>),
    /// An end of the type a parameter stands for: 0 smallest, 1 largest, 2 width.
    Ends(Str, u8),
}
/// A call of a parameter of the function, with the values and facts there: what a function
/// given for that parameter owes is decided at the calls that give it, with these.
#[derive(Clone)]
pub struct Through {
    pub key: Str,
    pub args: Vec<Val>,
    pub pc: Vec<T>,
}
#[derive(Default)]
pub struct Done {
    pub inferred: Vec<T>,
    pub entry: HashMap<T, Entry>,
    pub ends: Vec<(i64, bool)>,
    pub through: Vec<Through>,
    /// Every loop was unrolled to its literal bound (see Vc::full_unroll).
    pub full_unroll: bool,
}
/// What a function verified as a job said, as structures without a table: as a callee it is taken from here,
/// built into the table at hand, with the conditions and steps it had there. A function is verified as a job
/// from an empty table, so what is taken here is the same on every thread and in every job; what would be
/// verified in the middle of a job keeps its steps of that job, as before, and stores nothing.
struct Template {
    inferred: Vec<super::term::Shape>,
    /// The entry of a function, with names as owned text so that a template can go to another thread.
    entry: Vec<(super::term::Shape, EntryText)>,
    ends: Vec<(i64, bool)>,
    /// Only the conditions of the function itself: those of what it calls are taken when the caller reaches
    /// them, or are already its own job's.
    obs: Vec<Ob>,
    kept: Vec<(usize, usize, i64)>,
    asked: usize,
    total: usize,
}
/// An `Entry` with owned text.
#[derive(Clone)]
enum EntryText {
    Gen(String),
    Arg(usize, Vec<String>),
    Ends(String, u8),
}
impl From<&Entry> for EntryText {
    fn from(e: &Entry) -> EntryText {
        match e {
            Entry::Gen(g) => EntryText::Gen(g.to_string()),
            Entry::Arg(i, path) => EntryText::Arg(*i, path.iter().map(|s| s.to_string()).collect()),
            Entry::Ends(g, k) => EntryText::Ends(g.to_string(), *k),
        }
    }
}
impl From<&EntryText> for Entry {
    fn from(e: &EntryText) -> Entry {
        match e {
            EntryText::Gen(g) => Entry::Gen(g.as_str().into()),
            EntryText::Arg(i, path) => Entry::Arg(*i, path.iter().map(|s| s.as_str().into()).collect()),
            EntryText::Ends(g, k) => Entry::Ends(g.as_str().into(), *k),
        }
    }
}
thread_local! {
    /// Templates stored by this thread for the group it is running, on top of the pending map.
    static IMMEDIATE: std::cell::RefCell<HashMap<usize, std::sync::Arc<Template>>> = Default::default();
}
/// The templates of one run, one store for all its threads: a new run numbers its functions anew, and runs
/// beside each other (the test files) must not see each other's templates. A template is stored into the
/// pending map and becomes visible only at `commit`, between rounds: what a round sees does not depend on
/// which thread finished first.
pub struct Templates {
    visible: std::sync::Mutex<HashMap<usize, std::sync::Arc<Template>>>,
    pending: std::sync::Mutex<HashMap<usize, std::sync::Arc<Template>>>,
    /// Templates replayed from the store, still as bytes: most are never asked for,
    /// because their callers are replayed too. Decoded on the first real ask.
    deferred: std::sync::Mutex<HashMap<usize, std::sync::Arc<Vec<u8>>>>,
    /// `GAB_NO_TEMPLATES=1` turns the reuse off: every callee is verified at its call.
    off: bool,
}
impl Templates {
    pub fn new() -> Templates {
        Templates {
            visible: Default::default(),
            pending: Default::default(),
            deferred: Default::default(),
            off: std::env::var("GAB_NO_TEMPLATES").is_ok_and(|v| v != "0"),
        }
    }
    fn get(&self, d: usize) -> Option<std::sync::Arc<Template>> {
        if self.off {
            return None;
        }
        // This thread's own stored or repaired template for its group
        // stands before the committed one: a repair must count for the
        // jobs that follow in the same group (speed8 point 3).
        let v = IMMEDIATE.with(|m| m.borrow().get(&d).cloned());
        let v = v.or_else(|| self.visible.lock().expect("templates").get(&d).cloned());
        if v.is_some() {
            return v;
        }
        // Asked for at last: decode the stored bytes and put the template where a
        // run of `d` would have put it. The bytes stay: taking them out would
        // leave a second caller in another group with no template at all,
        // by scheduling alone.
        let blob = self.deferred.lock().expect("templates").get(&d).cloned()?;
        match decode_template(&blob) {
            Some(t) => {
                self.store(d, t);
                self.get(d)
            }
            None => None,
        }
    }
    fn store(&self, d: usize, t: Template) {
        if self.off {
            return;
        }
        let t = std::sync::Arc::new(t);
        IMMEDIATE.with(|m| {
            m.borrow_mut().entry(d).or_insert_with(|| t.clone());
        });
        self.pending.lock().expect("templates").entry(d).or_insert(t);
    }
    /// Replace the obligations of a stored template: a complete unrolled
    /// round proved one the abstract round refuted, and callers must not
    /// replay the refusal from the template.
    pub fn repair(&self, d: usize, obs: Vec<Ob>) {
        if self.off {
            return;
        }
        let Some(t) = self.get(d) else { return };
        let t2 = std::sync::Arc::new(Template {
            inferred: t.inferred.clone(),
            entry: t.entry.clone(),
            ends: t.ends.clone(),
            obs,
            kept: t.kept.clone(),
            asked: t.asked,
            total: t.total,
        });
        IMMEDIATE.with(|m| {
            m.borrow_mut().insert(d, t2.clone());
        });
        self.pending.lock().expect("templates").insert(d, t2.clone());
        // Not into the visible map: that map is read by every group of the
        // round alike, and a repair landing there mid-round makes the
        // answer depend on which thread finished first. The repair counts
        // at once for its own group (the immediate map above) and for the
        // next round at `commit`.
        self.deferred.lock().expect("templates").remove(&d);
    }
    /// Forget what this thread stored for its group: another group on this thread must not see it, because
    /// which thread takes a group is decided by timing. Inside a group the jobs run one after another on
    /// one thread, so what is stored there is seen in the same order on every run.
    pub fn clear_immediate(&self) {
        IMMEDIATE.with(|m| m.borrow_mut().clear());
    }
    pub fn commit(&self) {
        let mut pending = self.pending.lock().expect("templates");
        let mut visible = self.visible.lock().expect("templates");
        for (d, t) in pending.drain() {
            // A repaired template in the pending map replaces the committed
            // one; a first store for a new function commits beside it.
            visible.insert(d, t);
        }
    }
    /// The template of `d` as bytes, for the store of answers: a replayed job must leave
    /// the same template behind as the run it stands for, or its callers would not find it.
    pub fn encoded(&self, d: usize) -> Option<Vec<u8>> {
        if let Some(b) = self.deferred.lock().expect("templates").get(&d) {
            return Some((**b).clone());
        }
        self.get(d).map(|t| encode_template(&t))
    }
    /// Keeps a stored template as bytes where a run of `d` would have put the template,
    /// to be decoded only when a caller that is really run asks for it.
    pub fn defer(&self, d: usize, blob: std::sync::Arc<Vec<u8>>) {
        if self.off {
            return;
        }
        self.deferred.lock().expect("templates").entry(d).or_insert(blob);
    }
}

/// The kinds a condition can carry, as static text for a template read back.
const KINDS: [&str; 27] = [
    "apart", "assert", "conform", "conversion", "division", "ensures", "ensures else", "index", "invariant", "jobs",
    "lanes", "loop pass", "loop start", "measure", "model", "out", "overflow", "range", "requires", "shift", "size",
    "unwritten", "value-leaked", "written", "clause", "copy", "value",
];

fn kind_of(s: &str) -> &'static str {
    if let Some(k) = KINDS.iter().find(|k| **k == s) {
        return k;
    }
    Box::leak(s.to_string().into_boxed_str())
}

fn out_tag(o: Out) -> u8 {
    match o {
        Out::Proved => 0,
        Out::Inferred => 1,
        Out::Refuted => 2,
        Out::Unknown => 3,
        Out::Form => 4,
        Out::Mixed => 5,
        Out::Large => 6,
        Out::Unmodelled => 7,
    }
}
fn out_of(t: u8) -> Option<Out> {
    Some(match t {
        0 => Out::Proved,
        1 => Out::Inferred,
        2 => Out::Refuted,
        3 => Out::Unknown,
        4 => Out::Form,
        5 => Out::Mixed,
        6 => Out::Large,
        7 => Out::Unmodelled,
        _ => return None,
    })
}

fn sort_tag(s: Sort) -> u8 {
    match s {
        Sort::Int => 0,
        Sort::Bool => 1,
        Sort::V => 2,
    }
}
fn sort_of(t: u8) -> Option<Sort> {
    Some(match t {
        0 => Sort::Int,
        1 => Sort::Bool,
        2 => Sort::V,
        _ => return None,
    })
}

fn put_name(out: &mut Vec<u8>, s: &str) {
    out.extend((s.len() as u32).to_le_bytes());
    out.extend(s.as_bytes());
}
fn put_shape(out: &mut Vec<u8>, s: &Shape) {
    match s {
        Shape::Num(b) => {
            out.push(0);
            put_name(out, &b.text());
        }
        Shape::Tru(x) => {
            out.push(1);
            out.push(u8::from(*x));
        }
        Shape::Const(c, so) => {
            out.push(2);
            put_name(out, c);
            out.push(sort_tag(*so));
        }
        Shape::Bound(i, so) => {
            out.push(3);
            out.extend(i.to_le_bytes());
            out.push(sort_tag(*so));
        }
        Shape::App(f, so, a) => {
            out.push(4);
            put_name(out, f);
            out.push(sort_tag(*so));
            out.extend((a.len() as u32).to_le_bytes());
            for x in a {
                put_shape(out, x);
            }
        }
        Shape::Add(x, y) => {
            out.push(5);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Mul(x, y) => {
            out.push(6);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Div(x, y) => {
            out.push(7);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Mod(x, y) => {
            out.push(8);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Le(x, y) => {
            out.push(9);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Eq(x, y) => {
            out.push(10);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::Not(x) => {
            out.push(11);
            put_shape(out, x);
        }
        Shape::And(a) => {
            out.push(12);
            out.extend((a.len() as u32).to_le_bytes());
            for x in a {
                put_shape(out, x);
            }
        }
        Shape::Or(a) => {
            out.push(13);
            out.extend((a.len() as u32).to_le_bytes());
            for x in a {
                put_shape(out, x);
            }
        }
        Shape::Ite(c, x, y) => {
            out.push(14);
            put_shape(out, c);
            put_shape(out, x);
            put_shape(out, y);
        }
        Shape::All(a, x) => {
            out.push(15);
            out.extend((a.len() as u32).to_le_bytes());
            for v in a {
                put_shape(out, v);
            }
            put_shape(out, x);
        }
    }
}

fn encode_template(t: &Template) -> Vec<u8> {
    let mut out = vec![];
    out.extend((t.inferred.len() as u32).to_le_bytes());
    for s in &t.inferred {
        put_shape(&mut out, s);
    }
    out.extend((t.entry.len() as u32).to_le_bytes());
    for (s, e) in &t.entry {
        put_shape(&mut out, s);
        match e {
            EntryText::Gen(g) => {
                out.push(0);
                put_name(&mut out, g);
            }
            EntryText::Arg(i, path) => {
                out.push(1);
                out.extend((*i as u32).to_le_bytes());
                out.extend((path.len() as u32).to_le_bytes());
                for n in path {
                    put_name(&mut out, n);
                }
            }
            EntryText::Ends(g, k) => {
                out.push(2);
                put_name(&mut out, g);
                out.push(*k);
            }
        }
    }
    out.extend((t.ends.len() as u32).to_le_bytes());
    for (l, dead) in &t.ends {
        out.extend(l.to_le_bytes());
        out.push(u8::from(*dead));
    }
    out.extend((t.obs.len() as u32).to_le_bytes());
    for b in &t.obs {
        out.extend((b.d as u64).to_le_bytes());
        put_name(&mut out, b.kind);
        out.extend(b.l.to_le_bytes());
        out.push(out_tag(b.r));
        put_name(&mut out, &b.what);
        put_name(&mut out, &b.note);
        out.extend((b.steps as u64).to_le_bytes());
        out.push(u8::from(b.given));
    }
    out.extend((t.kept.len() as u32).to_le_bytes());
    for (a, c, l) in &t.kept {
        out.extend((*a as u64).to_le_bytes());
        out.extend((*c as u64).to_le_bytes());
        out.extend(l.to_le_bytes());
    }
    out.extend((t.asked as u64).to_le_bytes());
    out.extend((t.total as u64).to_le_bytes());
    out
}

struct Bytes<'a> {
    b: &'a [u8],
    at: usize,
}
impl<'a> Bytes<'a> {
    fn left(&self) -> usize {
        self.b.len() - self.at
    }
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let s = self.b.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn name(&mut self) -> Option<String> {
        let n = self.u32()? as usize;
        Some(std::str::from_utf8(self.take(n)?).ok()?.to_string())
    }
    fn shape(&mut self) -> Option<Shape> {
        let tag = self.u8()?;
        Some(match tag {
            0 => Shape::Num(super::big::Big::parse(&self.name()?)?),
            1 => Shape::Tru(self.u8()? != 0),
            2 => {
                let c = self.name()?;
                Shape::Const(c, sort_of(self.u8()?)?)
            }
            3 => {
                let i = self.u32()?;
                Shape::Bound(i, sort_of(self.u8()?)?)
            }
            4 => {
                let f = self.name()?;
                let so = sort_of(self.u8()?)?;
                let n = self.u32()? as usize;
                if n > self.left() {
                    return None;
                }
                let mut a = Vec::with_capacity(n);
                for _ in 0..n {
                    a.push(self.shape()?);
                }
                Shape::App(f, so, a)
            }
            5 => Shape::Add(Box::new(self.shape()?), Box::new(self.shape()?)),
            6 => Shape::Mul(Box::new(self.shape()?), Box::new(self.shape()?)),
            7 => Shape::Div(Box::new(self.shape()?), Box::new(self.shape()?)),
            8 => Shape::Mod(Box::new(self.shape()?), Box::new(self.shape()?)),
            9 => Shape::Le(Box::new(self.shape()?), Box::new(self.shape()?)),
            10 => Shape::Eq(Box::new(self.shape()?), Box::new(self.shape()?)),
            11 => Shape::Not(Box::new(self.shape()?)),
            12 | 13 => {
                let n = self.u32()? as usize;
                if n > self.left() {
                    return None;
                }
                let mut a = Vec::with_capacity(n);
                for _ in 0..n {
                    a.push(self.shape()?);
                }
                if tag == 12 { Shape::And(a) } else { Shape::Or(a) }
            }
            14 => Shape::Ite(Box::new(self.shape()?), Box::new(self.shape()?), Box::new(self.shape()?)),
            15 => {
                let n = self.u32()? as usize;
                if n > self.left() {
                    return None;
                }
                let mut a = Vec::with_capacity(n);
                for _ in 0..n {
                    a.push(self.shape()?);
                }
                Shape::All(a, Box::new(self.shape()?))
            }
            _ => return None,
        })
    }
}

fn decode_template(blob: &[u8]) -> Option<Template> {
    let mut r = Bytes { b: blob, at: 0 };
    let n = r.u32()? as usize;
    if n > r.left() {
        return None;
    }
    let mut inferred = Vec::with_capacity(n);
    for _ in 0..n {
        inferred.push(r.shape()?);
    }
    let n = r.u32()? as usize;
    if n > r.left() / 5 {
        return None;
    }
    let mut entry = Vec::with_capacity(n);
    for _ in 0..n {
        let s = r.shape()?;
        let e = match r.u8()? {
            0 => EntryText::Gen(r.name()?),
            1 => {
                let i = r.u32()? as usize;
                let c = r.u32()? as usize;
                let mut path = Vec::with_capacity(c);
                for _ in 0..c {
                    path.push(r.name()?);
                }
                EntryText::Arg(i, path)
            }
            2 => {
                let g = r.name()?;
                EntryText::Ends(g, r.u8()?)
            }
            _ => return None,
        };
        entry.push((s, e));
    }
    let n = r.u32()? as usize;
    if n > r.left() / 9 {
        return None;
    }
    let mut ends = Vec::with_capacity(n);
    for _ in 0..n {
        let l = r.i64()?;
        ends.push((l, r.u8()? != 0));
    }
    let n = r.u32()? as usize;
    if n > r.left() / 25 {
        return None;
    }
    let mut obs = Vec::with_capacity(n);
    for _ in 0..n {
        let d = r.u64()? as usize;
        let kind = kind_of(&r.name()?);
        let l = r.i64()?;
        let rr = out_of(r.u8()?)?;
        let what = r.name()?;
        let note = r.name()?;
        let steps = r.u64()? as usize;
        let given = r.u8()? != 0;
        obs.push(Ob { d, kind, l, r: rr, what, note, steps, given, facts: vec![] });
    }
    let n = r.u32()? as usize;
    if n > r.left() / 24 {
        return None;
    }
    let mut kept = Vec::with_capacity(n);
    for _ in 0..n {
        let a = r.u64()? as usize;
        let c = r.u64()? as usize;
        let l = r.i64()?;
        kept.push((a, c, l));
    }
    let asked = r.u64()? as usize;
    let total = r.u64()? as usize;
    if r.left() != 0 {
        return None;
    }
    Some(Template { inferred, entry, ends, obs, kept, asked, total })
}
#[derive(Default)]
pub struct Shared {
    pub done: HashMap<usize, Rc<Done>>,
    pub busy: HashSet<usize>,
    /// Functions that were called while they are verified: they call themselves, through whatever way.
    pub circle: HashSet<usize>,
    pub obs: Vec<Ob>,
    pub sets: Sets,
    pub ways: Vec<(String, usize)>,
    /// The time of a function without those it calls, and the steps of all its conditions.
    pub own: crate::vc::fast::HashMap<usize, (f32, usize)>,
    pub queries: usize,
    /// Calls between functions with a measure that keep it, by the two functions and the place; from the type of a
    /// function to one of its values there is no place.
    pub kept: Vec<(usize, usize, i64)>,
    reach: HashMap<usize, HashSet<usize>>,
    /// Entry conditions of the functions walked, by declaration: what holds
    /// at every place of the function (its clauses and parameter bounds),
    /// read from the seeded path conditions when the walk begins.
    pub entry_facts: Vec<(usize, Vec<crate::pass::Fact>)>,
}
pub struct Opt {
    pub limit: usize,
    pub verbose: bool,
    pub join: bool,
    /// The templates of this run.
    pub templates: std::sync::Arc<Templates>,
}
struct LoopSt {
    /// How many `defer` blocks stand around the loop.
    defers: usize,
    label: Option<Str>,
    brk: Vec<St>,
    cont: Vec<St>,
    bp: Vec<u32>,
    cp: Vec<u32>,
    /// The roots the loop changes, whose invariants the head assumes whole: owed at the end of each pass and at `break` and `continue`.
    owed: Vec<Str>,
}
pub struct Touch {
    pub root: String,
    pub r: Vec<Option<(T, T)>>,
    pub pc: Vec<T>,
    pub w: bool,
    pub l: i64,
    pub g: bool,
}
/// What a pass does to the arrays that were there before its loop.
pub struct Passes {
    meets: Meets,
    outside: HashSet<Str>,
    did: Vec<(Str, Vec<Reg>, Vec<T>, bool, i64)>,
}
pub struct Gm {
    pub root: String,
    pub i: T,
    pub pc: Vec<T>,
    pub w: bool,
    pub l: i64,
    pub phase: u32,
    pub rng: Option<T>,
    /// The lanes of the group do it together, as one access.
    pub one: bool,
}
/// The array, the text of the body, and what the body gives for a place without a name.
type SumKey = (String, T);

pub struct Vc {
    pub p: Arc<Prog>,
    pub d: usize,
    pub o: Rc<Opt>,
    pub sh: Rc<RefCell<Shared>>,
    pub so: Solver,
    bound: Vec<T>,
    pub q: u32,
    /// Whether the body that stands for the value of a call is one of the program and none of a clause.
    pub runs: bool,
    ufs: HashSet<(usize, String)>,
    keep: Vec<Val>,
    pub entry: HashMap<T, Entry>,
    /// The variables of `for`.
    pub counted: HashSet<T>,
    pub inferred: Vec<T>,
    /// What each inferred condition was before it was left to the callers.
    was: Vec<Out>,
    through: Vec<Through>,
    through_seen: HashSet<String>,
    loops: Vec<LoopSt>,
    /// The `defer` blocks of the blocks around, the last one behind, and whether each runs on a failure alone.
    defers: Vec<(Blk, bool)>,
    /// Sums that were asked for, and the sums before a place, by which those over parts are compared.
    sums: HashMap<(SumKey, T, T), T>,
    prefixes: HashMap<SumKey, Vec<(T, T)>>,
    pub touch: Vec<Touch>,
    /// The loops around whose passes run at the same time.
    passes: Vec<Passes>,
    /// The arguments of a job are looked at.
    starting: bool,
    pub gt: Vec<Gm>,
    /// Names of memory that belongs to the whole group: its part of an array, a parameter that all lanes give alike.
    grouped: HashMap<Str, String>,
    phase: u32,
    /// Counters of loops that no pass leaves early.
    counters: HashSet<T>,
    /// What a call says of its result and what holds behind a loop: true in every lane that comes there, so no
    /// condition of what follows.
    given: HashSet<T>,
    pub edges: Vec<(u32, u32)>,
    pub ends: Vec<(i64, bool)>,
    depth: u32,
    /// The recursive functions whose bodies are being taken once.
    taken: Vec<usize>,
    deep: u32,
    pub fail: Option<(St, Val)>,
    pub top: St,
    /// The lines of the platform that the function selects by `needs`.
    pub selected: Vec<Str>,
    over: Option<(String, Val)>,
    aw: HashSet<*const E>,
    inl: bool,
    pub unroll: bool,
    /// Every loop of this function was unrolled to its literal bound, so
    /// the exploration reached every way (no way was generalised away).
    pub full_unroll: bool,
    never: bool,
    /// The clauses whose own steps were added to those of the function.
    granted: HashSet<*const E>,
    /// Guards around that somebody else may wait for.
    under: usize,
    cb: Bind,
    tick: HashMap<T, Vec<(Str, Val)>>,
}
pub fn bad<X>(s: impl Into<String>) -> R<X> {
    Err(s.into())
}
fn elems(a: &Rc<super::value::Arr>) -> T {
    match &a.of {
        super::value::Of::Choice(c, x, y) => ite(*c, elems(x), elems(y)),
        _ => cst(&format!("elements {}", a.base), Sort::V),
    }
}
pub fn cx_ty(n: &str, p: &Prog) -> Option<Ty> {
    Some(Arc::new(Tk::N(n.into(), vec![], p.core(n), None)))
}
fn ptr(v: &Val) -> usize {
    match v {
        Val::Rec(r) => Rc::as_ptr(r) as *const u8 as usize,
        Val::Uni(r) => Rc::as_ptr(r) as *const u8 as usize,
        Val::Arr(r) => Rc::as_ptr(r) as *const u8 as usize,
        _ => 0,
    }
}
fn obj(s: &str, ty: Option<Ty>) -> Val {
    Val::Obj(cst(s, Sort::V), ty)
}
fn vec_of(t: &Option<Ty>) -> Option<(Ty, Ty)> {
    let t = deref(t.as_ref()?);
    if let Tk::N(n, a, ..) = &*t {
        if &**n == "vec" && a.len() == 2 {
            return Some((a[0].clone(), a[1].clone()));
        }
    }
    None
}
fn is_group(t: &Option<Ty>) -> bool {
    t.as_ref().map_or(false, |t| ntype(&deref(t)) == "group_memory")
}
fn some(t: &Ty) -> Option<Ty> {
    Some(t.clone())
}
impl Out {
    /// The worse of two answers for one place counts.
    pub fn rank(self) -> u8 {
        match self {
            Out::Proved => 0,
            Out::Inferred => 1,
            Out::Unmodelled => 2,
            Out::Unknown | Out::Large | Out::Form | Out::Mixed => 3,
            Out::Refuted => 4,
        }
    }
}
/// The facts a proved goal states, read from its term: conjuncts split,
/// equalities, bounds, difference and multiples kept; anything else
/// stands whole as `Holds`. Reading only: no new search, and nothing is
/// stated of a goal that was not proved or inferred.
fn facts_of(g: T) -> Vec<crate::pass::Fact> {
    use crate::pass::Fact;
    let n = node(g);
    match &n.op {
        Op::And => n.a.iter().flat_map(|&c| facts_of(c)).collect(),
        Op::Eq => {
            let (a, b) = (n.a[0], n.a[1]);
            for (m, z) in [(a, b), (b, a)] {
                let mn = node(m);
                if matches!(mn.op, Op::Mod) && matches!(&node(z).op, Op::Num(b) if b.text() == "0") {
                    return vec![Fact::Multiple(tshow(mn.a[0]), tshow(mn.a[1]))];
                }
            }
            vec![Fact::Eq(tshow(a), tshow(b))]
        }
        Op::Le => vec![Fact::Le(tshow(n.a[0]), tshow(n.a[1]))],
        Op::Not => match &node(n.a[0]).op {
            Op::Eq => {
                let k = node(n.a[0]);
                vec![Fact::Ne(tshow(k.a[0]), tshow(k.a[1]))]
            }
            Op::Le => {
                let k = node(n.a[0]);
                vec![Fact::Lt(tshow(k.a[1]), tshow(k.a[0]))]
            }
            _ => vec![Fact::Holds(tshow(g))],
        },
        Op::Tru(true) => vec![],
        _ => vec![Fact::Holds(tshow(g))],
    }
}

impl Vc {
    /// A function used as a value keeps what the type of the function promises.
    pub fn conform(&mut self, g: usize, f: usize, l: i64) -> R<()> {
        let p = self.p.clone();
        let sig = p.d(f).sig.clone().ok_or("signature")?;
        let mut st = St::new(p.d(f).m);
        let cx = st.cx.clone();
        let args: Vec<Val> = sig.0.iter().map(|x| self.named(&Some(x.1.clone()), &x.0, &[], &cx)).collect();
        let none = HashMap::default();
        let (mut of_type, mut of_value) = (self.callst(g, &args, &none, &st), self.callst(f, &args, &none, &st));
        for x in self.clauses(g, "requires") {
            let t = self.truth(&x, &mut of_type)?;
            st.pc.push(t);
        }
        for x in self.clauses(f, "requires") {
            let t = self.truth(&x, &mut of_value)?;
            self.conforms(&st, t, l, txt(&x));
        }
        // What the body leaves to its callers stands against the type alone: a type without
        // `requires` admits only a function without conditions. What a literal captured stands
        // at the place that gives it, decided there, not against the type.
        let of_type_params = p.d(g).sig.as_ref().map_or(0, |s| s.0.len());
        if let Some(fm) = verify(&p, f, &self.o, &self.sh, self.unroll, false) {
            for term in &fm.inferred {
                let mut u = vec![];
                unknowns(*term, &mut HashSet::default(), &mut u);
                let mut map = HashMap::default();
                let mut ok = true;
                for x in u {
                    let r = match fm.entry.get(&x) {
                        Some(Entry::Gen(g)) => of_value.cx.gen.get(g).copied(),
                        Some(Entry::Ends(g, k)) => {
                            let ty = of_value.tb.get(g).cloned();
                            self.ends_of(&ty, &st).map(|e| [e.0, e.1, e.2][*k as usize])
                        }
                        Some(Entry::Arg(i, path)) if *i < of_type_params => {
                            args.get(*i).and_then(|v| self.at_path(v, path))
                        }
                        _ => None,
                    };
                    match r {
                        Some(t) => {
                            map.insert(x, t);
                        }
                        None => ok = false,
                    }
                }
                if ok {
                    let goal = replace(*term, &mut map);
                    self.conforms(&st, goal, l, format!("inferred {}", tshow(*term)));
                }
            }
        }
        let r = self.fresh(&Some(sig.1.clone()), &cx);
        of_type.res = Some(r.clone());
        of_value.res = Some(r);
        for x in self.clauses(f, "ensures") {
            let t = self.truth(&x, &mut of_value)?;
            st.pc.push(t);
        }
        for x in self.clauses(g, "ensures") {
            let t = self.truth(&x, &mut of_type)?;
            self.conforms(&st, t, l, txt(&x));
        }
        // A call through the type counts on its measure, so that of the function is no larger.
        if let (Some(own), Some(of)) = (self.clauses(f, "decreases").first(), self.clauses(g, "decreases").first()) {
            let t = le(self.at_int(own, &of_value)?, self.at_int(of, &of_type)?);
            self.conforms(&st, t, l, txt(own));
            self.sh.borrow_mut().kept.push((g, f, i64::MIN));
        }
        Ok(())
    }
    fn conforms(&mut self, st: &St, goal: T, l: i64, what: String) {
        let r = match self.prove(st, goal) {
            Ans::Proved => Out::Proved,
            Ans::Refuted => Out::Refuted,
            Ans::Large => Out::Large,
            Ans::Unknown => Out::Unknown,
            Ans::Form => Out::Form,
            Ans::Mixed => Out::Mixed,
        };
        self.note("conform", l, r, what);
    }
    pub fn new(p: Arc<Prog>, d: usize, o: Rc<Opt>, sh: Rc<RefCell<Shared>>) -> Vc {
        let m = p.d(d).m;
        let mut so = Solver::new(p.m(m).steps.unwrap_or(o.limit), p.m(m).size.unwrap_or(usize::MAX));
        so.whole = p.m(m).whole.unwrap_or(FUNCTION_STEPS);
        Vc {
            p,
            d,
            o,
            sh,
            so,
            bound: vec![],
            q: 0,
            runs: false,
            ufs: HashSet::default(),
            keep: vec![],
            entry: HashMap::default(),
            counted: HashSet::default(),
            inferred: vec![],
            was: vec![],
            through: vec![],
            through_seen: HashSet::default(),
            loops: vec![],
            defers: vec![],
            sums: HashMap::default(),
            prefixes: HashMap::default(),
            touch: vec![],
            passes: vec![],
            starting: false,
            gt: vec![],
            grouped: HashMap::default(),
            phase: 0,
            counters: HashSet::default(),
            given: HashSet::default(),
            edges: vec![],
            ends: vec![],
            depth: 0,
            taken: vec![],
            deep: 0,
            fail: None,
            tick: HashMap::default(),
            top: St::new(m),
            selected: vec![],
            over: None,
            aw: HashSet::default(),
            inl: false,
            unroll: false,
            full_unroll: true,
            never: false,
            granted: HashSet::default(),
            under: 0,
            cb: HashMap::default(),
        }
    }
    pub fn unknown(&mut self) -> Val {
        Val::Obj(fresh("v", Sort::V), None)
    }
    // ---- facts and conditions
    pub fn fact(&mut self, f: T) {
        let f = forall(self.bound.clone(), f);
        self.so.fact(f);
    }
    pub fn prove(&mut self, st: &St, g: T) -> Ans {
        self.so.prove(&st.pc, g)
    }
    pub fn note(&mut self, kind: &'static str, l: i64, r: Out, what: String) {
        if self.q == 0 {
            let d = self.d;
            self.sh.borrow_mut().obs.push(Ob { d, kind, l, r, what, note: String::new(), given: false, steps: self.so.took, facts: vec![] });
        }
    }
    /// The numbers of a function whose result is an `integer` have no width.
    pub fn wide(&self) -> bool {
        self.p.d(self.d).sig.as_ref().is_some_and(|s| matches!(&*s.1, crate::vc::prog::Tk::Lit))
    }
    /// A condition of a clause, which may have its own number of steps.
    pub fn ob_of(&mut self, c: &Ex, st: &mut St, kind: &'static str, l: i64, g: T, what: String) {
        let of_policy = self.so.limit;
        if c.steps > 0 {
            self.so.limit = c.steps.saturating_mul(CLAUSE_STEPS);
            // What the source grants comes on top.
            if self.granted.insert(Arc::as_ptr(c)) {
                self.so.whole += c.steps.saturating_mul(CLAUSE_STEPS);
            }
        }
        self.ob(st, kind, l, g, what);
        self.so.limit = of_policy;
    }
    pub fn ob(&mut self, st: &mut St, kind: &'static str, l: i64, g: T, what: String) {
        if !self.bound.is_empty() || st.clause {
            return;
        }
        if self.wide() && matches!(kind, "overflow" | "range" | "conversion") {
            return;
        }
        if self.q == 0 {
            let mut r = match self.prove(st, g) {
                Ans::Proved => Out::Proved,
                Ans::Refuted => Out::Refuted,
                Ans::Unknown => Out::Unknown,
                Ans::Form => Out::Form,
                Ans::Mixed => Out::Mixed,
                Ans::Large => Out::Large,
            };
            let steps = self.so.took;
            let d = self.p.d(self.d);
            // A read of memory without contents is refused where it stands, not left to a
            // caller: it may have none, and the written-parts rule refuses it there too.
            if r != Out::Proved
                && !matches!(kind, "assert" | "ensures" | "invariant" | "unwritten")
                && !self.unroll
                && !d.public
                && d.on.is_none()
                && d.imp.is_none()
                && self.infer(st, g)
            {
                self.was.push(r);
                r = Out::Inferred;
            }
            let note = if r == Out::Refuted && self.o.verbose {
                format!(
                    "{}\n      from {}",
                    tshow(g),
                    st.pc.iter().map(|t| tshow(*t)).collect::<Vec<_>>().join("\n      and ")
                )
            } else {
                String::new()
            };
            let d = self.d;
            let mut u = vec![];
            unknowns(g, &mut HashSet::default(), &mut u);
            let given = u.iter().any(|x| self.counted.contains(x)) && u.iter().all(|x| self.entry.contains_key(x) || self.counted.contains(x));
            let facts = if matches!(r, Out::Proved | Out::Inferred) { facts_of(g) } else { vec![] };
            self.sh.borrow_mut().obs.push(Ob { d, kind, l, r, what, note, steps, given, facts });
        }
        if !st.pc.contains(&g) {
            st.pc.push(g);
        }
    }
    /// a condition over the parameters alone becomes one of the caller
    fn infer(&mut self, st: &St, g: T) -> bool {
        let only = |t: T| {
            let mut u = vec![];
            unknowns(t, &mut HashSet::default(), &mut u);
            !node(t).quant && u.iter().all(|x| self.entry.contains_key(x))
        };
        if !only(g) || self.inferred.len() >= 8 {
            return false;
        }
        let mut v: Vec<T> = st.pc.iter().filter(|t| only(**t)).map(|t| not(*t)).collect();
        v.push(g);
        let asked = or(v);
        // What no caller can meet is a mistake here.
        if asked == tru(false) {
            return false;
        }
        self.inferred.push(asked);
        true
    }
}
pub type Cand = Box<dyn Fn(&mut Vc, &St) -> R<T>>;
pub type Meas = Box<dyn Fn(&mut Vc, &St) -> R<T>>;
#[derive(Clone)]
pub enum Reg {
    F(Str),
    I(Vec<Option<(T, T)>>),
}
fn open(t: &Ty) -> Ty {
    let mut t = t.clone();
    while matches!(ntype(&t), "own" | "lent" | "common") && !targs(&t).is_empty() {
        t = targs(&t)[0].clone();
    }
    t
}
fn ends_here(b: &[S]) -> bool {
    match b.last().map(|x| &x.k) {
        Some(Sk::Return(..)) => true,
        Some(Sk::If(_, a, Some(e))) => ends_here(a) && ends_here(e),
        Some(Sk::Match(_, arms)) => arms.iter().all(|a| ends_here(&a.1)),
        _ => false,
    }
}
/// Is the function called by all lanes of a group together?
fn of_group(d: &Decl) -> bool {
    d.cl.iter().any(|(k, c)| &**k == "requires" && super::walk::txt(c).contains("together(.group)"))
}
fn on_grid(d: &Decl) -> bool {
    matches!(d.on.as_ref().map(|o| &o.k), Some(K::Call(c)) if matches!(&c.f.k, K::Id(n) if &**n == "grid"))
}
thread_local! {
    /// The time that the functions took which the one at hand calls, for the log.
    static CALLED: std::cell::Cell<f32> = const { std::cell::Cell::new(0.0) };
}

/// Verifies one function. As a job (`top`) it is always verified from the empty table of the job and what it
/// says is kept as a template; as a callee, it is taken from the template where there is one.
/// The unrolled second round of `relabel` is neither taken from nor kept as a template.
pub fn verify(p: &Arc<Prog>, d: usize, o: &Rc<Opt>, sh: &Rc<RefCell<Shared>>, unroll: bool, top: bool) -> Option<Rc<Done>> {
    if let Some(r) = sh.borrow().done.get(&d) {
        return Some(r.clone());
    }
    if sh.borrow().busy.contains(&d) {
        sh.borrow_mut().circle.insert(d);
        return None;
    }
    if !top && !unroll {
        if let Some(t) = o.templates.get(d) {
            super::solve::count_begin();
            let (mut bounds, mut names) = (HashMap::default(), HashMap::default());
            let done = Rc::new(Done {
                inferred: t.inferred.iter().map(|s| super::term::build(s, &mut bounds, &mut names)).collect(),
                entry: t
                    .entry
                    .iter()
                    .map(|(s, e)| (super::term::build(s, &mut bounds, &mut names), Entry::from(e)))
                    .collect(),
                ends: t.ends.clone(),
                through: vec![],
                full_unroll: false,
            });
            {
                let mut s = sh.borrow_mut();
                s.obs.extend(t.obs.iter().cloned());
                s.kept.extend(t.kept.iter().copied());
                s.ways.push((p.full(d), t.asked));
                s.own.insert(d, (0.0, t.total));
                s.done.insert(d, done.clone());
            }
            let (countown, countall) = super::solve::count_end();
            let _ = countall;
            if super::solve::counting() {
                eprintln!(
                    "qcount-verify d={} {} unroll={} asked={} steps={} questions={} rounds={} repeat_facts={} repeat_all={} long_hits={} open={} pivots={} rows={} entries={} prod={} certs={} cert_needed={} cert_given={} pc={} facts={} cone_pc={} cone={} template_steps={} template_asked={} | all questions={} steps_all={}",
                    d,
                    p.full(d),
                    unroll,
                    0,
                    0,
                    countown.questions,
                    countown.ask_rounds,
                    countown.repeat_facts,
                    countown.repeat_all,
                    countown.long_hits,
                    countown.open,
                    countown.pivots,
                    countown.rows,
                    countown.entries,
                    countown.prod,
                    countown.certs,
                    countown.cert_needed,
                    countown.cert_given,
                    countown.pc_len,
                    countown.facts_len,
                    countown.cone_pc,
                    countown.cone_len,
                    t.total,
                    t.asked,
                    countall.questions,
                    t.total
                );
            }
            return Some(done);
        }
    }
    if !sh.borrow_mut().busy.insert(d) {
        return None;
    }
    let (t, before) = (std::time::Instant::now(), CALLED.take());
    let (obs_at, kept_at) = { let s = sh.borrow(); (s.obs.len(), s.kept.len()) };
    super::solve::count_begin();
    let mut v = Vc::new(p.clone(), d, o.clone(), sh.clone());
    v.unroll = unroll;
    if let Err(z) = v.run() {
        v.q = 0;
        v.note("model", p.d(d).line, Out::Unmodelled, z);
    }
    let own = t.elapsed().as_secs_f32() - CALLED.get();
    let (countown, countall) = super::solve::count_end();
    if super::solve::counting() {
        let obs_steps: usize = sh.borrow().obs[obs_at..].iter().map(|o| o.steps).sum();
        eprintln!(
            "qcount-verify d={} {} unroll={} asked={} steps={} obs_steps={} questions={} rounds={} repeat_facts={} repeat_all={} long_hits={} open={} pivots={} rows={} entries={} prod={} certs={} cert_needed={} cert_given={} pc={} facts={} cone_pc={} cone={} | all questions={} steps_all={}",
            d,
            p.full(d),
            v.unroll,
            v.so.asked,
            v.so.total,
            obs_steps,
            countown.questions,
            countown.ask_rounds,
            countown.repeat_facts,
            countown.repeat_all,
            countown.long_hits,
            countown.open,
            countown.pivots,
            countown.rows,
            countown.entries,
            countown.prod,
            countown.certs,
            countown.cert_needed,
            countown.cert_given,
            countown.pc_len,
            countown.facts_len,
            countown.cone_pc,
            countown.cone_len,
            countall.questions,
            v.so.total
        );
    }
    if std::env::var("QLOG").is_ok() {
        eprintln!("function {} {own:.3} s {} conditions {} steps, number {d}{}{}, {} ways through", p.full(d), v.so.asked, v.so.total, if top { " as job" } else { "" }, if unroll { " unrolled" } else { "" }, v.through.len());
    }
    CALLED.set(before + t.elapsed().as_secs_f32());
    if v.so.asked > MOST_CONDITIONS {
        v.note("model", p.d(d).line, Out::Unmodelled, format!("more than {MOST_CONDITIONS} conditions"));
    }
    // The calls of a circle back to `d` were seen before its conditions stood, so none of them owes what is
    // inferred here: a recursive function writes its conditions.
    if !v.inferred.is_empty() && sh.borrow().circle.contains(&d) {
        let mut s = sh.borrow_mut();
        for (b, was) in s.obs.iter_mut().filter(|b| b.d == d && b.r == Out::Inferred).zip(&v.was) {
            b.r = *was;
            b.what.push_str(" (it calls itself, so its `requires` is written)");
        }
        drop(s);
        v.inferred.clear();
    }
    let r = Rc::new(Done {
        inferred: v.inferred.clone(),
        entry: v.entry.clone(),
        ends: v.ends.clone(),
        through: v.through.clone(),
        full_unroll: v.full_unroll,
    });
    if top && !unroll && v.through.is_empty() {
        let s = sh.borrow();
        o.templates.store(
            d,
            Template {
                inferred: v.inferred.iter().map(|t| super::term::shape(*t)).collect(),
                entry: v.entry.iter().map(|(t, e)| (super::term::shape(*t), EntryText::from(e))).collect(),
                ends: v.ends.clone(),
                obs: s.obs[obs_at..].iter().filter(|o| o.d == d).cloned().collect(),
                kept: s.kept[kept_at..].iter().copied().filter(|k| k.0 == d).collect(),
                asked: v.so.asked,
                total: v.so.total,
            },
        );
    }
    let mut s = sh.borrow_mut();
    s.queries += v.so.asked;
    s.ways.push((p.full(d), v.so.asked));
    s.own.insert(d, (own, v.so.total));
    s.busy.remove(&d);
    s.done.insert(d, r.clone());
    Some(r)
}

/// The functions that calls from `d` lead to.
fn reached(p: &Prog, d: usize) -> HashSet<usize> {
    let (mut all, mut todo) = (HashSet::default(), vec![d]);
    while let Some(x) = todo.pop() {
        let mut to = vec![];
        for b in &p.d(x).body {
            walk(b, &mut |a| {
                if let At::E(e) = a {
                    if let K::Call(c) = &e.k {
                        to.extend(c.fun);
                    }
                }
            });
        }
        // Through a function type to every function that became a value of it.
        if p.d(x).body.is_none() {
            to.extend(p.fnvalues_all().iter().filter(|v| p.full(v.0) == p.full(x)).map(|v| v.1)); // each use of a type has its own copy
        }
        // Through a method of an interface to every implementation of it.
        let part = |i: &usize| p.d(*i).fns.iter().any(|q| q.1 == x);
        to.extend((0..p.decls_len()).filter(|f| p.d(*f).name == p.d(x).name && p.d(*f).imp.as_ref().is_some_and(part)));
        todo.extend(to.into_iter().filter(|y| all.insert(*y)));
    }
    all
}

impl Vc {
    /// A call that leads back to this function has a measure no larger than this one; `kept` holds those that are equal,
    /// and no way round may consist of these alone.
    pub(super) fn falls(&mut self, f: usize, called: &St, st: &St, l: i64) {
        if self.q > 0 || st.clause || !self.bound.is_empty() {
            return;
        }
        let own = self.clauses(self.d, "decreases");
        let (Some(own), Some(of)) = (own.first(), self.clauses(f, "decreases").first().cloned()) else { return };
        if f != self.d && self.p.d(f).body.is_some() {
            let known = self.sh.borrow().reach.contains_key(&f);
            if !known {
                let r = reached(&self.p, f);
                self.sh.borrow_mut().reach.insert(f, r);
            }
            if !self.sh.borrow().reach[&f].contains(&self.d) {
                return;
            }
        }
        let what = format!("{} at the call of {}", txt(&of), self.p.d(f).name);
        let top = self.top.clone();
        let (Ok(new), Ok(old)) = (self.at_int(&of, called), self.at_int(own, &top)) else {
            self.note("measure", l, Out::Unknown, what);
            return;
        };
        if self.prove(st, and(vec![lt(new, old), le(int(0), new)])) == Ans::Proved {
            self.note("measure", l, Out::Proved, what);
        } else if f != self.d && self.prove(st, and(vec![le(new, old), le(int(0), new)])) == Ans::Proved {
            self.note("measure", l, Out::Proved, what);
            self.sh.borrow_mut().kept.push((self.d, f, l));
        } else {
            self.note("measure", l, Out::Refuted, what);
        }
    }
}
