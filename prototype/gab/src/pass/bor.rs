//! Borrows over whole bodies: which names reach a place, how long, and what is done to the place meanwhile
//! (section 7.3). Where two indices of one call decide, the solver does.
use super::{sources, writes, Report};
use crate::base::ast::{Arm, Bind, Body, End, Ep, Loop, Pat, Sk, K, S};
use crate::base::name::{name, Name};
use crate::sem::ty::*;
use crate::sem::{Decl, Sem, Sig};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

type Names = BTreeSet<Name>;

/// A type holds loans where it borrows, or where an associated type of a
/// type parameter stands in it: what that stands for may borrow, so its
/// loans are not dropped on the way. A plain type parameter does not:
/// what a function gives for it is given, and the loans it came with are
/// where it came from, which the caller tracks at its own calls.
fn may_hold(s: &Sem, t: &T) -> bool {
    s.borrows(t) || assoc_in(t)
}

/// Does an associated type of a type parameter stand in the type? Such a
/// type (`K.N`) has no declaration of its own; what it stands for may
/// contain a borrow, and its source is named as a borrow's is.
fn assoc_in(t: &T) -> bool {
    match t {
        T::N(n, a, d, x) => {
            d.is_none()
                && (n.contains('.')
                    || a.iter().any(|v| v.has_gen())
                    || x.as_ref().is_some_and(|e| e.bound.values().any(|v| v.has_gen() || assoc_in(v))))
                || a.iter().any(assoc_in)
        }
        T::Ref(_, x) | T::Slice(x) | T::Dyn(x) => assoc_in(x),
        T::Array(_, x) => assoc_in(x),
        T::Tuple(p) => p.iter().any(|x| assoc_in(&x.1)),
        // An associated type stands as a dotted parameter (`K.N`).
        T::Param(g) | T::Gen(g) => g.contains('.'),
        _ => false,
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Field(Name),
    Index(String),
    Part(String),
    /// Out of the value, along a `&` or `&mut` that is a part of it.
    Out(bool),
}

/// A place: a variable or a static, and the way from there.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Path {
    root: Name,
    way: Vec<Step>,
}

impl fmt::Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(self.root)?;
        for s in &self.way {
            match s {
                Step::Field(n) => write!(f, ".{n}")?,
                Step::Index(i) | Step::Part(i) => write!(f, "[{i}]")?,
                Step::Out(_) => {}
            }
        }
        Ok(())
    }
}

impl Path {
    fn then(mut self, s: Step) -> Path {
        self.way.push(s);
        self
    }
    /// Can the places overlap? Indices of different names count as the same: the solver decides them at calls.
    fn overlaps(&self, o: &Path) -> bool {
        if self.root != o.root || self.copied() || o.copied() {
            return false;
        }
        for (x, y) in self.way.iter().zip(&o.way) {
            match (x, y) {
                (Step::Field(a), Step::Field(b)) if a != b => return false,
                (Step::Index(a), Step::Index(b)) if a != b && is_number(a) && is_number(b) => return false,
                _ => {}
            }
        }
        true
    }
    /// What a `&` in the value reaches: the borrow has a copy, so the value itself is free.
    fn copied(&self) -> bool {
        self.way.contains(&Step::Out(false))
    }
    fn leaves(&self) -> bool {
        self.way.iter().any(|s| matches!(s, Step::Out(_)))
    }
    /// Is `self` a prefix of `o`, step for step where fields must agree?
    /// Indices of different names count as agreeing: they may still be one place.
    fn heads(&self, o: &Path) -> bool {
        self.root == o.root
            && self.way.len() <= o.way.len()
            && self.way.iter().zip(&o.way).all(|(x, y)| match (x, y) {
                (Step::Field(a), Step::Field(b)) => a == b,
                (Step::Index(_), Step::Index(_)) | (Step::Part(_), Step::Part(_))
                    | (Step::Index(_), Step::Part(_)) | (Step::Part(_), Step::Index(_)) => true,
                (Step::Out(a), Step::Out(b)) => a == b,
                _ => false,
            })
    }
    /// The place where the first `&` stands on the way.
    fn until_copy(&self) -> Path {
        let n = self.way.iter().position(|s| *s == Step::Out(false)).unwrap_or(self.way.len());
        Path { root: self.root, way: self.way[..n].to_vec() }
    }
    /// Does it lie in the source that a header names, `self` or `self.text`?
    fn within(&self, source: Name) -> bool {
        let mut names = source.split('.');
        let fields = self.way.iter().filter_map(|s| if let Step::Field(n) = s { Some(*n) } else { None });
        names.next() == Some(self.root)
            && (!source.contains('.') || self.copied())
            && names.eq(fields.take(source.matches('.').count()))
    }
    /// Do both go through an index at one place? Then the solver decides whether they are the same place.
    fn meets_index(&self, o: &Path) -> bool {
        let index = |s: &Step| matches!(s, Step::Index(_) | Step::Part(_));
        self.way.iter().zip(&o.way).any(|(x, y)| index(x) && index(y))
    }
    /// A part of an array and a field of it, its length.
    fn is_length(&self, o: &Path) -> bool {
        let field = |s: &Step| matches!(s, Step::Field(_));
        self.way.iter().zip(&o.way).any(|(x, y)| field(x) != field(y))
    }
    /// Do the ways part at two stretches of which one begins where the other ends, as the text says?
    fn meets_end(&self, o: &Path) -> bool {
        let next = |a: &str, b: &str| {
            let (Some(a), Some(b)) = (ends_of(a), ends_of(b)) else { return false };
            a.0 == "..<" && a.2 == b.1
        };
        self.way.iter().zip(&o.way).find(|(x, y)| x != y).is_some_and(|(x, y)| match (x, y) {
            (Step::Part(a), Step::Part(b)) => next(a, b) || next(b, a),
            _ => false,
        })
    }
    /// Do the ways part at an index, which only the solver can tell apart?
    fn parts_at_index(&self, o: &Path) -> bool {
        self.way.iter().zip(&o.way).any(|(x, y)| match (x, y) {
            (Step::Field(_) | Step::Out(_), _) | (_, Step::Field(_) | Step::Out(_)) => false,
            (Step::Part(_), _) => true,
            (Step::Index(a), Step::Index(b) | Step::Part(b)) => a != b,
        })
    }
}

/// The sign and both ends of the text of a stretch, `rng(..<,a,b)`.
fn ends_of(s: &str) -> Option<(&str, &str, &str)> {
    let s = s.strip_prefix("rng(")?.strip_suffix(')')?;
    let mut deep = 0;
    let commas: Vec<usize> = s.char_indices().filter_map(|(i, c)| {
        match c {
            '(' | '[' => deep += 1,
            ')' | ']' => deep -= 1,
            _ => {}
        }
        (c == ',' && deep == 0).then_some(i)
    }).collect();
    let [a, b] = commas[..] else { return None };
    Some((&s[..a], &s[a + 1..b], &s[b + 1..]))
}

fn is_number(s: &str) -> bool {
    s.bytes().all(|b| b.is_ascii_digit())
}

/// What a value borrows, and whether for writing.
type Loans = BTreeSet<(Path, bool)>;

/// The state of a loan at its place (10.5, 19.3): held by the program, lent to a
/// ticket, on its way as a `moving`, in quarantine after given-up work or a
/// failed `take_back`, ended, or joined from unlike states.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LState {
    Held,
    Ticket,
    Moving,
    Quarantine,
    Gone,
    Unknown,
}

impl LState {
    fn join(a: LState, b: LState) -> LState {
        use LState::*;
        if a == b {
            return a;
        }
        if matches!((a, b), (Gone, _) | (_, Gone)) {
            return Unknown;
        }
        if matches!((a, b), (Quarantine, _) | (_, Quarantine)) {
            return Quarantine;
        }
        Unknown
    }
    fn words(self) -> &'static str {
        match self {
            LState::Held => "held",
            LState::Ticket => "lent to a ticket",
            LState::Moving => "on its way as a moving",
            LState::Quarantine => "in quarantine",
            LState::Gone => "ended",
            LState::Unknown => "of uncertain state",
        }
    }
}

/// A snapshot of every loan state, for the join at a meeting of paths.
type LoanSnap = (BTreeMap<Path, LState>, Vec<BTreeSet<Path>>, BTreeMap<Path, Vec<Path>>, BTreeMap<Path, Vec<Path>>, BTreeSet<Path>, Vec<BTreeSet<Path>>, BTreeMap<Path, usize>, BTreeMap<Path, u8>);
/// What stands where a jump leaves: the states of the loans, and what each variable borrows.
type Exit = (LoanSnap, BTreeMap<Name, Loans>);

/// What a value carries for loan places: the loans a ticket it yields holds,
/// and the places that afterwards stand for those loans.
#[derive(Default)]
struct ValInfo {
    ticket: Vec<Path>,
    is_ticket: bool,
    /// A way from the result place to the loan place it stands for, and whether
    /// the result is a live loan there, not a copy of a place.
    alias: Vec<(Vec<Step>, Path, u8)>,
    subholds: Vec<(Vec<Step>, Vec<Path>)>,
}

/// The text of an expression, by which two indices are the same.
fn text(e: &Ep) -> String {
    match &e.k {
        K::Id(n) | K::Lit(_, n) => n.to_string(),
        K::Dot(n) => format!("dot({n})"),
        K::Fld(a, n) => format!("fld({},{n})", text(a)),
        K::Un(o, a) => format!("un({o},{})", text(a)),
        K::Bin(o, a, b) => format!("bin({o},{},{})", text(a), text(b)),
        K::Rng(o, a, b) => format!("rng({o},{},{})", text(a), text(b)),
        _ => format!("{}({})", e.kind(), e.parts().iter().map(|x| text(x)).collect::<Vec<_>>().join(",")),
    }
}

/// Does the expression borrow the variable itself, `&n` or a part of it?
fn borrows_name(e: &Ep, n: Name) -> bool {
    let mut found = false;
    e.visit(&mut |x| {
        if let K::Un("&" | "&mut" | "&out", a) = &x.k {
            a.visit(&mut |y| found |= y.id() == Some(n));
        }
    });
    found
}

/// What stands for a name that a function written in the call reads.
const AROUND: Name = "around it";

#[derive(Default)]
struct Counts {
    functions: usize,
    accesses: usize,
    borrows: usize,
    pairs: usize,
    calls: usize,
    sources: usize,
    headers: usize,
    by_solver: usize,
}

/// One function while its borrows are followed.
struct Bor<'a> {
    s: &'a mut Sem,
    r: &'a mut Report,
    n: &'a mut Counts,
    d: Arc<Decl>,
    me: Di,
    sig: Arc<Sig>,
    ty: BTreeMap<Name, T>,
    loans: BTreeMap<Name, Loans>,
    scopes: Vec<Names>,
    guards: Names,
    /// Guards taken from `space.tables()`, by the name of the space's place:
    /// while one lives its context lends nothing to that space (16.x).
    space_guards: BTreeMap<Name, Name>,
    /// The loops around whose passes run at the same time.
    passes: Vec<Passes>,
    /// The loops around, each by its place in memory.
    around: Vec<*const Loop>,
    /// What the jobs of a scope were lent, and the loop that started them.
    lent: BTreeMap<(Name, Path), *const Loop>,
    /// The scope whose job gets its arguments now.
    starting: Option<Name>,
    /// How many borrows of earlier parts of expressions live here.
    temps: usize,
    /// Names that one `let` gave to the parts of one result, by a number of it.
    siblings: BTreeMap<Name, usize>,
    groups: usize,
    /// What lives where the borrow that is asked next begins: with the call, behind all its arguments.
    begin: Option<Names>,
    /// The next value goes to a parameter `&T`: a variable of type `&mut T` is only read through there.
    only_read: bool,
    /// Where a binding's own loans stand: the variable its value was taken from.
    /// Loans it inherited from that variable stand on other variables.
    own: BTreeMap<Name, Name>,
    /// The `defer` bodies registered by the blocks around, the last one behind, and whether
    /// each runs on a failure alone. A body is not read where it stands: it runs at the exits
    /// of its block, so it is kept until one of them is walked.
    defers: Vec<(Body, bool)>,
    /// How many `defer` blocks stood around each loop: a `break` or `continue` there runs
    /// only the ones registered from there on.
    loop_defers: Vec<usize>,
    /// Set while a `defer` body itself is walked: its own exits are the caller's business.
    in_defer: usize,
    /// What stands in a `defer` of the function, which runs at every way out.
    deferred: Names,
    /// The state of each loan place, by the least place of its group.
    loan_state: BTreeMap<Path, LState>,
    /// Loan places that stand for one memory: by a ticket, `another`, a result.
    loan_groups: Vec<BTreeSet<Path>>,
    /// The loans a ticket at a place holds, in the order they were given.
    ticket_holds: BTreeMap<Path, Vec<Path>>,
    /// What each loan becomes when the operation that changed it fails, and where it stands.
    /// The last part is the one queue place the failing call was given, where it is known:
    /// a `reset` of that queue alone ends this quarantine.
    loan_fails: Vec<(Vec<Path>, LState, usize, Vec<Path>, u8)>,
    /// Where a loan in quarantine was put there, by its representative.
    loan_cause: BTreeMap<Path, usize>,
    /// Why it is there: 1 where an ended loan (`take_back` and its kin, or a
    /// loan given by value to a failing call) put it there, else 0. Only
    /// then may a kernel still read it (see `read_ok` at a dispatch).
    loan_kind: BTreeMap<Path, u8>,
    /// The ways back to each loop head and out of each loop, by label.
    loop_exits: Vec<(Option<Name>, Vec<Exit>, Vec<Exit>)>,
    /// Whether a callee can leave loans in quarantine, by declaration.
    qual_cache: std::collections::HashMap<Di, bool>,
    /// The loans lent on each queue, for a reset that ends their quarantine.
    queue_loans: BTreeMap<Path, Vec<Path>>,
    /// Places given away: freed, taken back, handed on. A defer that names
    /// one at an exit it runs at is refused there.
    gone_paths: BTreeSet<Path>,
    /// Copies of one memory by `another`: each has its own state, but a
    /// quarantine of the memory is a quarantine of every copy.
    memory_groups: Vec<BTreeSet<Path>>,
    /// Set while a call whose loan arguments were checked is walked.
    loan_suppress: bool,
    /// A defer body is judged where it stands, not at every exit it runs at.
    loan_defer_check: bool,
}

/// Does a failure leave the enclosing block from this statement, by a `fail` or an unhandled `?`
/// anywhere below it (never from inside a `defer` body)?
fn fails_out(s: &S) -> bool {
    fn rec(s: &S) -> bool {
        if matches!(&s.k, Sk::Return { err: Some(_), .. }) {
            return true;
        }
        if matches!(s.k, Sk::Defer { .. }) {
            return false;
        }
        let handled = match &s.k {
            Sk::Let { end, .. } | Sk::Assign { end, .. } | Sk::Expr { end, .. } | Sk::Return { end, .. } => {
                !matches!(end, End::None)
            }
            _ => false,
        };
        if !handled && s.exprs().iter().any(|e| e.any(&mut |x| matches!(x.k, K::Try(_)))) {
            return true;
        }
        s.bodies().iter().any(|b| b.iter().any(|y| rec(y)))
    }
    rec(s)
}

/// A loop over several workers or in lanes: what a pass does to the places that were there before.
struct Passes {
    outside: Names,
    folds: Names,
    did: BTreeSet<(Path, bool, usize)>,
}

/// An argument of a call: the parameter, what it borrows, and how.
struct Given {
    n: Option<Name>,
    loans: Loans,
    /// Owned (an `Arc`): a captured name gives its own clone, so nothing is leaked to lend it.
    x: Ep,
    /// None for a value, else whether the borrow writes.
    mode: Option<bool>,
    /// The place a linear value given by value is moved from, if it stands in a variable.
    moved: Option<Path>,
}

fn unborrowed(x: &Ep) -> &Ep {
    if let K::Un(_, a) = &x.k { a } else { x }
}

/// The variables that the statements name.
fn named(b: &[Arc<S>], all: &mut Names) {
    for s in b {
        s.visit(&mut |s| s.exprs().into_iter().for_each(|e| named_in(e, all)));
    }
}

fn named_in(e: &Ep, all: &mut Names) {
    e.visit(&mut |x| {
        all.extend(x.id());
        if let K::Gen(_, given) = &x.k {
            // A function written in the call reads names around it.
            given.iter().filter(|z| z.one("function_literal").is_some()).for_each(|z| all.extend(crate::sem::literal::free_names(z)));
        }
        if let K::Fun(z) = &x.k {
            all.extend(crate::sem::literal::free_names(z));
        }
    });
}

/// What the handler of a statement names: it runs behind what the statement computes.
fn named_end(end: &End, all: &mut Names) {
    match end {
        End::None => {}
        End::Val(v) => named_in(v, all),
        End::Block(_, b) | End::Arm(_, b) => named(b, all),
    }
}

fn bind_names_of(bn: &Bind, into: &mut Names) {
    match bn {
        Bind::Name { n, .. } => { into.insert(*n); }
        Bind::Parts(ps) => ps.iter().for_each(|(_, p)| bind_names_of(p, into)),
        Bind::Skip => {}
    }
}

/// The values a defer body names from outside itself: every name it uses,
/// less the names it binds itself. The emitter counts the same values over
/// the typed program it walks (`defer_roots_vc` there); the decision at an
/// exit below is the one both passes share.
pub fn defer_roots(b: &[Arc<S>]) -> Names {
    let mut roots = Names::new();
    named(b, &mut roots);
    let mut inner_names = Names::new();
    for s in b {
        s.visit(&mut |x| {
            match &x.k {
                Sk::Let { b: bn, .. } => bind_names_of(bn, &mut inner_names),
                Sk::Loop(l) => {
                    if let Some(Bind::Name { n, .. }) = &l.v { inner_names.insert(*n); }
                    l.n.iter().for_each(|n| { inner_names.insert(n); });
                }
                Sk::Match { arms, .. } => {
                    for a in arms {
                        for p in &a.pats {
                            if let Pat::Case(_, Some(parts)) = p {
                                for (_, bn) in parts { bind_names_of(bn, &mut inner_names); }
                            }
                        }
                    }
                }
                Sk::With { guards, .. } => guards.iter().filter_map(|g| g.0).for_each(|n| { inner_names.insert(n); }),
                _ => {}
            }
        });
    }
    roots.difference(&inner_names).copied().collect()
}

/// What a `defer else` does at one failing exit, decided for that exit alone:
/// it runs where none of its values were handed on since it stood, it does
/// not run where all of them were, and only some handed on is refused.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DeferElse {
    Runs,
    Skipped,
    Refused,
}

pub fn defer_else_decision(roots: &Names, gone: &Names) -> DeferElse {
    let hit = roots.intersection(gone).count();
    if hit == 0 {
        DeferElse::Runs
    } else if !roots.is_empty() && hit == roots.len() {
        DeferElse::Skipped
    } else {
        DeferElse::Refused
    }
}

/// Does every way through this body leave it: by a return, a jump or a failure?
fn definite_leaves(s: &Sem, b: &[Arc<S>]) -> bool {
    fn never(s: &Sem, e: &Ep) -> bool {
        let e = match &e.k {
            K::Try(a) => a,
            _ => e,
        };
        s.i(e).ty.is_never()
    }
    fn stmt(s: &Sem, x: &S) -> bool {
        match &x.k {
            Sk::Return { .. } | Sk::Jump { .. } => true,
            Sk::Block(b) => definite_leaves(s, b),
            Sk::If { a, e: Some(e), .. } => definite_leaves(s, a) && definite_leaves(s, e),
            Sk::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|a| definite_leaves(s, &a.b)),
            Sk::Expr { e, .. } => never(s, e),
            Sk::Let { v: Some(e), .. } | Sk::Assign { v: e, .. } => never(s, e),
            _ => false,
        }
    }
    b.iter().any(|x| stmt(s, x))
}

/// Can the statement leave: by a jump, and by the end of the function?
fn leaves(s: &S) -> (bool, bool) {
    let (mut jumps, mut ends) = (false, false);
    s.visit(&mut |s| {
        jumps |= matches!(s.k, Sk::Jump { .. } | Sk::Repeated { .. });
        ends |= matches!(s.k, Sk::Return { .. });
        for e in s.exprs() {
            e.visit(&mut |x| ends |= matches!(x.k, K::Try(_)));
        }
    });
    (jumps, ends)
}

/// Does the statement give `n` a new value on every way to its end, without a look at the old one?
fn renews(s: &S, n: Name) -> bool {
    let names = |e: &Ep| {
        let mut all = Names::new();
        named_in(e, &mut all);
        all.contains(n)
    };
    match &s.k {
        Sk::Assign { p, op, v, end: End::None } => *op == "=" && p.id() == Some(n) && !names(v),
        Sk::If { c, a, e: Some(e), .. } => !names(c) && [a, e].iter().all(|b| {
            b.iter().find(|s| {
                let mut all = Names::new();
                named(std::slice::from_ref(*s), &mut all);
                all.contains(n) || leaves(s).0
            }).is_some_and(|s| renews(s, n))
        }),
        _ => false,
    }
}

/// A planted error for the loan fuzzer, by GAB_PLANT_LOAN=1..6: one rule of
/// the loan state machine switched off, so the fuzzer must find it.
/// The wildcard place of an array whose index is not known at check time:
    /// a quarantine of one element is a quarantine of every element.
fn wild_key(p: &Path) -> Option<Path> {
    let bad = p.way.iter().any(|st| match st {
        Step::Index(t) | Step::Part(t) => !(t.bytes().all(|b| b.is_ascii_digit()) && !t.is_empty()),
        _ => false,
    });
    bad.then(|| Path { root: p.root, way: vec![Step::Index("*".to_string())] })
}

fn loan_plant() -> u8 {
    static P: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *P.get_or_init(|| std::env::var("GAB_PLANT_LOAN").ok().and_then(|v| v.parse().ok()).unwrap_or(0))
}

fn with(live: &Names, f: impl FnOnce(&mut Names)) -> Names {
    let mut l = live.clone();
    f(&mut l);
    l
}

impl Bor<'_> {
    fn t(&self, e: &Ep) -> T {
        self.s.i(e).ty.clone()
    }
    #[track_caller]
    fn refuse(&mut self, l: usize, n: Name, text: String) {
        self.r.refuse(&self.d, l, n, text);
    }
    /// Is this a loan, a `moving` loan, or whole pages an owner holds?
    fn loan_ty(t: &T) -> bool {
        let mut t = t;
        loop {
            match t {
                T::Ref(_, x) => t = x,
                _ => break,
            }
        }
        t.n() == "lent" || t.n() == "moving"
            || t.n() == "own" && (t.args().last().is_some_and(|a| a.to_string() == "pages")
                || t.arg(0).n() == "pages")
    }
    fn contains_loan(&mut self, t: &T) -> bool {
        if Self::loan_ty(t) {
            return true;
        }
        self.s.holds(t, &|x| Self::loan_ty(x))
    }
    /// The least place of the group that `p` stands in, or `p` itself.
    fn loan_rep(groups: &[BTreeSet<Path>], p: &Path) -> Path {
        groups.iter().filter(|g| g.contains(p)).next().and_then(|g| g.iter().next()).cloned().unwrap_or_else(|| p.clone())
    }
    fn lstate(&self, p: &Path) -> LState {
        if let Some(v) = self.loan_state.get(&Self::loan_rep(&self.loan_groups, p)) {
            return *v;
        }
        let mut cands: Vec<Path> = vec![];
        if let Some(w) = wild_key(p) {
            cands.push(w);
        }
        // An index not known at check time: every element of the array is
        // in quarantine, whichever literal index names one of them.
        if p.way.iter().any(|st| matches!(st, Step::Index(_))) {
            let mut w = p.way.clone();
            if let Some(at) = w.iter().rposition(|st| matches!(st, Step::Index(_))) {
                w[at] = Step::Index("*".to_string());
            }
            cands.push(Path { root: p.root, way: w });
            cands.push(Path { root: p.root, way: vec![Step::Index("*".to_string())] });
        }
        for w in cands {
            if let Some(v) = self.loan_state.get(&Self::loan_rep(&self.loan_groups, &w)) {
                return *v;
            }
        }
        LState::Held
    }
    fn loan_known(&self, p: &Path) -> bool {
        let r = Self::loan_rep(&self.loan_groups, p);
        self.loan_state.contains_key(&r)
            || wild_key(p).is_some_and(|w| self.loan_state.contains_key(&Self::loan_rep(&self.loan_groups, &w)))
            || self.loan_groups.iter().any(|g| g.contains(p))
    }
    fn set_lstate(&mut self, p: &Path, s: LState) {
        let r = Self::loan_rep(&self.loan_groups, p);
        self.loan_state.insert(r, s);
    }
    /// Two places stand for one loan memory from here on.
    fn merge_loan(&mut self, a: &Path, b: &Path) {
        if a == b {
            return;
        }
        let (sa, sb) = (self.lstate(a), self.lstate(b));
        let mut g: BTreeSet<Path> = BTreeSet::new();
        g.insert(a.clone());
        g.insert(b.clone());
        self.loan_groups.retain(|gr| {
            if gr.contains(a) || gr.contains(b) {
                g.extend(gr.iter().cloned());
                false
            } else { true }
        });
        let rep = g.iter().next().unwrap().clone();
        self.loan_state.retain(|p, _| p != a && p != b && *p != rep);
        self.loan_groups.push(g);
        self.loan_state.insert(rep, LState::join(sa, sb));
    }
    /// Two places are copies of one memory, each with its own state.
    fn merge_memory(&mut self, a: &Path, b: &Path) {
        if a == b {
            return;
        }
        let mut g: BTreeSet<Path> = BTreeSet::new();
        g.insert(a.clone());
        g.insert(b.clone());
        self.memory_groups.retain(|gr| {
            if gr.contains(a) || gr.contains(b) {
                g.extend(gr.iter().cloned());
                false
            } else { true }
        });
        self.memory_groups.push(g);
    }
    fn memory_of(&self, p: &Path) -> Vec<Path> {
        self.memory_groups.iter().filter(|g| g.contains(p)).flat_map(|g| g.iter().cloned()).collect()
    }
    fn loan_snap(&self) -> LoanSnap {
        (self.loan_state.clone(), self.loan_groups.clone(), self.ticket_holds.clone(), self.queue_loans.clone(), self.gone_paths.clone(), self.memory_groups.clone(), self.loan_cause.clone(), self.loan_kind.clone())
    }
    fn loan_restore(&mut self, s: LoanSnap) {
        (self.loan_state, self.loan_groups, self.ticket_holds, self.queue_loans, self.gone_paths, self.memory_groups, self.loan_cause, self.loan_kind) = s;
    }
    /// Join another snapshot into this one, at a meeting of paths.
    fn loan_join(&mut self, other: LoanSnap) {
        let (os, og, oh, oq, ogone, omem, ocause, okind) = other;
        let mut paths: BTreeSet<Path> = BTreeSet::new();
        paths.extend(self.loan_state.keys().cloned());
        paths.extend(os.keys().cloned());
        self.loan_groups.iter().for_each(|g| paths.extend(g.iter().cloned()));
        og.iter().for_each(|g| paths.extend(g.iter().cloned()));
        self.memory_groups.iter().for_each(|g| paths.extend(g.iter().cloned()));
        omem.iter().for_each(|g| paths.extend(g.iter().cloned()));
        let state_of = |st: &BTreeMap<Path, LState>, gr: &[BTreeSet<Path>], p: &Path| {
            st.get(&Self::loan_rep(gr, p)).copied().unwrap_or(LState::Held)
        };
        let mut joined: BTreeMap<Path, LState> = BTreeMap::new();
        for p in &paths {
            joined.insert(p.clone(), LState::join(state_of(&self.loan_state, &self.loan_groups, p), state_of(&os, &og, p)));
        }
        for g in og {
            let first = g.iter().next().unwrap().clone();
            for p in &g {
                self.merge_loan(p, &first);
            }
        }
        for g in omem {
            let first = g.iter().next().unwrap().clone();
            for p in &g {
                self.merge_memory(p, &first);
            }
        }
        self.loan_state = joined.into_iter().map(|(p, s)| (Self::loan_rep(&self.loan_groups, &p), s)).collect();
        // A join entry keyed by a member now stands at its representative, joined again.
        let keys: Vec<Path> = self.loan_state.keys().cloned().collect();
        for k in keys {
            let s = self.loan_state.remove(&k).unwrap();
            let r = Self::loan_rep(&self.loan_groups, &k);
            let old = self.loan_state.get(&r).copied();
            self.loan_state.insert(r, old.map_or(s, |o| LState::join(o, s)));
        }
        for (k, v) in oh {
            let e = self.ticket_holds.entry(k).or_default();
            for p in v {
                if !e.contains(&p) {
                    e.push(p);
                }
            }
        }
        for (k, v) in ocause {
            let e = self.loan_cause.entry(k).or_insert(v);
            *e = (*e).min(v);
        }
        for (k, v) in okind {
            match self.loan_kind.get(&k) {
                None => {
                    self.loan_kind.insert(k, v);
                }
                Some(w) if *w != v => {
                    self.loan_kind.insert(k, 0);
                }
                _ => {}
            }
        }
        let gone_both: BTreeSet<Path> = self.gone_paths.intersection(&ogone).cloned().collect();
        self.gone_paths = gone_both;
        for (k, v) in oq {
            let e = self.queue_loans.entry(k).or_default();
            for p in v {
                if !e.contains(&p) {
                    e.push(p);
                }
            }
        }
    }
    /// The state when the operations since `from` failed, from `before`.
    fn loan_fail_snap(&self, before: &LoanSnap, from: usize) -> LoanSnap {
        let (mut st, gr, holds, mut queues, gones, mems, mut cause, mut kind) = before.clone();
        for (ps, s, line, qs, knd) in self.loan_fails[from.min(self.loan_fails.len())..].iter() {
            if *s == LState::Quarantine {
                for qp in qs {
                    let v = queues.entry(qp.clone()).or_default();
                    for p in ps {
                        if !v.contains(p) {
                            v.push(p.clone());
                        }
                    }
                }
            }
            for p in ps {
                st.insert(Self::loan_rep(&gr, p), *s);
                if *s != LState::Quarantine {
                    kind.remove(&Self::loan_rep(&gr, p));
                }
                if *s == LState::Quarantine {
                    kind.insert(Self::loan_rep(&gr, p), *knd);
                    cause.insert(Self::loan_rep(&gr, p), *line);
                    if loan_plant() != 10 {
                        let mut members: Vec<Path> = vec![p.clone()];
                        for g in &gr {
                            if g.contains(p) {
                                members.extend(g.iter().cloned());
                            }
                        }
                        for m in &members {
                            if let Some(w) = wild_key(m) {
                                st.insert(Self::loan_rep(&gr, &w), *s);
                                kind.insert(Self::loan_rep(&gr, &w), *knd);
                                cause.insert(Self::loan_rep(&gr, &w), *line);
                            }
                        }
                    }
                    for g in &mems {
                        if g.contains(p) {
                            for q in g {
                                st.insert(Self::loan_rep(&gr, q), *s);
                                kind.insert(Self::loan_rep(&gr, q), *knd);
                                cause.insert(Self::loan_rep(&gr, q), *line);
                            }
                        }
                    }
                }
            }
        }
        (st, gr, holds, queues, gones, mems, cause, kind)
    }
    fn forget_loan_roots(&mut self, gone: &Names) {
        if gone.is_empty() {
            return;
        }
        let keep = |p: &Path| !gone.contains(&p.root);
        self.loan_groups = self.loan_groups.iter().map(|g| g.iter().filter(|p| keep(p)).cloned().collect::<BTreeSet<_>>())
            .filter(|g| !g.is_empty()).collect();
        self.loan_state.retain(|p, _| keep(p));
        self.ticket_holds.retain(|p, _| keep(p));
        self.ticket_holds.values_mut().for_each(|v| v.retain(|p| keep(p)));
        self.queue_loans.retain(|p, _| keep(p));
        self.queue_loans.values_mut().for_each(|v| v.retain(|p| keep(p)));
        self.gone_paths.retain(|p| keep(p));
        self.loan_cause.retain(|p, _| keep(p));
        self.loan_kind.retain(|p, _| keep(p));
        self.memory_groups = self.memory_groups.iter().map(|g| g.iter().filter(|p| keep(p)).cloned().collect::<BTreeSet<_>>())
            .filter(|g| g.len() > 1).collect();
    }
    /// The loan places inside a container place that are in quarantine.
    fn container_quar(&mut self, p: &Path) -> Vec<Path> {
        if loan_plant() == 8 {
            return vec![];
        }
        let Some(t) = self.place_type(p) else { return vec![] };
        self.loan_subpaths(&t, p).into_iter().filter(|q| self.lstate(q) == LState::Quarantine).collect()
    }
    fn check_container(&mut self, p: &Path, l: usize) {
        for q in self.container_quar(p) {
            self.refuse(l, "borrow-conflict", format!("{p} holds {q} in quarantine"));
        }
    }
    /// Can this callee leave loans behind its borrows in quarantine? By its
    /// header alone: its effects (declared, or inferred for a private
    /// function) contain `wait event`, or an opaque `of`, or its error is
    /// `Quarantined`. No body is read for this. A loan given by value is gone
    /// for the caller either way, and `take_back`/`allow`/`into_common` end
    /// the loan they are given, so they cannot quarantine a borrower's loan.
    fn callee_qualifies(&mut self, f: Di) -> bool {
        if loan_plant() == 7 {
            return false;
        }
        if let Some(v) = self.qual_cache.get(&f) {
            return *v;
        }
        let (fx, err) = {
            let d = self.s.d(f);
            let declared = !d.uses.is_empty();
            let fx: Vec<(Name, Name)> = if declared {
                d.uses.iter().copied().collect()
            } else if let Some(u) = &self.s.known(f).uses {
                u.iter().copied().collect()
            } else {
                d.uses.iter().copied().collect()
            };
            let err = self.s.signature(f).error.clone();
            (fx, err)
        };
        let mut yes = fx.iter().any(|u| u.0 == "wait" && u.1 == "event") || fx.iter().any(|u| u.0 == "of")
            || fx.iter().any(|u| u.0 == "dispatch");
        if !err.is_nil() && err.to_string().contains("Quarantine") {
            yes = true;
        }
        self.qual_cache.insert(f, yes);
        yes
    }
    /// The loans a function says may be in quarantine when it fails, by
    /// `uses dispatch x` (19.3): only the loans behind those parameters.
    /// `None` where it says none, and the header alone then decides.
    fn dispatch_names(&mut self, f: Di) -> Option<Vec<Name>> {
        let d = self.s.d(f);
        let fx: Vec<(Name, Name)> = if !d.uses.is_empty() {
            d.uses.iter().copied().collect()
        } else if let Some(u) = &self.s.known(f).uses {
            u.iter().copied().collect()
        } else {
            vec![]
        };
        let names: Vec<Name> = fx.iter().filter(|u| u.0 == "dispatch").map(|u| u.1).collect();
        (!names.is_empty()).then_some(names)
    }
    /// The callee declaration and signature of a call, also behind a
    /// function value or `dyn` where the call names it.
    fn callee_sig(&mut self, e: &Ep, info: &crate::sem::Info) -> Option<(Option<Di>, Vec<(Name, T)>, T)> {
        if let Some(f) = info.func {
            let sig = self.s.signature(f);
            return Some((Some(f), sig.params.clone(), sig.error.clone()));
        }
        let K::Call(ft, _) = &e.k else { return None };
        let d = match self.t(ft) {
            T::Fn(d) | T::Method(d, ..) => d,
            _ => return None,
        };
        let sig = self.s.signature(d);
        Some((Some(d), sig.params.clone(), sig.error.clone()))
    }
    /// The queue places a call was given, by receiver and arguments.
    fn queue_places(&mut self, info: &crate::sem::Info, ar: &[(Option<Name>, Ep)]) -> Vec<Path> {
        let mut out: Vec<Path> = vec![];
        let mut cand: Vec<Ep> = info.receiver.iter().cloned().collect();
        cand.extend(ar.iter().map(|a| a.1.clone()));
        for x in cand {
            if self.t(&x).deref().n() != "queue" {
                continue;
            }
            if let Some(p) = self.path(unborrowed(&x)) {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
        out
    }
    /// Where exactly one queue place is known, the loans a failing call puts in
    /// quarantine stand under that queue: its `reset` makes them held again.
    /// With no queue, or more than one, the quarantine keeps no known queue.
    fn note_queue_loans(&mut self, info: &crate::sem::Info, ar: &[(Option<Name>, Ep)], loans: &[Path]) -> Vec<Path> {
        let qs = self.queue_places(info, ar);
        if qs.len() != 1 {
            return vec![];
        }
        let v = self.queue_loans.entry(qs[0].clone()).or_default();
        for p in loans {
            if !v.contains(p) {
                v.push(p.clone());
            }
        }
        qs
    }
    /// The loans a call was given by value, not behind a borrow: whole loans
    /// and loans inside a record, array or option given by value. Whether an
    /// argument stands behind a borrow is the callee's parameter, not the
    /// written expression (a method receiver written as a place is its
    /// borrow).
    fn byvalue_loans(&mut self, e: &Ep, info: &crate::sem::Info, ar: &[(Option<Name>, Ep)]) -> Vec<Path> {
        let mut r: Vec<Path> = vec![];
        let Some((_, params, _)) = self.callee_sig(e, info) else { return r };
        let mut cand: Vec<(Ep, Option<T>)> = vec![];
        if let Some(recv) = &info.receiver {
            cand.push((recv.clone(), params.first().map(|p| p.1.clone())));
        }
        let skip = usize::from(info.receiver.is_some() && params.first().is_some_and(|p| p.0 == "self"));
        for (i, (an, x)) in ar.iter().enumerate() {
            let pt = params.iter().find(|p| an.is_some_and(|a| a == p.0)).map_or_else(
                || params.get(i + skip).map(|p| p.1.clone()), |p| Some(p.1.clone()));
            cand.push((x.clone(), pt));
        }
        for (x, pt) in cand {
            let by_borrow = pt.as_ref().is_some_and(|t| t.is_ref()) || matches!(x.k, K::Un("&" | "&mut" | "&out" | "*", _));
            if by_borrow {
                continue;
            }
            if let Some(c) = self.canon_loan(&x) {
                if !r.contains(&c) {
                    r.push(c);
                }
                continue;
            }
            let Some(base) = self.path(unborrowed(&x)) else { continue };
            if let Some(tt) = self.place_type(&base) {
                for q in self.loan_subpaths(&tt, &base) {
                    if !r.contains(&q) {
                        r.push(q);
                    }
                }
            }
        }
        // Only a loan proper: an owner of pages given by value is the
        // callee's to end or hand back, and has no copies.
        r.retain(|p| self.place_type(p).is_some_and(|t| t.deref().n() == "lent"));
        r
    }
    /// The loans reachable through the arguments of a call, other than
    /// through an `&out` parameter: by value, behind `&`, or behind `&mut`,
    /// at any depth inside a record, array or option. With `only`, only
    /// through the callee parameters it names (`uses dispatch x`, 19.3).
    fn arg_loans(&mut self, e: &Ep, info: &crate::sem::Info) -> Vec<Path> {
        self.arg_loans_only(e, info, None)
    }
    fn arg_loans_only(&mut self, e: &Ep, info: &crate::sem::Info, only: Option<&[Name]>) -> Vec<Path> {
        let mut r: Vec<Path> = vec![];
        let Some((_, params, _)) = self.callee_sig(e, info) else { return r };
        let K::Call(_, ar) = &e.k else { return r };
        let mut cand: Vec<(Option<Ep>, Option<T>)> = vec![];
        if let Some(recv) = &info.receiver {
            let named = only.is_none_or(|ns| params.first().is_some_and(|p| ns.contains(&p.0)));
            if named {
                cand.push((Some(recv.clone()), params.first().map(|p| p.1.clone())));
            }
        }
        let skip = usize::from(info.receiver.is_some() && params.first().is_some_and(|p| p.0 == "self"));
        for (i, (an, x)) in ar.iter().enumerate() {
            let pp = params.iter().find(|p| an.is_some_and(|a| a == p.0))
                .or_else(|| params.get(i + skip));
            if !only.is_none_or(|ns| pp.is_some_and(|p| ns.contains(&p.0))) {
                continue;
            }
            cand.push((Some(x.clone()), pp.map(|p| p.1.clone())));
        }
        for (x, pt) in cand {
            let (Some(x), Some(pt)) = (x, pt) else { continue };
            if pt.mode().is_some_and(|m| m == "out") {
                continue;
            }
            let Some(base) = self.path(unborrowed(&x)) else { continue };
            // A loan for `.shared` is held in common with its holder: a
            // failure elsewhere cannot quarantine what both sides touch.
            let shared = |tt: &T| Self::loan_ty(tt) && tt.deref().lent_for() == ".shared";
            if let Some(c) = self.canon_loan(&x) {
                let ct = self.place_type(&c).unwrap_or(pt.clone());
                if !shared(&ct) && !r.contains(&c) {
                    r.push(c);
                }
            }
            let t = self.place_type(&base).unwrap_or(pt);
            if !shared(&t) {
                for q in self.loan_subpaths(&t, &base) {
                    if self.place_type(&q).is_some_and(|qt| shared(&qt)) {
                        continue;
                    }
                    if !r.contains(&q) {
                        r.push(q);
                    }
                }
            }
        }
        r
    }
    /// Refuse a loan place that is not in one of the states an operation allows.
    fn check_loan(&mut self, p: &Path, allowed: &[LState], l: usize) {
        let s = self.lstate(p);
        if !allowed.contains(&s) {
            self.refuse(l, "borrow-conflict", format!("{p} is {} while it is used here", s.words()));
            return;
        }
        if !allowed.contains(&LState::Quarantine) {
            for q in self.memory_of(p) {
                if self.lstate(&q) == LState::Quarantine {
                    self.refuse(l, "borrow-conflict", format!("{p} is in quarantine while it is used here"));
                    return;
                }
            }
        }
    }
    /// The longest part of `p` whose type is a loan, else `p` where it is one.
    fn loan_prefix(&mut self, p: &Path) -> Option<Path> {
        let mut best = None;
        for i in 0..=p.way.len() {
            let pre = Path { root: p.root, way: p.way[..i].to_vec() };
            if self.place_type(&pre).is_some_and(|t| Self::loan_ty(&t)) {
                best = Some(pre);
            }
        }
        best
    }
    /// The loan place an expression stands for: a loan, a borrow of one, a part
    /// of one, or whole pages behind an owner. None where there is none.
    fn canon_loan(&mut self, e: &Ep) -> Option<Path> {
        let mut x = e;
        loop {
            match &x.k {
                K::Un("&" | "&mut" | "&out" | "*", a) => x = a,
                K::Gen(a, _) => x = a,
                _ => break,
            }
        }
        let p = self.path(x)?;
        if let Some(pre) = self.loan_prefix(&p) {
            return Some(pre);
        }
        if Self::loan_ty(&self.t(e)) {
            return Some(p);
        }
        Self::loan_ty(&self.t(e)).then_some(p)
    }
    /// The ways from a place to the loans its type holds.
    fn loan_ways(&mut self, t: &T, way: &mut Vec<Step>, out: &mut Vec<Vec<Step>>, depth: usize) {
        if depth > 8 {
            return;
        }
        let mut t = t;
        loop {
            match t {
                T::Ref(_, x) => t = x,
                T::N(n, a, ..) if matches!(*n, "optional" | "own" | "common" | "secret" | "unwritten") && !a.is_empty() => t = &a[0],
                _ => break,
            }
        }
        if Self::loan_ty(t) {
            out.push(way.clone());
            return;
        }
        if let Some(el) = t.element().cloned() {
            if let T::Array(n, _) = t {
                if let Ok(cnt) = n.parse::<usize>() {
                    if cnt <= 64 {
                        for i in 0..cnt {
                            way.push(Step::Index(i.to_string()));
                            self.loan_ways(&el, way, out, depth + 1);
                            way.pop();
                        }
                        return;
                    }
                }
            }
            way.push(Step::Index("*".to_string()));
            self.loan_ways(&el, way, out, depth + 1);
            way.pop();
            return;
        }
        if let T::Tuple(parts) = t {
            for (i, (n, pt)) in parts.iter().enumerate() {
                let pt = pt.clone();
                way.push(if n.is_empty() { Step::Part(i.to_string()) } else { Step::Field(*n) });
                self.loan_ways(&pt, way, out, depth + 1);
                way.pop();
            }
            return;
        }
        for (n, ft) in self.s.members(t) {
            let ft = ft.clone();
            way.push(Step::Field(n));
            self.loan_ways(&ft, way, out, depth + 1);
            way.pop();
        }
    }
    fn loan_subpaths(&mut self, t: &T, base: &Path) -> Vec<Path> {
        let mut ways = vec![];
        self.loan_ways(t, &mut vec![], &mut ways, 0);
        ways.into_iter().map(|w| Path { root: base.root, way: [base.way.clone(), w].concat() }).collect()
    }
    /// The loans an argument list gives to a dispatch, in the order given.
    fn dispatch_loans(&mut self, ar: &crate::base::ast::Args) -> Vec<Path> {
        let mut r: Vec<Path> = vec![];
        for (_, x) in ar {
            if let Some(p) = self.canon_loan(x) {
                if !r.contains(&p) {
                    r.push(p);
                }
            }
        }
        r
    }
    /// The loans the ticket an expression yields holds.
    fn ticket_loans_of(&mut self, e: &Ep) -> Vec<Path> {
        if let Some(p) = self.path(e) {
            if let Some(v) = self.ticket_holds.get(&p) {
                return v.clone();
            }
        }
        match &e.k {
            K::Un(_, a) | K::Try(a) | K::Gen(a, _) | K::As(a, _) => self.ticket_loans_of(a),
            K::Call(f, ar) => {
                let info = self.s.i(e).clone();
                if matches!(info.derived, Some("dispatch")) {
                    return self.dispatch_loans(ar);
                }
                let mut r: Vec<Path> = vec![];
                let mut add = |r: &mut Vec<Path>, v: Vec<Path>| {
                    for p in v {
                        if !r.contains(&p) {
                            r.push(p);
                        }
                    }
                };
                if let Some(recv) = info.receiver.as_ref() {
                    let v = self.ticket_loans_of(recv);
                    add(&mut r, v);
                }
                for (_, x) in ar {
                    if let Some(p) = self.canon_loan(x) {
                        add(&mut r, vec![p]);
                    } else {
                        let v = self.ticket_loans_of(x);
                        add(&mut r, v);
                    }
                }
                let _ = f;
                r
            }
            K::Fld(a, _) | K::Idx(a, _) => {
                if let Some(p) = self.path(a) {
                    if let Some(v) = self.ticket_holds.get(&p) {
                        return v.clone();
                    }
                }
                self.ticket_loans_of(a)
            }
            _ => {
                let mut r: Vec<Path> = vec![];
                for z in e.parts() {
                    for p in self.ticket_loans_of(z) {
                        if !r.contains(&p) {
                            r.push(p);
                        }
                    }
                }
                r
            }
        }
    }
    /// The fields of a result type, by their way and type.
    fn field_list(&mut self, t: &T) -> Vec<(Vec<Step>, T)> {
        if let T::Tuple(parts) = t {
            return parts.iter().enumerate().map(|(i, (n, ft))| {
                (vec![if n.is_empty() { Step::Part(i.to_string()) } else { Step::Field(*n) }], ft.clone())
            }).collect();
        }
        self.s.members(t).into_iter().map(|(n, ft)| (vec![Step::Field(n)], ft)).collect()
    }
    /// Places of a wait, hand-over or run result that stand for given loans:
    /// the fields for the loans not given behind a borrow, in order.
    fn field_aliases(&mut self, rty: &T, pairs: &[(Path, bool)]) -> Vec<(Vec<Step>, Path, u8)> {
        let mut r = vec![];
        if Self::loan_ty(rty) {
            if pairs.len() == 1 {
                r.push((vec![], pairs[0].0.clone(), 1));
            }
            return r;
        }
        let fields = self.field_list(rty);
        let mut rest: Vec<Path> = pairs.iter().filter(|p| !p.1).map(|p| p.0.clone()).collect();
        for (way, ft) in fields {
            let base = |t: &T| {
                let mut t = t;
                loop {
                    match t {
                        T::Ref(_, x) => t = x,
                        T::N(n, a, ..) if *n == "moving" && !a.is_empty() => t = &a[0],
                        _ => return t.clone(),
                    }
                }
            };
            let want = base(&ft);
            let at = rest.iter().position(|p| self.place_type(p).is_some_and(|pt| base(&pt) == want))
                .unwrap_or(0);
            if at < rest.len() {
                r.push((way, rest.remove(at), 1));
            }
        }
        r
    }
    fn describe_parts(&mut self, vi: &mut ValInfo, parts: Vec<(Vec<Step>, Ep)>) {
        for (way, x) in parts {
            let sub = self.describe(&x);
            if sub.is_ticket {
                vi.is_ticket = true;
                let loans = sub.ticket.clone();
                let add: Vec<Path> = loans.iter().filter(|p| !vi.ticket.contains(p)).cloned().collect(); vi.ticket.extend(add);
                vi.subholds.push((way.clone(), loans));
            }
            let root_alias = sub.alias.iter().any(|(w, _, _)| w.is_empty());
            for (w, p, act) in sub.alias {
                vi.alias.push(([way.clone(), w].concat(), p, act));
            }
            if !root_alias {
                if let Some(p) = self.canon_loan(&x) {
                    if Self::loan_ty(&self.t(&x)) {
                        vi.alias.push((way, p, 0));
                    }
                }
            }
        }
    }
    /// What a value carries: a ticket of loans, and the places that afterwards
    /// stands for those loans.
    fn describe(&mut self, e: &Ep) -> ValInfo {
        let mut vi = ValInfo::default();
        match &e.k {
            K::Un(_, a) | K::Try(a) | K::Gen(a, _) | K::As(a, _) => return self.describe(a),
            K::OrElse(a, b) => {
                for z in [a, b] {
                    let s = self.describe(z);
                    vi.is_ticket = vi.is_ticket || s.is_ticket;
                    let add: Vec<Path> = s.ticket.into_iter().filter(|p| !vi.ticket.contains(p)).collect(); vi.ticket.extend(add);
                    vi.alias.extend(s.alias);
                    vi.subholds.extend(s.subholds);
                }
                return vi;
            }
            K::Lend(..) => ValInfo::default(),
            K::Call(_, ar) => {
                let info = self.s.i(e).clone();
                let rt = self.t(e);

                if matches!(info.derived, Some("dispatch")) {
                    vi.ticket = self.dispatch_loans(ar);
                    vi.is_ticket = true;
                    return vi;
                }
                if matches!(info.derived, Some("run")) {
                    let mut pairs: Vec<(Path, bool)> = vec![];
                    for (_, x) in ar {
                        if let Some(p) = self.canon_loan(x) {
                            pairs.push((p, self.t(x).is_ref()));
                        }
                    }
                    vi.alias = self.field_aliases(&rt, &pairs);
                    return vi;
                }
                if info.ctor.is_some() {
                    let fields = self.field_list(&rt);
                    let mut parts: Vec<(Vec<Step>, Ep)> = vec![];
                    for (i, (n, x)) in ar.iter().enumerate() {
                        let way = match n {
                            Some(n) => vec![Step::Field(*n)],
                            None => fields.get(i).map(|f| f.0.clone()).unwrap_or_else(|| vec![Step::Index(i.to_string())]),
                        };
                        parts.push((way, x.clone()));
                    }
                    self.describe_parts(&mut vi, parts);
                    return vi;
                }
                let (owner, name) = info.func.map_or((String::new(), String::new()), |g| {
                    let d = self.s.d(g);
                    (d.owner.clone().unwrap_or_default().to_string(), d.name.to_string())
                });
                let recv = info.receiver.clone();
                if owner == "ticket" && matches!(name.as_str(), "wait" | "hand_over") {
                    let loans = recv.as_ref().map_or(vec![], |r| self.ticket_loans_of(r));
                    let rty = self.t(recv.as_ref().unwrap());
                    let hs: Vec<bool> = rty.args().iter().skip(1).filter(|h| Self::loan_ty(h))
                        .map(|h| h.is_ref()).collect();
                    let pairs: Vec<(Path, bool)> = loans.iter().enumerate()
                        .map(|(i, p)| (p.clone(), hs.get(i).copied().unwrap_or(false))).collect();
                    vi.alias = self.field_aliases(&rt, &pairs);
                    return vi;
                }
                if owner == "moving" && name == "wait" {
                    if let (Some(r), Some(p)) = (recv.as_ref(), recv.as_ref().and_then(|r| self.canon_loan(r))) {
                        let _ = r;
                        vi.alias.push((vec![], p, 1));
                    }
                    return vi;
                }
                if owner == "own" && name == "another" {
                    if let Some(p) = recv.as_ref().and_then(|r| self.canon_loan(r)) {
                        vi.alias.push((vec![], p, 2));
                    }
                    return vi;
                }
                if owner == "lent" && matches!(name.as_str(), "another" | "allow" | "into_common") {
                    if let Some(p) = recv.as_ref().and_then(|r| self.canon_loan(r)) {
                        let kind = if name == "another" { 2 } else { 1 };
                        vi.alias.push((vec![], p, kind));
                    }
                    return vi;
                }
                if self.s.holds(&rt, &|x| x.n() == "ticket") {
                    vi.is_ticket = true;
                    let mut cand: Vec<Ep> = info.receiver.iter().cloned().collect();
                    cand.extend(ar.iter().map(|a| a.1.clone()));
                    for x in cand {
                        if let Some(p) = self.canon_loan(&x) {
                            if !vi.ticket.contains(&p) {
                                vi.ticket.push(p);
                            }
                        } else {
                            for p in self.ticket_loans_of(&x) {
                                if !vi.ticket.contains(&p) {
                                    vi.ticket.push(p);
                                }
                            }
                        }
                    }
                    return vi;
                }
                if name == "replace" && Self::loan_ty(&rt) {
                    // What came out is the loan the receiver place held.
                    if let Some(p) = recv.as_ref().and_then(|r| self.canon_loan(r)) {
                        vi.alias.push((vec![], p, 1));
                    }
                    return vi;
                }
                if Self::loan_ty(&rt) {
                    let mut cand: Vec<Path> = vec![];
                    let mut all: Vec<Ep> = info.receiver.iter().cloned().collect();
                    all.extend(ar.iter().map(|a| a.1.clone()));
                    for x in all {
                        if let Some(p) = self.canon_loan(&x) {
                            cand.push(p);
                        }
                    }
                    if cand.len() == 1 {
                        vi.alias.push((vec![], cand[0].clone(), 1));
                    }
                    return vi;
                }
                vi
            }
            K::Arr(parts) => {
                for (i, x) in parts.iter().enumerate() {
                    let way = vec![Step::Index(i.to_string())];
                    let sub = self.describe(x);
                    if sub.is_ticket {
                        vi.is_ticket = true;
                        let loans = sub.ticket.clone();
                        let add: Vec<Path> = loans.iter().filter(|p| !vi.ticket.contains(p)).cloned().collect(); vi.ticket.extend(add);
                        vi.subholds.push((way.clone(), loans));
                    }
                    let root_alias = sub.alias.iter().any(|(w, _, _)| w.is_empty());
                    for (w, p, act) in sub.alias {
                        vi.alias.push(([way.clone(), w].concat(), p, act));
                    }
                    if !root_alias {
                        if let Some(p) = self.canon_loan(x) {
                            vi.alias.push((way, p, 0));
                        }
                    }
                }
                vi
            }
            _ => {
                if let Some(p) = self.path(e) {
                    if let Some(v) = self.ticket_holds.get(&p) {
                        vi.ticket = v.clone();
                        vi.is_ticket = true;
                    }
                    let pt = self.place_type(&p);
                    if pt.as_ref().is_some_and(|t| Self::loan_ty(t)) {
                        let c = self.loan_prefix(&p).unwrap_or(p);
                        vi.alias.push((vec![], c, 0));
                    }
                    return vi;
                }
                let mut r: Vec<Path> = vec![];
                for z in e.parts() {
                    let s = self.describe(z);
                    if s.is_ticket {
                        vi.is_ticket = true;
                    }
                    for p in s.ticket {
                        if !r.contains(&p) {
                            r.push(p);
                        }
                    }
                    vi.alias.extend(s.alias);
                    vi.subholds.extend(s.subholds);
                }
                vi.ticket = r;
                vi
            }
        }
    }
    /// Apply a described value at a place: its ticket, its loan aliases.
    fn apply_described(&mut self, base: &Path, vi: &ValInfo) {
        if vi.is_ticket {
            self.ticket_holds.insert(base.clone(), vi.ticket.clone());
        }
        for (way, loans) in &vi.subholds {
            let p = Path { root: base.root, way: [base.way.clone(), way.clone()].concat() };
            self.ticket_holds.insert(p, loans.clone());
        }
        let mut mine: Vec<Path> = vec![];
        for (way, p, act) in &vi.alias {
            let at = Path { root: base.root, way: [base.way.clone(), way.clone()].concat() };
            if *act == 2 {
                self.merge_memory(&at, p);
                self.set_lstate(&at, LState::Held);
            } else {
                self.merge_loan(&at, p);
                if *act == 1 {
                    self.set_lstate(&at, LState::Held);
                }
            }
            mine.push(at);
        }
        let _ = mine;
    }
    /// A record, union or array of the program that has a borrow as a part.
    fn holder(&self, t: &T) -> bool {
        matches!(t, T::Array(..) | T::N(..)) && self.s.borrows(t) && !self.s.is_borrow(t)
    }
    /// Ends the place with its variable, though something may still borrow it?
    fn dies(&self, q: &Path, t: &T) -> bool {
        !self.s.borrows(t) || self.holder(t) && !q.leaves()
    }
    /// The way to a part, and out of the value where the part is a borrow.
    fn part(&self, p: Path, s: Step, e: &Ep) -> Path {
        let p = p.then(s);
        match &self.s.i(e).ty {
            t if t.is_ref() => p.then(Step::Out(t.is_mut())),
            _ => p,
        }
    }
    fn is_entity(t: &T) -> bool {
        matches!(t, T::Mod(_) | T::Param(_) | T::Ctor(_) | T::Word(_) | T::Platform(_))
    }
    /// The place that an expression names.
    fn path(&self, e: &Ep) -> Option<Path> {
        match &e.k {
            K::Id(n) => Some(Path { root: n, way: vec![] }),
            K::Fld(a, _) if Self::is_entity(&self.s.i(a).ty) => {
                Some(Path { root: name(&format!("static {}", text(e))), way: vec![] })
            }
            K::Fld(a, n) => self.path(a).map(|p| self.part(p, Step::Field(n), e)),
            K::Idx(a, i) if i.is_range() => self.path(a).map(|p| p.then(Step::Part(text(i)))),
            K::Idx(a, i) => self.path(a).map(|p| self.part(p, Step::Index(text(i)), e)),
            K::Idxn(a, _) => self.path(a).map(|p| p.then(Step::Part(text(e)))),
            K::Un("*", a) | K::Gen(a, _) => self.path(a),
            _ => None,
        }
    }
    /// The type of the place, along its way from the type of its variable.
    fn place_type(&mut self, p: &Path) -> Option<T> {
        let mut cur = self.ty.get(p.root)?.deref().clone();
        for s in &p.way {
            match s {
                Step::Field(n) => {
                    while matches!(cur.n(), "own" | "lent" | "common" | "smooth" | "flat" | "secret" | "moving")
                        && !cur.args().is_empty()
                    {
                        cur = cur.arg(0).deref().clone();
                    }
                    cur = self.s.members(&cur).into_iter().find(|(f, _)| f == n)?.1;
                }
                Step::Index(_) | Step::Part(_) => {
                    if let Some(el) = cur.element().cloned() {
                        cur = el;
                    } else if matches!(cur.n(), "own" | "lent" | "common" | "optional") && !cur.args().is_empty() {
                        let a = cur.arg(0).clone();
                        cur = a.element().cloned().unwrap_or_else(|| a.deref().clone());
                    } else if cur.is_ref() {
                        cur = cur.deref().clone();
                    }
                }
                Step::Out(_) => cur = cur.deref().clone(),
            }
        }
        Some(cur)
    }
    /// Can a write to the place free or move what it holds, as an owner does?
    fn place_linear(&mut self, p: &Path) -> bool {
        self.place_type(p).is_some_and(|t| self.s.linear(&t) || self.s.linear(t.deref()))
    }
    /// What a `&` inside a value of this type reaches.
    fn through(&mut self, t: &T) -> T {
        let t = t.deref().clone();
        if t.is_ref() {
            return t.deref().clone();
        }
        if let Some(el) = t.element() {
            let el = el.clone();
            return self.through(&el);
        }
        if matches!(t.n(), "optional" | "own" | "lent" | "common" | "secret" | "moving" | "unwritten") && !t.args().is_empty() {
            let a = t.arg(0).clone();
            return self.through(&a);
        }
        if let Some(d) = t.decl() {
            if self.s.d(d).kind == "union" {
                for (_, fs) in self.s.cases(d) {
                    for (_, f) in fs {
                        if self.s.borrows(&f) {
                            let f = f.clone();
                            return self.through(&f);
                        }
                    }
                }
            } else {
                for (_, f) in self.s.members(&t) {
                    if self.s.borrows(&f) {
                        return self.through(&f);
                    }
                }
            }
        }
        // A wrapper without fields of its own (`unwritten[T]` and the like) reaches
        // what its argument reaches.
        for a in t.args() {
            if self.s.borrows(&a) {
                let a = a.clone();
                return self.through(&a);
            }
        }
        t
    }
    /// Does a value of this type hold the owner of a value of the other type?
    fn owns(&mut self, t: &T, pointee: &T, seen: &mut Vec<Name>) -> bool {
        let t = t.deref();
        if t.n() == "own" && !t.args().is_empty() {
            let a = t.arg(0).deref();
            if a == pointee || a.element().is_some_and(|e| e.deref() == pointee) {
                return true;
            }
        }
        if let Some(el) = t.element() {
            let el = el.clone();
            if self.owns(&el, pointee, seen) {
                return true;
            }
        }
        if matches!(t.n(), "optional" | "own" | "lent" | "common" | "secret" | "moving" | "unwritten") && !t.args().is_empty() {
            let a = t.arg(0).clone();
            if self.owns(&a, pointee, seen) {
                return true;
            }
        }
        let Some(d) = t.decl() else { return false };
        if seen.contains(&self.s.d(d).name) {
            return false;
        }
        seen.push(self.s.d(d).name);
        let r = self.s.members(t).iter().any(|(_, f)| {
            let f = f.clone();
            self.owns(&f, pointee, seen)
        });
        seen.pop();
        r
    }
    /// Does the access to `p` reach what the loan `q` reaches through a `&`?
    /// `q` goes through the `&` stored at its place before the first `Out(false)`:
    /// writing that place itself only replaces the stored `&`, but writing a place
    /// that holds an owner may end what the stored `&` holds.
    fn out_hits(&mut self, p: &Path, q: &Path, writes: bool, m: bool) -> bool {
        if p.root != q.root || !(writes || m) {
            return false;
        }
        let Some(k) = q.way.iter().position(|s| *s == Step::Out(false)) else { return false };
        let pre = Path { root: q.root, way: q.way[..k].to_vec() };
        if pre.heads(p) {
            // The written place lies in the place that holds the `&`: the stored
            // reference, or the copy taken from it, is not touched in what it holds.
            return false;
        }
        let (Some(pt), Some(wt)) = (self.place_type(&pre), self.place_type(p)) else {
            return self.place_linear(p);
        };
        let pointee = self.through(&pt);
        self.owns(&wt, &pointee, &mut vec![])
    }
    /// Do both go through the `&` stored at one place? Then they reach one pointee:
    /// a write through one meets a reading loan of the other, and conversely.
    fn through_hits(&self, p: &Path, q: &Path) -> bool {
        if p.root != q.root {
            return false;
        }
        let (Some(a), Some(b)) = (
            p.way.iter().position(|s| matches!(s, Step::Out(_))),
            q.way.iter().position(|s| matches!(s, Step::Out(_))),
        ) else {
            return false;
        };
        let pa = Path { root: p.root, way: p.way[..a].to_vec() };
        let pb = Path { root: q.root, way: q.way[..b].to_vec() };
        pa.heads(&pb) && pb.heads(&pa)
    }
    /// A write through the `&` stored at one place of a value, while a loan holds
    /// what the `&` stored at another place of the same value reaches: the two
    /// stored references may point at one object, so the write may reach it.
    /// Only where the pointees have one type can they be one object.
    fn through_alias(&mut self, p: &Path, q: &Path) -> bool {
        if p.root != q.root {
            return false;
        }
        // The written place goes through a `&`; the loan either goes through the
        // `&` at its place or stands for a place that holds references (a list
        // lent as a slice, say), which reaches what they point at.
        let Some(a) = p.way.iter().position(|s| matches!(s, Step::Out(_))) else { return false };
        let pa = Path { root: p.root, way: p.way[..a].to_vec() };
        let (pb, q_plain) = match q.way.iter().position(|s| *s == Step::Out(false)) {
            Some(b) => (Path { root: q.root, way: q.way[..b].to_vec() }, false),
            None => (q.clone(), true),
        };
        if pa.heads(&pb) && pb.heads(&pa) {
            // Through one `&`: `through_hits` has it where both go through.
            return q_plain;
        }
        let (Some(ta), Some(tb)) = (self.place_type(&pa), self.place_type(&pb)) else { return false };
        if q_plain && !self.s.borrows(&tb) {
            return false;
        }
        let (ta, tb) = (self.through(&ta), self.through(&tb));
        ta == tb || ta.is_any() || tb.is_any()
    }
    /// Do both loans go through a `&` stored at different places of one value, to pointees of
    /// one type? Then they may reach one object, however either was read out.
    fn stored_pair(&mut self, p: &Path, q: &Path) -> bool {
        if p.root != q.root {
            return false;
        }
        let (Some(a), Some(b)) = (
            p.way.iter().position(|s| matches!(s, Step::Out(_))),
            q.way.iter().position(|s| matches!(s, Step::Out(_))),
        ) else {
            return false;
        };
        let pa = Path { root: p.root, way: p.way[..a].to_vec() };
        let pb = Path { root: q.root, way: q.way[..b].to_vec() };
        if pa.heads(&pb) && pb.heads(&pa) {
            return false;
        }
        let (Some(ta), Some(tb)) = (self.place_type(&pa), self.place_type(&pb)) else { return false };
        let (ta, tb) = (self.through(&ta), self.through(&tb));
        ta == tb || ta.is_any() || tb.is_any()
    }
    /// The place is read, or written, borrowed for writing or moved.
    fn access(&mut self, p: &Path, writes: bool, l: usize, live: &Names) {
        self.n.accesses += 1;
        let (p, writes) = (&p.until_copy(), writes && !p.copied());
        for f in &mut self.passes {
            if (f.outside.contains(p.root) || p.root.starts_with("static ")) && !(p.way.is_empty() && f.folds.contains(p.root)) {
                f.did.insert((p.clone(), writes, l));
            }
        }
        let here = self.around.last().copied();
        // An access through a local reference reaches what the reference reaches:
        // writing `node.value` writes the pointee of `node`, whose loans stand on
        // `node` itself. A parameter's loans are not followed: they name places
        // the parameter has taken up, not a pointee of this access.
        let mut effs = vec![(p.clone(), writes)];
        if self.ty.get(p.root).is_some_and(|t| t.is_ref())
            && !self.sig.params.iter().any(|pr| pr.0 == p.root)
        {
            // Only the loans of the reference itself are followed, not the loans it
            // inherited from its source (a map's taken-up words, say): those stand
            // on other variables than the one it was taken from.
            if let Some(own) = self.own.get(p.root).copied() {
            effs.extend(self.loans.get(p.root).into_iter().flatten()
                .filter(|(q, _)| q.root == own).map(|(q, m)| (q.clone(), *m)));
            }
        }
        let cand: Vec<(Name, Loans)> = live.iter().filter(|v| **v != p.root)
            .map(|v| (*v, self.loans.get(v).cloned().unwrap_or_default())).collect();
        for (v, loans) in &cand {
            let hit = effs.iter().enumerate()
                .flat_map(|(i, (e, em))| loans.iter().map(move |(q, m)| (i, e, em, q, m)))
                .find(|(i, e, em, q, m)| {
                    // A loan of the accessed reference that stands on another live
                    // name, at the same place with the same mode or at a part of it,
                    // is the same borrow told twice (a loop source and its element,
                    // say): it does not meet itself. At the same place with another
                    // mode it does meet: a writing loan and a reading one.
                    !(*i > 0 && ((*e == *q && **em == **m)
                        || (**em == **m && e.way.len() != q.way.len() && (e.heads(q) || q.heads(e)))))
                        && ((e.overlaps(q) || self.out_hits(e, q, writes, **m) || self.through_hits(e, q)
                            || (writes && self.through_alias(e, q)))
                            && (writes || **m) && !self.by_passes(v, q, e, here.as_ref()))
                }).map(|(_, _, _, q, m)| (q, m));
            if let Some((q, m)) = hit {
                let done = if writes { "written" } else { "read" };
                let how = if *m { "writing" } else { "reading" };
                let text = format!("{p} is {done} while {v} borrows {q} for {how}");
                return self.refuse(l, "borrow-conflict", text);
            }
        }
    }
    /// Do two jobs that one loop starts name the places? Then the solver decides, as for the passes of a loop.
    fn by_passes(&self, v: Name, q: &Path, p: &Path, here: Option<&*const Loop>) -> bool {
        self.starting == Some(v) && here.is_some() && self.lent.get(&(v, q.clone())) == here && p.meets_index(q)
    }
    /// Two passes that run at the same time touch one place, one of them writing.
    fn check_passes(&mut self, f: Passes) {
        let did: Vec<_> = f.did.into_iter().collect();
        for (i, (p, w, l)) in did.iter().enumerate() {
            for (q, v, m) in &did[i..] {
                if (*w || *v) && p.overlaps(q) && !p.meets_index(q) && !p.is_length(q) {
                    let (p, l) = if *w { (p, *l) } else { (q, *m) };
                    return self.refuse(l, "passes-conflict", format!("every pass writes {p}, or one writes what others read"));
                }
            }
        }
    }
    /// What a borrow of the place reaches.
    fn reach(&self, p: &Path, writes: bool) -> Loans {
        let mut r = Loans::from([(p.clone(), writes)]);
        let held = self.ty.get(p.root).is_some_and(|t| self.holder(t));
        // What a value behind `&mut` has taken up is not written with it.
        let around = self.ty.get(p.root).is_some_and(|t| t.is_mut() && self.s.borrows(t.deref()));
        for (q, m) in self.loans.get(p.root).into_iter().flatten() {
            if held || p.copied() {
                r.insert((q.clone(), writes && *m));
                continue;
            }
            let way = [&q.way[..], &p.way[..]].concat();
            r.insert((Path { root: q.root, way }, writes && (*m || !around)));
        }
        r
    }
    /// What the value of the expression borrows.
    fn value(&mut self, e: &Ep, live: &Names) -> Loans {
        let begin = self.begin.take();
        let begin = begin.as_ref().unwrap_or(live);
        let only_read = std::mem::take(&mut self.only_read);
        if let K::Un(op @ ("&" | "&mut" | "&out"), a) = &e.k {
            self.n.borrows += 1;
            self.inner(a, live);
            return match self.path(a) {
                None => self.part_of_result(a, live),
                Some(p) => {
                    if !self.loan_suppress {
                        if let Some(c) = self.loan_prefix(&p) {
                            let allowed: &[LState] = if loan_plant() == 4 {
                                &[LState::Held, LState::Moving, LState::Quarantine]
                            } else {
                                &[LState::Held, LState::Moving]
                            };
                            self.check_loan(&c, allowed, e.l);
                        } else {
                            self.check_container(&p, e.l);
                        }
                    }
                    self.access(&p, *op != "&", e.l, begin);
                    self.reach(&p, *op != "&")
                }
            };
        }
        if let K::Lend(x, holder, _) = &e.k {
            // While a `space.tables()` guard of the holder lives, its
            // context lends nothing to that space.
            if let Some(root) = self.source_root(holder) {
                if let Some(guard) = self.space_guards.iter().find(|(_, r)| **r == root).map(|(g, _)| *g) {
                    self.refuse(e.l, "borrow-conflict", format!("{root} is lent to while its guard {guard} lives"));
                }
            }
            let place = self.canon_loan(x);
            if let Some(p) = &place {
                self.check_loan(p, &[LState::Held], e.l);
            }
            let was = self.loan_suppress;
            self.loan_suppress = true;
            for z in e.parts() {
                self.value(z, live);
            }
            self.loan_suppress = was;
            if let Some(p) = place {
                self.set_lstate(&p, LState::Gone);
                self.loan_fails.push((vec![p], LState::Held, e.l, vec![], 0));
            }
            if let Some(op) = self.path(x) {
                self.gone_paths.insert(op);
            }
            return Loans::new();
        }
        if matches!(e.k, K::Lit(..) | K::Dot(_) | K::Uninit) {
            return Loans::new();
        }
        let t = self.t(e);
        if let Some(p) = self.path(e).filter(|_| !matches!(e.k, K::Gen(..))) {
            if !self.loan_suppress {
                if let Some(c) = self.loan_prefix(&p) {
                    let allowed: &[LState] = if loan_plant() == 4 {
                        &[LState::Held, LState::Moving, LState::Quarantine]
                    } else {
                        &[LState::Held, LState::Moving]
                    };
                    self.check_loan(&c, allowed, e.l);
                } else if !t.is_ref() {
                    self.check_container(&p, e.l);
                }
            }
            self.inner(e, live);
            if t.is_ref() {
                let writes = t.is_mut() && !only_read;
                self.access(&p, writes, e.l, begin);
                return self.reach(&p, writes);
            }
            let moves = self.s.linear(&t);
            self.access(&p, moves, e.l, live);
            let mut held = if may_hold(self.s, &t) { self.loans.get(p.root).cloned().unwrap_or_default() } else { Loans::new() };
            if let K::Un("*", a) = &e.k {
                // A copy out of the place a reference reaches holds what the value
                // there holds, not the place itself: each loan of the reference
                // onto that place becomes a loan through the `&`s it holds.
                if self.t(a).is_ref() {
                    held = held.into_iter().map(|(x, m)| {
                        if x.root != p.root && !x.copied() { (x.then(Step::Out(false)), false) } else { (x, m) }
                    }).collect();
                }
            }
            // A copy of this place holds nothing of the place itself.
            held.retain(|(x, _)| x != &p);
            if self.holder(&t) {
                held.insert((p.then(Step::Out(false)), false));
            }
            return held;
        }
        if let K::Call(..) = e.k {
            return self.call(e, live);
        }
        if let K::Fld(..) | K::Idx(..) | K::Un("*", _) = &e.k {
            let q = self.part_of_result(e, live);
            return if may_hold(self.s, &t) { q } else { Loans::new() };
        }
        let mut r = Loans::new();
        // The parts are computed from left to right; what a later one uses, and what an earlier one gave, lives on.
        let parts: Vec<Ep> = e.parts().into_iter().cloned().collect();
        let base = self.temps;
        let mut now = live.clone();
        for (i, z) in parts.iter().enumerate() {
            let here = with(&now, |x| parts[i + 1..].iter().for_each(|z| named_in(z, x)));
            let q = self.value(z, &here);
            if i + 1 < parts.len() {
                self.hold_part(z, &q, &mut now);
            }
            r.extend(q);
        }
        self.drop_parts(base);
        if may_hold(self.s, &t) { r } else { Loans::new() }
    }
    /// A borrow of a part of what a call or a block gives, `&f(x).y[i]`, reaches what the result reaches,
    /// whatever the type of the part is.
    fn part_of_result(&mut self, e: &Ep, live: &Names) -> Loans {
        match &e.k {
            K::Fld(a, _) | K::Un("*", a) => self.part_of_result(a, live),
            K::Idx(a, i) => {
                let q = self.part_of_result(a, &with(live, |x| named_in(i, x)));
                let base = self.temps;
                let mut now = live.clone();
                self.hold_result(&q, &mut now);
                match &i.k {
                    K::Rng(_, a, b) => {
                        self.value(a, &with(&now, |x| named_in(b, x)));
                        self.value(b, &now);
                    }
                    _ => {
                        self.value(i, &now);
                    }
                }
                self.drop_parts(base);
                q
            }
            _ => {
                self.nameless(e);
                self.value(e, live)
            }
        }
    }
    /// An owner that an expression gives and that is only read or borrowed there has no name that could end it.
    fn nameless(&mut self, e: &Ep) {
        let t = self.t(e);
        let place = matches!(e.k, K::Fld(..) | K::Idx(..) | K::Idxn(..) | K::Un("*", _));
        if !place && !t.is_ref() && self.path(e).is_none() && self.s.linear(&t) {
            self.refuse(e.l, "value-leaked", format!("{} gives {t}, which is only borrowed and has no name to end it by", text(e)));
        }
    }
    fn hold_result(&mut self, q: &Loans, now: &mut Names) {
        let n = name(&format!("an earlier part ({})", self.temps));
        self.temps += 1;
        self.loans.insert(n, q.clone());
        now.insert(n);
    }
    /// A borrow that a part of an expression has given lives until the whole is computed. One that is only written
    /// there, `&x` or a variable, begins with the whole: until then the parts behind it read the place, and none
    /// changes it, or the borrow would reach what a change has ended or moved.
    fn hold_part(&mut self, z: &Ep, q: &Loans, now: &mut Names) {
        let named = self.path(unborrowed(z));
        let borrowed = matches!(z.k, K::Un("&" | "&mut" | "&out", _));
        if q.is_empty() || named.is_none() && !borrowed && !self.s.borrows(&self.t(z)) {
            return;
        }
        let q: Loans = named.map_or_else(|| q.clone(), |p| [(p, false)].into());
        self.hold_result(&q, now);
    }
    fn drop_parts(&mut self, base: usize) {
        for i in base..self.temps {
            self.loans.remove(name(&format!("an earlier part ({i})")));
        }
        self.temps = base;
    }
    /// The indices inside the name of a place.
    fn inner(&mut self, e: &Ep, live: &Names) {
        let index = |f: &mut Self, i: &Ep, live: &Names| match &i.k {
            K::Rng(_, a, b) => {
                f.value(a, &with(live, |x| named_in(b, x)));
                f.value(b, live);
            }
            _ => {
                f.value(i, live);
            }
        };
        match &e.k {
            K::Fld(a, _) | K::Un(_, a) => self.inner(a, live),
            K::Idx(a, i) => {
                self.inner(a, &with(live, |x| named_in(i, x)));
                index(self, i, &with(live, |x| named_in(a, x)));
            }
            K::Idxn(a, is) => {
                self.inner(a, &with(live, |x| is.iter().for_each(|i| named_in(i, x))));
                for (k, i) in is.iter().enumerate() {
                    index(self, i, &with(live, |x| is[k + 1..].iter().chain([a]).for_each(|z| named_in(z, x))));
                }
            }
            _ => {}
        }
    }
    fn call(&mut self, e: &Ep, live: &Names) -> Loans {
        self.n.calls += 1;
        let info = self.s.i(e).clone();
        let K::Call(f, ar) = &e.k else { unreachable!() };
        // The loan state at this call, checked before its arguments are walked.
        let (lowner, lname) = info.func.map_or((String::new(), String::new()), |g| {
            let d = self.s.d(g);
            (d.owner.clone().unwrap_or_default().to_string(), d.name.to_string())
        });
        let lrecv = info.receiver.clone();
        let dispatch_pre = matches!(info.derived, Some("dispatch")).then(|| self.dispatch_loans(ar));
        let run_pre = matches!(info.derived, Some("run")).then(|| self.dispatch_loans(ar));
        let ticket_pre = (lowner == "ticket" && matches!(lname.as_str(), "wait" | "hand_over"))
            .then(|| lrecv.as_ref().map_or(vec![], |r| self.ticket_loans_of(r)));
        let recv_loan = lrecv.as_ref().and_then(|r| self.canon_loan(r));
        let is_loan_op = lowner == "lent" && matches!(lname.as_str(),
            "take_back" | "free" | "allow" | "split" | "another" | "into_common" | "typed" | "typed_common" | "address" | "part" | "before_device" | "before_reading" | "right" | "usage" | "clear_usage" | "join" | "len" | "serves");
        // Work that only reads a loan for `.read` or `.execute` may go on
        // while its memory is in quarantine: the holder only reads it too.
        let read_ok = |this: &mut Self, p: &Path| {
            let rep = Self::loan_rep(&this.loan_groups, p);
            this.loan_kind.get(&rep).copied().unwrap_or(0) == 1
                && this.place_type(p).is_some_and(|t| matches!(t.deref().lent_for().as_ref(), ".read" | ".execute"))
        };
        if let Some(loans) = &dispatch_pre {
            for p in loans.clone() {
                let mut allowed: Vec<LState> = vec![LState::Held, LState::Moving];
                if loan_plant() == 1 || read_ok(self, &p) {
                    allowed.push(LState::Quarantine);
                }
                self.check_loan(&p, &allowed, e.l);
            }
        }
        if let Some(loans) = &run_pre {
            for p in loans.clone() {
                let mut allowed: Vec<LState> = vec![LState::Held, LState::Moving];
                if read_ok(self, &p) {
                    allowed.push(LState::Quarantine);
                }
                self.check_loan(&p, &allowed, e.l);
            }
        }
        if lowner == "moving" && matches!(lname.as_str(), "wait" | "free") {
            if let Some(p) = &recv_loan {
                self.check_loan(p, &[LState::Held, LState::Moving], e.l);
            }
        } else if lowner == "lent" && lname == "free" {
            if let Some(p) = &recv_loan {
                self.check_loan(p, &[LState::Held, LState::Quarantine], e.l);
            }
        } else if lowner == "lent" && matches!(lname.as_str(), "take_back" | "allow" | "into_common" | "split") {
            if let Some(p) = &recv_loan {
                let allowed: &[LState] = if loan_plant() == 5 {
                    &[LState::Held, LState::Quarantine]
                } else {
                    &[LState::Held]
                };
                self.check_loan(p, allowed, e.l);
            }
        } else if lowner == "lent" && lname == "another" {
            if let Some(p) = &recv_loan {
                self.check_loan(p, &[LState::Held, LState::Moving], e.l);
            }
        } else if lowner == "lent" && matches!(lname.as_str(), "address" | "part" | "before_device" | "before_reading" | "typed" | "typed_common" | "right" | "usage" | "clear_usage" | "len" | "serves") {
            if let Some(p) = &recv_loan {
                self.check_loan(p, &[LState::Held], e.l);
            }
        } else if matches!(lname.as_str(), "swap" | "replace" | "take") {
            // Moving, copying or exchanging a container that holds a loan in
            // quarantine is refused as a whole; each part stays usable.
            let mut cand: Vec<Ep> = info.receiver.iter().cloned().collect();
            cand.extend(ar.iter().map(|a| a.1.clone()));
            let mut seen: Vec<Path> = vec![];
            for x in cand {
                if let Some(pp) = self.path(unborrowed(&x)) {
                    if !seen.contains(&pp) {
                        seen.push(pp.clone());
                        if self.loan_prefix(&pp).is_none() {
                            self.check_container(&pp, e.l);
                        } else if let Some(c) = self.canon_loan(&x) {
                            self.check_loan(&c, &[LState::Held], e.l);
                        }
                    }
                }
            }
        } else if lowner == "batch_of" && lname == "add" {
            if let Some(p) = ar.first().and_then(|a| self.canon_loan(&a.1)) {
                self.check_loan(&p, &[LState::Held, LState::Moving], e.l);
            }
        } else if dispatch_pre.is_none() && run_pre.is_none() && !is_loan_op
            && lowner != "ticket" && lowner != "moving" && lowner != "batch_of" && info.ctor.is_none() {
            // An ordinary use of a loan place: it must be held, not lent away.
            let mut cand: Vec<Ep> = info.receiver.iter().cloned().collect();
            cand.extend(ar.iter().map(|a| a.1.clone()));
            for x in cand {
                if let Some(p) = self.canon_loan(&x) {
                    // Behind a plain `&` a loan for `.read` or `.execute` is
                    // only read by the callee, as by a kernel: that goes
                    // while its memory is in quarantine too.
                    let behind_ref = self.t(&x).is_ref() && self.t(&x).mode() != Some("mut");
                    let allowed: Vec<LState> = if lname == "free" || behind_ref && read_ok(self, &p) {
                        vec![LState::Held, LState::Quarantine]
                    } else {
                        vec![LState::Held]
                    };
                    self.check_loan(&p, &allowed, e.l);
                } else if let Some(pp) = self.path(unborrowed(&x)) {
                    if lname != "free" {
                        self.check_container(&pp, e.l);
                    }
                }
            }
        }
        let loan_was = self.loan_suppress;
        self.loan_suppress = true;
        // A set of requests keeps what its operations are given.
        let mut keep = None;
        for z in info.receiver.iter().chain(ar.iter().map(|a| &a.1)) {
            if self.t(z).deref().n() == "work" {
                keep = self.path(unborrowed(z)).map(|p| p.root).or(keep);
            }
        }
        let live = &with(live, |l| l.retain(|v| Some(*v) != keep));
        let scope = match &f.k {
            K::Fld(s, _) if s.id().is_some() && self.t(s).deref().n() == "job_scope" => s.id(),
            _ => None,
        };
        let before = std::mem::replace(&mut self.starting, scope.filter(|_| matches!(&f.k, K::Fld(_, "start_job"))));
        let parts = self.arguments(e, scope, live);
        self.starting = before;
        let parts = self.with_captured(&info, parts, e.l, live);
        self.check_pairs(e.l, info.ctor.is_none(), &parts, keep);
        let lent = |but: Option<&Ep>, to: Name| -> Loans {
            let other = parts.iter().filter(|p| !but.is_some_and(|b| Arc::ptr_eq(b, &p.x)));
            other.flat_map(|p| &p.loans).filter(|q| q.0.root != to).cloned().collect()
        };
        let mut kept: Vec<(Name, Loans)> = keep.iter().map(|k| (*k, lent(None, k))).collect();
        for (_, x) in ar.iter().filter(|a| a.0 == Some("scope")) {
            if let Some(z) = self.path(unborrowed(x)) {
                kept.push((z.root, lent(Some(x), z.root)));
            }
        }
        if let (Some(z), K::Fld(_, "start_job")) = (scope, &f.k) {
            let q = lent(None, z);
            for (q, _) in &q {
                // What two loops lend is told apart by none of them.
                let here = self.around.last().copied().unwrap_or(std::ptr::null());
                let old = *self.lent.entry((z, q.clone())).or_insert(here);
                if old != here {
                    self.lent.insert((z, q.clone()), std::ptr::null());
                }
            }
            // A refused start gives the borrows back: on the failing way they are held again.
            if !q.is_empty() {
                let ps: Vec<Path> = q.iter().map(|(p, _)| p.clone()).collect();
                self.loan_fails.push((ps, LState::Held, e.l, vec![], 0));
            }
            kept.push((z, q));
        }
        kept.extend(self.taken_up(&info, &parts, e.l));
        for (z, q) in kept {
            self.loans.entry(z).or_default().extend(q);
        }
        // Places this call gives away, for the defers that run at the exits:
        // behind a parameter that takes its value, not a borrow of it.
        {
            let ends = info.func.is_some_and(|g| self.s.d(g).has("ends"));
            let params: Vec<(Name, T)> = info.func.filter(|_| info.ctor.is_none())
                .map(|g| self.s.signature(g).params.clone()).unwrap_or_default();
            let by_value = |t: &T| t.mode().is_none();
            if params.first().is_some_and(|(n, t)| *n == "self" && by_value(t))
                && lrecv.as_ref().is_some_and(|r| self.s.linear(&self.t(r)) || lname == "free" || ends) {
                if let Some(r) = &lrecv {
                    if let Some(p) = self.path(r) {
                        self.gone_paths.insert(p);
                    }
                }
            }
            let skip = if params.first().is_some_and(|(n, _)| *n == "self") { 1 } else { 0 };
            for (i, (an, x)) in ar.iter().enumerate() {
                if self.t(x).is_ref() {
                    continue;
                }
                let consumed = self.s.linear(&self.t(x)) && (info.ctor.is_some() || ends
                    || params.iter().find(|(n, _)| an.is_some_and(|a| a == *n)).map_or_else(
                        || params.get(i + skip).is_some_and(|(_, t)| by_value(t)), |(_, t)| by_value(t)));
                if consumed {
                    if let Some(p) = self.path(x) {
                        self.gone_paths.insert(p);
                    }
                }
            }
            if matches!(info.derived, Some("dispatch" | "run")) {
                for (_, x) in ar {
                    let borrowed = matches!(x.k, K::Un("&" | "&mut" | "&out", _));
                    if !borrowed && !self.t(x).is_ref() && self.s.linear(&self.t(x)) {
                        if let Some(p) = self.path(unborrowed(x)) {
                            self.gone_paths.insert(p);
                        }
                    }
                }
            }
        }
        // The state the loans are in after this call, and on its failure.
        if let Some(loans) = &dispatch_pre {
            for p in loans {
                self.set_lstate(p, LState::Ticket);
            }
            if let Some(qp) = ar.first().and_then(|a| self.path(unborrowed(&a.1))) {
                let v = self.queue_loans.entry(qp).or_default();
                for p in loans {
                    if !v.contains(p) { v.push(p.clone()); }
                }
            }
            let loans = loans.clone();
            let qs = ar.first().and_then(|a| self.path(unborrowed(&a.1))).into_iter().collect::<Vec<_>>();
            self.loan_fails.push((loans, LState::Held, e.l, qs, 0));
        } else if let Some(loans) = &run_pre {
            for p in loans {
                self.set_lstate(p, LState::Held);
            }
            if let Some(qp) = ar.first().and_then(|a| self.path(unborrowed(&a.1))) {
                let v = self.queue_loans.entry(qp).or_default();
                for p in loans {
                    if !v.contains(p) { v.push(p.clone()); }
                }
            }
            let loans = loans.clone();
            let qs = ar.first().and_then(|a| self.path(unborrowed(&a.1))).into_iter().collect::<Vec<_>>();
            self.loan_fails.push((loans, if loan_plant() == 3 { LState::Held } else { LState::Quarantine }, e.l, qs, 0));
        } else if lowner == "ticket" && lname == "wait" {
            if let Some(loans) = &ticket_pre {
                for p in loans {
                    self.set_lstate(p, LState::Held);
                }
                let loans = loans.clone();
                self.loan_fails.push((loans, if loan_plant() == 2 { LState::Held } else { LState::Quarantine }, e.l, vec![], 0));
            }
        } else if lowner == "ticket" && lname == "hand_over" {
            if let Some(loans) = &ticket_pre {
                for p in loans {
                    self.set_lstate(p, LState::Moving);
                }
            }
        } else if lowner == "moving" && lname == "wait" {
            if let Some(p) = &recv_loan {
                self.set_lstate(p, LState::Held);
                self.loan_fails.push((vec![p.clone()], LState::Quarantine, e.l, vec![], 0));
            }
        } else if lowner == "moving" && lname == "free" {
            if let Some(p) = &recv_loan {
                self.set_lstate(p, LState::Gone);
            }
        } else if lowner == "lent" && matches!(lname.as_str(), "take_back" | "allow" | "into_common") {
            if let Some(p) = &recv_loan {
                self.set_lstate(p, LState::Gone);
                self.loan_fails.push((vec![p.clone()], LState::Quarantine, e.l, vec![], 1));
            }
        } else if lowner == "lent" && lname == "free" {
            if let Some(p) = &recv_loan {
                self.set_lstate(p, LState::Gone);
            }
        } else if lowner == "lent" && lname == "split" {
            if let Some(p) = &recv_loan {
                self.set_lstate(p, LState::Gone);
            }
        } else if lowner == "lent" && matches!(lname.as_str(), "address" | "part" | "before_device" | "before_reading" | "typed" | "typed_common" | "right" | "usage" | "clear_usage" | "len" | "serves") {
            if let Some(p) = &recv_loan {
                self.check_loan(p, &[LState::Held], e.l);
            }
        } else if lowner == "batch_of" && lname == "add" {
            if let Some(p) = ar.first().and_then(|a| self.canon_loan(&a.1)) {
                self.set_lstate(&p, LState::Gone);
                if let Some(bp) = lrecv.as_ref().and_then(|r| self.path(r)) {
                    let v = self.ticket_holds.entry(bp).or_default();
                    if !v.contains(&p) {
                        v.push(p);
                    }
                }
            }
        } else if lowner == "queue" && lname == "reset" {
            if let Some(qp) = lrecv.as_ref().and_then(|r| self.path(unborrowed(r))) {
                let loans = self.queue_loans.get(&qp).cloned().unwrap_or_default();
                for p in loans {
                    self.set_lstate(&p, LState::Held);
                }
            }
        } else if lowner == "batch_of" && lname == "finish" {
            if let Some(bp) = lrecv.as_ref().and_then(|r| self.path(r)) {
                let loans = self.ticket_holds.remove(&bp).unwrap_or_default();
                for p in loans {
                    self.set_lstate(&p, LState::Gone);
                }
            }
        } else if info.ctor.is_none() {
            let rt = self.t(e);
            if self.s.holds(&rt, &|x| x.n() == "ticket") {
                let mut cand: Vec<Ep> = info.receiver.iter().cloned().collect();
                cand.extend(ar.iter().map(|a| a.1.clone()));
                let mut loans: Vec<Path> = vec![];
                for x in cand {
                    if let Some(p) = self.canon_loan(&x) {
                        if !loans.contains(&p) {
                            loans.push(p);
                        }
                    }
                }
                for p in &loans {
                    self.set_lstate(p, LState::Ticket);
                }
                if !loans.is_empty() {
                    // `uses dispatch x`: only the loans behind x (19.3).
                    if let Some(ns) = info.func.and_then(|f| self.dispatch_names(f)) {
                        let named = self.arg_loans_only(e, &info, Some(&ns));
                        loans.retain(|p| named.contains(p));
                    }
                    let st = if info.func.is_some_and(|f| self.callee_qualifies(f)) {
                        LState::Quarantine
                    } else {
                        LState::Held
                    };
                    let qs = if st == LState::Quarantine { self.note_queue_loans(&info, ar, &loans) } else { vec![] };
                    self.loan_fails.push((loans, st, e.l, qs, 0));
                    if st == LState::Held && !self.s.i(e).error.is_nil() {
                        // Given by value and gone into the callee: on failure
                        // its other copies stand in quarantine (see below).
                        let bv = self.byvalue_loans(e, &info, ar);
                        if !bv.is_empty() {
                            self.loan_fails.push((bv, LState::Quarantine, e.l, vec![], 1));
                        }
                    }
                }
            }
        }
        // A failing call whose callee can leave work running puts every loan
        // it was given behind a borrow, and every loan it was given by
        // value, in quarantine for the caller, by its header alone.
        if dispatch_pre.is_none() && run_pre.is_none() && info.ctor.is_none()
            && !matches!(lowner.as_str(), "ticket" | "moving" | "lent" | "batch_of" | "queue")
            && !matches!(info.derived, Some("dispatch" | "run" | "start" | "spawn" | "prepare" | "indirect"))
        {
            let qualifies = self.t(f).deref().n() != "outside_call"
                && match self.callee_sig(e, &info) {
                Some((Some(f), _, err)) => {
                    !err.is_nil()
                        && !matches!(err.n(), "NotStarted" | "Rejected")
                        && self.callee_qualifies(f)
                }
                _ => false,
            };
            if qualifies && !(self.s.holds(&self.t(e), &|x| x.n() == "ticket")) {
                // `uses dispatch x`: only the loans behind x are in quarantine
                // when it fails, every other loan as it was (19.3).
                let names = info.func.and_then(|f| self.dispatch_names(f));
                let loans = match &names {
                    Some(ns) => self.arg_loans_only(e, &info, Some(ns)),
                    None => self.arg_loans(e, &info),
                };
                if !loans.is_empty() {
                    let qs = self.note_queue_loans(&info, ar, &loans);
                    self.loan_fails.push((loans, LState::Quarantine, e.l, qs, 0));
                }
            } else if !(self.s.holds(&self.t(e), &|x| x.n() == "ticket")) {
                // Not by its header: a loan given by value is gone into the
                // callee, which may have ended it (`take_back` and its kin
                // take the loan itself), so on failure it and every other
                // copy of its memory are in quarantine.
                let can_fail = match self.callee_sig(e, &info) {
                    Some((_, _, err)) => !err.is_nil() && !matches!(err.n(), "NotStarted" | "Rejected"),
                    None => !self.s.i(e).error.is_nil(),
                };
                let bv = if can_fail { self.byvalue_loans(e, &info, ar) } else { vec![] };
                if !bv.is_empty() {
                    self.loan_fails.push((bv, LState::Quarantine, e.l, vec![], 1));
                }
            }
        }
        let t = self.t(e);
        // What the result holds: its type may borrow or stand for an
        // associated type that does, or the callee's header names the
        // sources a result for a type parameter borrows from.
        let named_src = info.func.is_some_and(|f| !sources(&self.s.d(f)).is_empty());
        let lasts = info.func.is_some_and(|f| {
            let r = self.s.signature(f).result.clone();
            let d = self.s.d(f);
            lasting(self.s, &d, &r)
        });
        let keeps = may_hold(self.s, &t) || t.has_gen() && (named_src || lasts);
        if let Some(c) = info.ctor {
            for p in &parts {
                let pt = self.t(&p.x);
                if pt.is_ref() && !p.loans.is_empty() && !pt.deref().is_unit() && !keeps {
                    let text = format!("{}.{}", self.s.d(c).name, p.n.unwrap_or("?"));
                    self.refuse(e.l, "borrow-stored", text);
                }
            }
        }
        if !keeps {
            self.loan_suppress = loan_was;
            return Loans::new();
        }
        let r = self.result_loans(info.func, parts);
        self.loan_suppress = loan_was;
        r
    }
    fn arguments(&mut self, e: &Ep, scope: Option<Name>, live: &Names) -> Vec<Given> {
        let info = self.s.i(e).clone();
        let K::Call(f, ar) = &e.k else { unreachable!() };
        let sig = info.func.map(|g| self.s.signature(g));
        let mut params: &[(Name, T)] = sig.as_ref().map_or(&[], |s| &s.params);
        let mut parts = vec![];
        // While one argument is computed, the others are used later: those behind it, and of those before it the borrows.
        let recv = called_receiver(e, &info.receiver).cloned();
        let base = self.temps;
        let mut held = live.clone();
        let others: Vec<Ep> = recv.iter().cloned().chain(ar.iter().map(|a| a.1.clone())).collect();
        let used = |f: &Self, held: &Names, z: &Ep| {
            with(held, |x| {
                let at = others.iter().position(|y| Arc::ptr_eq(y, z)).unwrap_or(0);
                let later = others.iter().enumerate().filter(|(k, y)| *k > at || *k < at && f.s.borrows(&f.t(y)));
                later.for_each(|(_, y)| named_in(y, x));
            })
        };
        let function = matches!(self.t(called(f)), T::Mod(_) | T::Fn(_) | T::Ctor(_) | T::Word(_) | T::Param(_) | T::Platform(_));
        match (params.first(), called_receiver(e, &info.receiver)) {
            (Some(("self", t)), Some(recv)) => {
                params = &params[1..];
                let mode = t.mode().map(|m| !m.is_empty());
                let begin = live;
                let live = &used(self, &held, recv);
                let loans = match (mode, self.path(recv)) {
                    (Some(w), Some(p)) => {
                        self.inner(recv, live);
                        self.access(&p, w, e.l, begin);
                        self.reach(&p, w)
                    }
                    (Some(w), None) => self.part_of_result(recv, live).into_iter().map(|q| (q.0, w)).collect(),
                    (None, _) => self.value(recv, live),
                };
                self.hold_part(recv, &loans, &mut held);
                let moved = (mode.is_none() && self.s.linear(t)).then(|| self.path(recv)).flatten();
                parts.push(Given { n: Some("self"), loans, x: recv.clone(), mode, moved });
            }
            _ => {
                if let K::Fld(a, _) = &f.k {
                    if matches!(self.t(f), T::Gen(_)) {
                        self.value(f, live);
                    } else if !function && !self.t(a).is_nil() {
                        self.value(a, live);
                    }
                }
            }
        }
        // The first argument is the queue, the task group or the scope.
        let skip = match info.derived {
            Some("spawn" | "dispatch" | "run") => 1,
            Some("start") if scope.is_some() => 1,
            _ => 0,
        };
        let mut i = 0;
        for (n, x) in ar.iter().skip(skip) {
            let n = n.or_else(|| {
                i += 1;
                params.get(i - 1).map(|p| p.0)
            });
            let mode = params.iter().find(|p| Some(p.0) == n).and_then(|p| p.1.mode()).map(|m| !m.is_empty());
            let begin = live;
            let live = &used(self, &held, x);
            let direct = matches!(x.k, K::Un("&" | "&mut" | "&out", _)) || self.t(x).is_ref();
            self.begin = (direct && self.path(unborrowed(x)).is_some()).then(|| begin.clone());
            self.only_read = mode == Some(false);
            let mut loans = self.value(x, live);
            self.hold_part(x, &loans, &mut held);
            let mut given = None;
            if matches!(info.derived, Some("dispatch" | "run")) && !self.s.borrows(&self.t(x)) {
                // Memory given by value belongs to the ticket.
                loans.clear();
            } else if let Some(w) = mode {
                given = Some(w);
                loans = loans.into_iter().map(|q| (q.0, w)).collect();
                if let Some(p) = self.path(x).filter(|_| loans.is_empty()) {
                    self.access(&p, w, x.l, begin);
                    loans = self.reach(&p, w);
                }
            }
            let moved = (given.is_none() && params.iter().find(|p| Some(p.0) == n).is_some_and(|p| self.s.linear(&p.1)))
                .then(|| self.path(x))
                .flatten();
            parts.push(Given { n, loans, x: x.clone(), mode: given, moved });
        }
        self.drop_parts(base);
        parts
    }
    /// What a value behind `&mut` may have taken up: each borrow that stands for the same type parameter, and each that
    /// the header names behind the parameter with `from`.
    fn taken_up(&mut self, info: &crate::sem::Info, parts: &[Given], l: usize) -> Vec<(Name, Loans)> {
        let (Some(f), Some(b)) = (info.func, &info.bound) else { return vec![] };
        let sig = self.s.signature(f);
        let of = |p: &Given| sig.params.iter().find(|x| Some(x.0) == p.n).map(|x| x.1.clone());
        let named = named_sources(&self.s.d(f));
        let mut r: Vec<(Name, Loans)> = vec![];
        for p in parts.iter().filter(|p| p.mode == Some(true)) {
            let target = self.path(unborrowed(&p.x));
            let (Some(t), Some(root)) = (of(p), target.as_ref().map(|p| p.root)) else { continue };
            let held: Vec<Name> = b.iter().filter(|(g, v)| t.mentions(g) && self.s.borrows(v)).map(|x| *x.0).collect();
            for q in parts.iter().filter(|q| !Arc::ptr_eq(&q.x, &p.x)) {
                let Some(u) = of(q) else { continue };
                let by_header = named.iter().find(|x| Some(x.0) == p.n && Some(x.1) == q.n);
                if held.iter().any(|g| u.mentions(g)) || by_header.is_some() {
                    // A borrow of a part of the same value, put into another part of it by this call,
                    // as by an assignment: the value itself may move, so the borrow would not.
                    // What a part of it already reaches moves forward, as in `assign`.
                    if let Some(tp) = &target {
                        let own = |x: &Path| {
                            x.root == tp.root && !x.copied() && !(x.way.starts_with(&tp.way) && x.leaves())
                        };
                        if q.loans.iter().any(|x| own(&x.0)) {
                            self.refuse(l, "borrow-stored", format!("{tp}"));
                        }
                    }
                    // `from self.rest` takes what the field reaches and leaves `self` free.
                    let inside = if by_header.is_some_and(|x| x.2) { self.path(unborrowed(&q.x)).map(|p| p.root) } else { None };
                    // A local `&` only hands on what it reaches.
                    let handed = |x: &(Path, bool)| {
                        let by_value = |t: &T| t.is_ref() || self.s.borrows(t) && !borrows_name(&q.x, x.0.root);
                        !x.1 && self.ty.get(x.0.root).is_some_and(by_value) && !self.sig.params.iter().any(|p| p.0 == x.0.root)
                    };
                    r.push((root, q.loans.iter().filter(|x| x.0.root != root && Some(x.0.root) != inside && !handed(x)).cloned().collect()));
                }
            }
        }
        // What a guard or a borrow of a value takes up, the value has taken up.
        for (root, up) in r.clone() {
            for (q, _) in self.loans.get(root).cloned().unwrap_or_default() {
                r.push((q.root, up.iter().filter(|x| x.0.root != q.root).cloned().collect()));
            }
        }
        r
    }
    /// What a function written in the call reads around it is lent to the call like its arguments.
    fn with_captured(&mut self, info: &crate::sem::Info, mut parts: Vec<Given>, l: usize, live: &Names) -> Vec<Given> {
        for t in info.bound.iter().flat_map(|b| b.values()) {
            let T::Const(n) = t else { continue };
            let Some(i) = self.s.m(self.d.m).d.get(n) else { continue };
            let Some((names, false)) = self.s.captured.get(i).cloned() else { continue };
            for x in names.iter() {
                let x: Ep = x.clone();
                let p = Path { root: x.id().unwrap(), way: vec![] };
                self.access(&p, false, l, live);
                parts.push(Given { n: Some(AROUND), loans: self.reach(&p, false), x, mode: Some(false), moved: None });
            }
        }
        parts
    }
    /// Two arguments of one call must not reach the same place when one writes.
    /// The solver tells two indices apart where a function is `called`; in a value that is made they are written apart.
    fn check_pairs(&mut self, l: usize, called: bool, parts: &[Given], keep: Option<Name>) {
        for (i, a) in parts.iter().enumerate() {
            for b in &parts[i + 1..] {
                // A linear value given over in this call may not also be reached by another
                // argument's borrow: the borrows begin together, and the move ends the place.
                let moved_hit = [(a, b), (b, a)].iter().find_map(|(x, y)| {
                    let mp = x.moved.as_ref()?;
                    if matches!(mp.root, "group" | "subgroup" | "grid") {
                        return None;
                    }
                    y.loans.iter().find(|(q, _)| q.root == mp.root && mp.heads(q)).map(|(q, _)| (mp, q))
                });
                if let Some((mp, q)) = moved_hit {
                    self.n.pairs += 1;
                    if mp.parts_at_index(q) && called {
                        self.n.by_solver += 1;
                        self.r.notes.push(format!("index pair {}:{l} {mp} / {q}", self.d.at.0));
                    } else {
                        let (n, m) = (a.n.unwrap_or("?"), b.n.unwrap_or("?"));
                        self.refuse(l, "borrow-conflict", format!("{n} and {m} of one call both reach {mp}"));
                    }
                    continue;
                }
                let root = |g: &Given| self.path(unborrowed(&g.x)).map(|p| p.root);
                if a.loans.is_empty() || b.loans.is_empty() || keep.is_some() && (root(a) == keep || root(b) == keep) {
                    continue;
                }
                let names = [root(a), root(b)];
                self.n.pairs += 1;
                // The parts that one result gave lie apart: where it was made they were compared.
                let group = names.map(|n| n.and_then(|n| self.siblings.get(n)));
                let of_one = names[0] != names[1] && group[0].is_some() && group[0] == group[1];
                let common = |p: &Path, q: &Path| of_one && p.root == q.root && !names.contains(&Some(p.root));
                let mut hit: Option<(&Path, &Path)> = None;
                for ((p, w), (q, v)) in a.loans.iter().flat_map(|x| b.loans.iter().map(move |y| (x, y))) {
                    let device = matches!(p.root, "group" | "subgroup" | "grid");
                    let longer = hit.is_none_or(|h| h.0.way.len() + h.1.way.len() < p.way.len() + q.way.len());
                    if (*w || *v) && !device && longer && !common(p, q)
                        && (p.overlaps(q) || self.through_hits(p, q)
                            // A write through one stored reference meets a reading loan through
                            // another of the same record: the two may name one object.
                            || self.stored_pair(p, q)
                            || self.out_hits(p, q, *w || *v, *w || *v) || self.out_hits(q, p, *w || *v, *w || *v))
                    {
                        hit = Some((p, q));
                    }
                }
                let Some((p, q)) = hit else { continue };
                if p.parts_at_index(q) && called {
                    self.n.by_solver += 1;
                    self.r.notes.push(format!("index pair {}:{l} {p} / {q}", self.d.at.0));
                } else if !p.meets_end(q) {
                    let (n, m) = (a.n.unwrap_or("?"), b.n.unwrap_or("?"));
                    let what = if called { "one call" } else { "one value" };
                    let text = format!("{n} and {m} of {what} both reach {p}");
                    self.refuse(l, "borrow-conflict", text);
                }
            }
        }
    }
    /// What the result borrows: the arguments that its signature names, or all where it names none.
    fn result_loans(&mut self, f: Option<Di>, parts: Vec<Given>) -> Loans {
        let all = |p: Vec<Given>| p.into_iter().flat_map(|p| p.loans).collect();
        let Some(g) = f else { return all(parts) };
        let (d, sig) = (self.s.d(g), self.s.signature(g));
        let from = sources(&d);
        if from.is_empty() && !sig.result.has_gen() && lasting(self.s, &d, &sig.result) {
            return Loans::new();
        }
        if from.is_empty() {
            // A value that a type parameter gives borrows what the arguments held, not the arguments.
            let mut parts = parts;
            if sig.result.has_gen() {
                for p in parts.iter_mut().filter(|p| p.n != Some(AROUND)) {
                    let own = self.path(unborrowed(&p.x));
                    p.loans.retain(|q| own.as_ref() != Some(&q.0));
                }
            }
            return all(parts);
        }
        let exclusive = writes(&sig.result) && !d.has("guard") && !d.has("fresh");
        let kept = exclusive || d.has("guard");
        let named = parts.into_iter().filter_map(|mut p| {
            if from.contains(&p.n?) {
                return Some(p);
            }
            let field = from.iter().find_map(|f| f.strip_prefix(p.n?)?.strip_prefix('.'))?;
            if let Some(q) = self.path(unborrowed(&p.x)) {
                p.loans.retain(|x| x.0 != q);
                p.loans.insert((q.then(Step::Field(name(field))).then(Step::Out(false)), false));
            }
            Some(p)
        });
        named
            .flat_map(|p| {
                let w = exclusive || p.mode == Some(true) && kept;
                p.loans.into_iter().map(move |q| (q.0, w))
            })
            .collect()
    }
    /// The names this body reaches through a reference: itself a reference, or a place behind
    /// one. A name it only holds - freeing it at the end, say - does not keep what it holds
    /// lent to it, so a write to a place it holds borrows of is not refused for its sake.
    fn reaching(&self, b: &[Arc<S>]) -> Names {
        let mut out = Names::new();
        for s in b {
            s.visit(&mut |s| {
                for e in s.exprs() {
                    e.visit(&mut |x| {
                        if let Some(p) = self.path(x) {
                            if p.leaves() || self.s.i(x).ty.is_ref() {
                                out.insert(p.root);
                            }
                        }
                    });
                }
            });
        }
        out
    }
    /// Runs the `defer` bodies registered from the `from`th on, the last one first, as an exit
    /// to there does: the plain ones on every exit, the `defer else` ones only on a failure.
    /// What a body does does not reach the walk that goes on from here; the caller keeps or
    /// restores the loans around that as the exit routes it.
    fn run_defers(&mut self, from: usize, failing: bool, live: &Names) {
        let all: Vec<(Body, bool)> = self.defers[from..].to_vec();
        // A body that runs later at this exit still uses its names while this one runs: what
        // this body writes or ends is refused against the loans of those names. The bodies
        // behind this one in the stack are the ones that run after it.
        let mut before: Vec<Names> = vec![Names::new()];
        for (b, on_error) in &all {
            let mut u = before.last().unwrap().clone();
            if !*on_error || failing {
                u.extend(self.reaching(b).iter().copied());
            }
            before.push(u);
        }
        self.in_defer += 1;
        let entry_loan = self.loan_snap();
        let root_line = |b: &Body, root: Name| -> usize {
            let mut l = b.first().map_or(0, |s| s.l);
            for s in b {
                s.visit(&mut |x| {
                    for e in x.exprs() {
                        e.visit(&mut |y| {
                            if y.id() == Some(root) {
                                l = y.l;
                            }
                        });
                    }
                });
            }
            l
        };
        for (k, (b, on_error)) in all.iter().enumerate().rev() {
            if *on_error && !failing {
                continue;
            }
            // A body runs at this exit, the last defer first. What it names must
            // still be there: not given away since it stood, and not ended by a
            // defer that ran before it at this exit. A `defer else` is decided
            // for this exit alone (`defer_else_decision`): where all its values
            // were handed on it does not run and is no longer its concern;
            // where only some were, it is refused.
            let roots = defer_roots(b);
            let at = |root: &Name, gone: &BTreeSet<Path>| gone.contains(&Path { root: *root, way: vec![] });
            let gone_entry: Vec<Name> = roots.iter().filter(|r| at(r, &entry_loan.4)).copied().collect();
            let gone_now: Vec<Name> = roots.iter().filter(|r| at(r, &self.gone_paths)).copied().collect();
            let mut skip = false;
            if *on_error {
                if defer_else_decision(&roots, &gone_entry.iter().copied().collect::<Names>()) == DeferElse::Skipped {
                    continue;
                }
                if !gone_entry.is_empty() {
                    for r in &gone_entry {
                        let l = root_line(b, *r);
                        if loan_plant() != 6 { self.refuse(l, "used-after-move", format!("{r} is handed on on some ways this defer else runs at")); }
                    }
                    skip = true;
                } else if !gone_now.is_empty() {
                    for r in &gone_now {
                        let l = root_line(b, *r);
                        if loan_plant() != 6 { self.refuse(l, "used-after-move", format!("{r} is ended by a defer that runs before this one")); }
                    }
                    skip = true;
                }
            } else if !gone_now.is_empty() {
                for r in &gone_now {
                    let l = root_line(b, *r);
                    if loan_plant() != 6 { self.refuse(l, "used-after-move", format!("{r} is given away before this defer runs")); }
                }
                skip = true;
            }
            if skip {
                continue;
            }
            let mut now = live.clone();
            now.extend(before[k].iter().copied());
            self.block(b, &now);
        }
        self.loan_restore(entry_loan);
        self.in_defer -= 1;
    }
    /// `live` holds the variables that are used after the block.
    fn block(&mut self, b: &[Arc<S>], live: &Names) {
        let base = self.defers.len();
        let (mut rest, mut after) = (vec![], live.clone());
        // Variables that get a new borrow further down and are not used before that.
        let mut renewed = Names::new();
        for s in b.iter().rev() {
            // On a way out in the middle nothing has renewed them.
            let (jumps, ends) = leaves(s);
            let back = |n: &Name| jumps || ends && self.deferred.contains(n);
            after.extend(renewed.iter().filter(|n| back(n)));
            rest.push(after.clone());
            named(std::slice::from_ref(s), &mut after);
            let new: Vec<Name> = after.iter().copied().filter(|n| !back(n) && renews(s, n)).collect();
            new.iter().for_each(|n| {
                after.remove(n);
            });
            renewed.extend(new);
            if let Sk::Let { b: Bind::Name { n, .. }, .. } = &s.k {
                after.remove(n);
            }
        }
        rest.reverse();
        // A name a `defer` body reaches through a reference is live from the `defer` on until
        // the exits it runs at: for a plain one until the end of the block, for a `defer else`
        // until the last failing exit behind it. Before the `defer` it is live already, as a
        // use there.
        let last_fail = b.iter().rposition(|s| fails_out(s));
        for (i, s) in b.iter().enumerate() {
            if let Sk::Defer { b: body, on_error } = &s.k {
                let used = self.reaching(body);
                let upto = if *on_error { last_fail.filter(|l| *l > i) } else { Some(b.len() - 1) };
                if let Some(upto) = upto {
                    for r in &mut rest[i + 1..=upto] {
                        r.extend(used.iter().copied());
                    }
                }
            }
        }
        self.scopes.push(Names::new());
        for (s, live) in b.iter().zip(rest.iter()) {
            self.stmt(s, live);
        }
        // The block's own `defer` blocks run as it is left, before its names go.
        self.run_defers(base, false, live);
        self.defers.truncate(base);
        let gone = self.scopes.pop().unwrap();
        for v in live {
            for (q, _) in self.loans.get(v).cloned().unwrap_or_default() {
                if gone.contains(q.root) && self.ty.get(q.root).is_none_or(|t| self.dies(&q, t)) {
                    self.refuse(b.last().map_or(0, |s| s.l), "borrow-escapes", format!("{v} outlives {}", q.root));
                }
            }
        }
        gone.iter().for_each(|v| {
            self.loans.remove(v);
            self.own.remove(v);
        });
        self.forget_loan_roots(&gone);
    }
    /// The variable a value is taken from: the root of its place, behind a `&`
    /// or a `*`, or the receiver of its call.
    fn source_root(&self, e: &Ep) -> Option<Name> {
        if let Some(p) = self.path(e) {
            return Some(p.root);
        }
        match &e.k {
            K::Un(_, a) | K::Fld(a, _) | K::Idx(a, _) => self.source_root(a),
            K::Call(f, ar) => {
                self.s.i(e).receiver.as_ref().and_then(|r| self.path(r)).map(|p| p.root)
                    .or_else(|| self.source_root(f))
                    .or_else(|| ar.first().and_then(|a| self.path(&a.1)).map(|p| p.root))
            }
            _ => None,
        }
    }
    fn set(&mut self, n: Name, t: T, loans: Loans) {
        self.scopes.last_mut().unwrap().insert(n);
        self.ty.insert(n, t);
        self.loans.insert(n, loans);
        self.siblings.remove(n);
    }
    fn bind(&mut self, b: &Bind, t: &T, loans: &Loans, src: Option<Name>, src_path: Option<Path>, val: Option<&ValInfo>) {
        match b {
            Bind::Skip => {}
            Bind::Name { n, .. } => {
                let kept = if t.is_nil() || may_hold(self.s, t) { loans.clone() } else { Loans::new() };
                self.set(n, t.clone(), kept);
                match src {
                    Some(r) => { self.own.insert(*n, r); }
                    None => { self.own.remove(n); }
                }
                let base = Path { root: *n, way: vec![] };
                if let Some(vi) = val {
                    self.apply_described(&base, vi);
                }
                if let Some(sp) = &src_path {
                    if sp != &base && self.s.linear(t) {
                        self.gone_paths.insert(sp.clone());
                    }
                }
                let aliased = val.is_some_and(|vi| vi.alias.iter().any(|(w, _, _)| w.is_empty()));
                if !aliased {
                    if let Some(sp) = &src_path {
                        let subs = self.loan_subpaths(t, &base);
                        let spos = self.loan_subpaths(t, sp);
                        if subs.is_empty() && Self::loan_ty(t) {
                            self.merge_loan(&base, sp);
                        } else {
                            for (a, b) in subs.into_iter().zip(spos) {
                                self.merge_loan(&a, &b);
                            }
                        }
                    } else if Self::loan_ty(t) {
                        self.set_lstate(&base, LState::Held);
                    }
                }
            }
            Bind::Parts(bs) => {
                let parts: &[(Name, T)] = if let T::Tuple(p) = t { p } else { &[] };
                for (i, (_, x)) in bs.iter().enumerate() {
                    self.bind(x, parts.get(i).map_or(&T::Nil, |p| &p.1), loans, src, None, None);
                }
                self.groups += 1;
                for (_, x) in bs {
                    if let Bind::Name { n, mutable: false, .. } = x {
                        self.siblings.insert(n, self.groups);
                    }
                }
            }
        }
    }
    /// The `else` of a statement: the handler runs in the state of the failure,
    /// the way after the statement in the state of the success, joined where
    /// the handler itself can fall through to it.
    /// Unlend what the failing call gives back on its failing way, for the handler alone.
    fn unlend_back(&mut self, ff: usize) -> Vec<(Name, Path, bool)> {
        let ps: Vec<Path> = self.loan_fails[ff.min(self.loan_fails.len())..]
            .iter()
            .filter(|(_, s, _, _, _)| *s == LState::Held)
            .flat_map(|(ps, _, _, _, _)| ps.iter().cloned())
            .collect();
        let mut back = vec![];
        for (root, set) in &self.loans {
            for (p, w) in set {
                if ps.contains(p) {
                    back.push((*root, p.clone(), *w));
                }
            }
        }
        for (root, p, w) in &back {
            if let Some(set) = self.loans.get_mut(root) {
                set.remove(&(p.clone(), *w));
            }
        }
        back
    }

    fn relend(&mut self, back: &[(Name, Path, bool)]) {
        for (root, p, w) in back {
            self.loans.entry(*root).or_default().insert((p.clone(), *w));
        }
    }

    fn end(&mut self, e: &End, live: &Names, before: &LoanSnap, ff: usize, binds: bool) {
        match e {
            End::None => {}
            End::Val(v) => {
                let success = self.loan_snap();
                let fail = self.loan_fail_snap(before, ff);
                self.loan_restore(fail);
                let back = self.unlend_back(ff);
                self.value(v, live);
                self.relend(&back);
                let after = self.loan_snap();
                self.loan_restore(success);
                self.loan_join(after);
            }
            End::Block(n, b) | End::Arm(n, b) => {
                let success = self.loan_snap();
                let fail = self.loan_fail_snap(before, ff);
                self.loan_restore(fail);
                let back = self.unlend_back(ff);
                n.iter().for_each(|n| {
                    self.set(n, T::Nil, Loans::new());
                    let ep = Path { root: *n, way: vec![] };
                    let loans: Vec<Path> = self.loan_fails[ff.min(self.loan_fails.len())..].iter()
                        .flat_map(|(ps, _, _, _, _)| ps.clone()).collect();
                    if !loans.is_empty() {
                        self.ticket_holds.insert(ep, loans);
                    }
                });
                self.block(b, live);
                self.relend(&back);
                let after = self.loan_snap();
                let falls = if matches!(e, End::Block(..)) && binds { false } else { !definite_leaves(self.s, b) };
                self.loan_restore(success);
                if falls {
                    self.loan_join(after);
                }
            }
        }
    }
    fn join(&mut self, o: BTreeMap<Name, Loans>) {
        for (v, q) in o {
            self.loans.entry(v).or_default().extend(q);
        }
    }
    fn stmt(&mut self, s: &S, live: &Names) {
        let l = s.l;
        let before_snap = self.loan_snap();
        let ff = self.loan_fails.len();
        match &s.k {
            Sk::Let { b, t, v, end } => {
                let gs = self.d.gen_names();
                let t = match (t, v) {
                    (Some(t), _) => {
                        self.s.hold = self.ty.keys().copied().collect();
                        let t = self.s.typ(t, self.d.m, &gs, None);
                        self.s.hold.clear();
                        t
                    }
                    (None, Some(v)) => self.t(v),
                    _ => T::Nil,
                };
                let src = v.as_ref().and_then(|v| self.source_root(v));
                let src_path = v.as_ref().and_then(|v| self.path(unborrowed(v)));
                let later = with(live, |x| named_end(end, x));
                let loans = v.as_ref().map_or(Loans::new(), |v| self.value(v, &later));
                let vi = v.as_ref().map(|v| self.describe(v));
                let binds = !matches!(b, Bind::Skip);
                self.end(end, live, &before_snap, ff, binds);
                self.bind(b, &t, &loans, src, src_path, vi.as_ref());
            }
            Sk::Assign { p, v, end, .. } => self.assign(p, v, end, l, live, &before_snap, ff),
            Sk::Expr { e, end } => {
                self.value(e, &with(live, |x| named_end(end, x)));
                self.end(end, live, &before_snap, ff, false);
            }
            Sk::Assert(_) => {}
            Sk::Jump { word, label } => {
                // A `break` or `continue` runs the `defer` blocks of the blocks it leaves,
                // and its state joins the state at the loop head or after the loop.
                if self.in_defer == 0 {
                    let from = self.loop_defers.last().copied().unwrap_or(0);
                    let (loans, own) = (self.loans.clone(), self.own.clone());
                    let snap = self.loan_snap();
                    self.run_defers(from, false, live);
                    self.loans = loans;
                    self.own = own;
                    self.loan_restore(snap);
                    if loan_plant() != 9 {
                        let at = match label {
                            Some(want) => self.loop_exits.iter().rposition(|(l, _, _)| l.as_ref() == Some(want)),
                            None => self.loop_exits.len().checked_sub(1),
                        };
                        if let Some(at) = at {
                            let snap = (self.loan_snap(), self.loans.clone());
                            if *word == "break" {
                                self.loop_exits[at].2.push(snap);
                            } else if *word == "continue" {
                                self.loop_exits[at].1.push(snap);
                            }
                        }
                    }
                }
            }
            Sk::Defer { b, on_error } => self.defers.push((b.clone(), *on_error)),
            Sk::Block(b) => self.block(b, live),
            Sk::Repeated { b, e, .. } => {
                self.block(b, live);
                if let Some((n, e)) = e {
                    let snap0 = self.loan_snap();
                    n.iter().for_each(|n| self.set(n, T::Nil, Loans::new()));
                    self.block(e, live);
                    let after = self.loan_snap();
                    self.loan_restore(snap0);
                    if !definite_leaves(self.s, e) {
                        self.loan_join(after);
                    }
                }
            }
            Sk::Return { v, end, err, parts } => {
                // Behind a way out only its defers use anything.
                let mut used = Names::new();
                if self.in_defer == 0 {
                    self.defers.iter().for_each(|d| used.extend(self.reaching(&d.0)));
                } else {
                    used = live.clone();
                }
                let live = &used;
                let values: Vec<&Ep> = v.iter().chain(parts.iter().flatten().map(|p| &p.1)).collect();
                let names: Vec<Option<Name>> = v.iter().map(|_| None).chain(parts.iter().flatten().map(|p| Some(p.0))).collect();
                let mut given = vec![];
                for (i, v) in values.iter().enumerate() {
                    let later = with(live, |x| {
                        values[i + 1..].iter().for_each(|v| named_in(v, x));
                        named_end(end, x);
                    });
                    let loans = self.value(v, &later);
                    // A result type that shows no borrow (an associated
                    // type such as `K.N`) still carries loans; without a
                    // `from` naming their root they have no source.
                    if !loans.is_empty() {
                        self.check_result(&loans, l);
                    }
                    if may_hold(self.s, &self.sig.result) && (may_hold(self.s, &self.t(v)) || !loans.is_empty()) {
                        given.push(Given { n: names[i], loans, x: (*v).clone(), mode: None, moved: None });
                    }
                }
                self.check_pairs(l, false, &given, None);
                let given: Loans = given.into_iter().flat_map(|g| g.loans).map(|x| (x.0, false)).collect();
                err.iter().for_each(|e| {
                    self.value(e, live);
                });
                self.end(end, live, &before_snap, ff, true);
                for rv in v.iter().chain(parts.iter().flatten().map(|p| &p.1)) {
                    if let Some(rp) = self.path(rv) {
                        if self.s.linear(&self.t(rv)) {
                            self.gone_paths.insert(rp);
                        }
                    }
                }
                if err.is_none() {
                    let vals: Vec<Ep> = v.iter().chain(parts.iter().flatten().map(|p| &p.1)).cloned().collect();
                    self.check_return(l, &vals);
                } else {
                    self.check_fail(l);
                }
                // The value of a `return` is computed before the `defer` blocks run.
                if self.in_defer == 0 {
                    let (loans, own) = (self.loans.clone(), self.own.clone());
                    let snap = self.loan_snap();
                    // What is returned stays borrowed while they run.
                    let base = self.temps;
                    let mut returned = Names::new();
                    if !given.is_empty() {
                        self.hold_result(&given, &mut returned);
                    }
                    self.run_defers(0, err.is_some(), &returned);
                    self.drop_parts(base);
                    self.loans = loans.clone();
                    self.own = own.clone();
                    self.loan_restore(snap.clone());
                    if err.is_none() && self.loan_fails.len() > ff {
                        let fail = self.loan_fail_snap(&before_snap, ff);
                        self.loan_restore(fail);
                        self.run_defers(0, true, &Names::new());
                        self.loans = loans;
                        self.own = own;
                        self.loan_restore(snap);
                    }
                }
            }
            Sk::If { c, a, e, when, .. } => {
                if !when {
                    let live = with(live, |x| {
                        named(a, x);
                        e.iter().for_each(|e| named(e, x));
                    });
                    self.value(c, &live);
                }
                let before = self.loans.clone();
                let before_loan = self.loan_snap();
                self.block(a, live);
                let first = std::mem::replace(&mut self.loans, before);
                let first_loan = {
                    let s = self.loan_snap();
                    self.loan_restore(before_loan);
                    s
                };
                e.iter().for_each(|e| self.block(e, live));
                self.join(first);
                self.loan_join(first_loan);
            }
            Sk::Match { e, arms, .. } => self.matched(e, arms, live),
            Sk::With { guards, b, e, .. } => self.with_guards(guards, b, e.as_ref(), l, live),
            Sk::Loop(x) => self.looped(x, live),
        };
        // A failure that leaves the blocks around runs their `defer else` blocks (and the plain
        // ones) here, where the loans stand for that way.
        if self.in_defer == 0 && !matches!(s.k, Sk::Return { .. } | Sk::Jump { .. } | Sk::Defer { .. }) && fails_out(s) {
            let (loans, own) = (self.loans.clone(), self.own.clone());
            let snap = self.loan_snap();
            let fail = self.loan_fail_snap(&before_snap, ff);
            self.loan_restore(fail);
            self.run_defers(0, true, &Names::new());
            self.check_fail(l);
            self.loans = loans;
            self.own = own;
            self.loan_restore(snap);
        }
    }
    /// Whether the value `v`, which borrows `loans`, comes from the variable `n`, also through other variables.
    fn reaches(&self, v: &Ep, loans: &Loans, n: Name) -> bool {
        let mut seen = Names::new();
        named_in(v, &mut seen);
        let mut open: Vec<Name> = seen.iter().copied().chain(loans.iter().map(|q| q.0.root)).collect();
        while let Some(x) = open.pop() {
            if x == n || self.own.get(x) == Some(&n) {
                return true;
            }
            for (q, _) in self.loans.get(x).into_iter().flatten() {
                if seen.insert(q.root) {
                    open.push(q.root);
                }
            }
        }
        false
    }
    fn assign(&mut self, p: &Ep, v: &Ep, end: &End, l: usize, live: &Names, before: &LoanSnap, ff: usize) {
        let later = with(live, |x| match p.id() {
            Some(n) => {
                x.remove(n);
            }
            None => named_in(p, x),
        });
        let later = with(&later, |x| named_end(end, x));
        // The place comes first: where a call gives it, that borrow lives until the value is stored.
        let base = self.temps;
        let mut later = later;
        if self.path(p).is_none() {
            let q = self.part_of_result(p, &with(&later, |x| named_in(v, x)));
            self.hold_result(&q, &mut later);
        }
        let loans = self.value(v, &later);
        self.drop_parts(base);
        let vi = self.describe(v);
        self.inner(p, &with(live, |x| {
            named_in(v, x);
            named_end(end, x);
        }));
        let borrows = |f: &Self, n: Name| f.ty.get(n).is_some_and(T::is_ref) && f.s.borrows(&f.t(v));
        if let Some(n) = p.id().filter(|n| borrows(self, n)) {
            if let Some(r) = self.source_root(v) { self.own.insert(n, r); }
            let old = self.loans.get(n).cloned().unwrap_or_default();
            if self.reaches(v, &loans, n) {
                self.loans.insert(n, loans.into_iter().chain(old).filter(|q| q.0.root != n).collect());
            } else {
                // The variable leaves its old place; what was borrowed through it stays there.
                for (_, q) in self.loans.iter_mut().filter(|(w, q)| **w != n && q.iter().any(|q| q.0.root == n)) {
                    q.extend(old.iter().cloned());
                }
                self.loans.insert(n, loans);
            }
        } else if let Some(mut q) = self.path(p) {
            let part = self.t(p).is_ref() && matches!(q.way.pop(), Some(Step::Out(_)));
            self.access(&q, true, l, live);
            if may_hold(self.s, &self.t(p)) {
                // A local borrow only hands on what it reaches.
                let handed = |n: Name| self.ty.get(n).is_some_and(T::is_ref) && !self.sig.params.iter().any(|p| p.0 == n);
                let taken = || loans.iter().map(|x| &x.0).filter(|x| x.root == q.root || !handed(x.root));
                // A borrow of the value itself would not move with it.
                let forward = |x: &Path| x.root == q.root && (x.copied() || part && x.way.starts_with(&q.way) && x.leaves());
                let own = self.ty.get(q.root).is_some_and(|t| !t.is_ref());
                let fits = taken().all(|x| own && x.root != q.root || forward(x));
                match self.loans.get_mut(q.root).filter(|_| own && fits) {
                    Some(old) => old.extend(loans),
                    None if !fits => self.refuse(l, "borrow-stored", text(p)),
                    None => {}
                }
            }
        } else {
            self.value(p, live);
        }
        self.end(end, live, before, ff, true);
        if let Some(pp) = self.path(p) {
            self.apply_described(&pp, &vi);
            if let Some(vp) = self.path(v) {
                if vp != pp && self.s.linear(&self.t(v)) {
                    self.gone_paths.insert(vp);
                }
            }
            if Self::loan_ty(&self.t(p)) && !vi.alias.iter().any(|(w, _, _)| w.is_empty()) {
                self.set_lstate(&pp, LState::Held);
            }
        }
    }
    fn matched(&mut self, e: &Ep, arms: &[Arm], live: &Names) {
        let (t, of) = (self.t(e), self.path(e));
        let plain = !t.is_nil() && !may_hold(self.s, &t) && of.is_some() && !self.s.linear(&t);
        let mut loans = if plain { Loans::new() } else { self.value(e, &with(live, |x| arms.iter().for_each(|a| named(&a.b, x)))) };
        // Reached by reference (`&place`, or through a reference that stands as a
        // place): each binding holds the place itself, and what the `&`s in the
        // value there hold. Reached by copy: `value` already holds only what a
        // copy holds, nothing of the place it was copied from.
        let by_ref = t.is_ref() || matches!(&e.k, K::Un("&" | "&mut" | "&out", _));
        if let Some(p) = of.clone().filter(|_| t.is_ref()) {
            loans = self.reach(&p, t.is_mut());
        }
        if by_ref {
            let w = t.is_mut() || matches!(&e.k, K::Un("&mut" | "&out", _));
            let extra: Loans = loans.iter().filter_map(|(q, m)| {
                let qt = self.place_type(q)?;
                self.s.borrows(&qt).then(|| (q.clone().then(Step::Out(false)), w || *m))
            }).collect();
            loans.extend(extra);
        }
        let inside = if loans.is_empty() {
            T::Nil
        } else {
            let base_ty = {
                let d = t.deref().clone();
                if d.n() == "optional" && !d.args().is_empty() {
                    d.arg(0).clone()
                } else {
                    d
                }
            };
            borrow(if loans.iter().any(|q| q.1) { "mut" } else { "" }, base_ty)
        };
        let before = self.loans.clone();
        let before_loan = self.loan_snap();
        let vi = self.describe(e);
        let src_place = self.path(e).or_else(|| self.s.i(e).receiver.as_ref().and_then(|r| self.path(r)));
        let mut ways = vec![];
        let mut loan_ways: Vec<LoanSnap> = vec![];
        for a in arms {
            self.loans = before.clone();
            self.loan_restore(before_loan.clone());
            self.scopes.push(Names::new());
            for p in &a.pats {
                if let Pat::Case(_, Some(parts)) = p {
                    for (_, b) in parts {
                        if let Bind::Name { n, .. } = b {
                            self.set(n, inside.clone(), loans.clone());
                            match self.source_root(e) {
                                Some(r) => { self.own.insert(*n, r); }
                                None => { self.own.remove(n); }
                            }
                            let base = Path { root: *n, way: vec![] };
                            self.apply_described(&base, &vi);
                            if let Some(sp) = &src_place {
                                if vi.alias.iter().all(|(w, _, _)| !w.is_empty())
                                    && self.place_type(sp).is_some_and(|t| self.contains_loan(&t)) {
                                    let c = self.loan_prefix(sp).unwrap_or_else(|| sp.clone());
                                    self.merge_loan(&base, &c);
                                }
                            }
                        }
                    }
                }
            }
            self.block(&a.b, live);
            self.leave();
            ways.push(std::mem::take(&mut self.loans));
            loan_ways.push(self.loan_snap());
        }
        self.loans = before;
        ways.into_iter().for_each(|w| self.join(w));
        self.loan_restore(before_loan);
        loan_ways.into_iter().for_each(|w| self.loan_join(w));
    }
    fn leave(&mut self) -> Names {
        let gone = self.scopes.pop().unwrap();
        gone.iter().for_each(|v| {
            self.loans.remove(v);
            self.own.remove(v);
            self.space_guards.remove(v);
        });
        self.forget_loan_roots(&gone);
        gone
    }
    fn with_guards(&mut self, gs: &[(Option<Name>, Ep)], b: &Body, e: Option<&Body>, l: usize, live: &Names) {
        self.scopes.push(Names::new());
        for (n, g) in gs {
            let later = with(live, |x| {
                named(b, x);
                e.iter().for_each(|e| named(e, x));
                gs.iter().for_each(|g| {
                    x.extend(g.0);
                    named_in(&g.1, x);
                });
            });
            let loans = self.value(g, &later);
            if let Some(n) = n {
                if let Some(r) = self.source_root(g) {
                    self.own.insert(*n, r);
                    // `space.tables()`: while this guard lives its context
                    // lends nothing to that space.
                    let tables = self.s.i(g).func.is_some_and(|f| self.s.d(f).name == "tables")
                        && self.s.i(g).receiver.as_ref().is_some_and(|r| self.t(r).deref().n() == "space");
                    if tables {
                        self.space_guards.insert(*n, r);
                    }
                }
                let vi = self.describe(g);
                self.set(n, self.t(g), loans);
                self.guards.insert(n);
                let base = Path { root: *n, way: vec![] };
                self.apply_described(&base, &vi);
            }
        }
        self.block(b, &with(live, |x| x.extend(gs.iter().filter_map(|g| g.0))));
        let gone = self.scopes.last().unwrap().clone();
        for v in live {
            for (q, _) in self.loans.get(v).cloned().unwrap_or_default() {
                if gone.contains(q.root) {
                    self.refuse(l, "borrow-escapes", format!("{v} outlives the guard {}", q.root));
                }
            }
        }
        self.leave();
        e.iter().for_each(|e| self.block(e, live));
    }
    fn looped(&mut self, x: &Loop, live: &Names) {
        let (mut used, mut declared) = (Names::new(), Names::new());
        named(&x.b, &mut used);
        x.c.iter().for_each(|c| named_in(c, &mut used));
        crate::base::ast::each(&x.b, &mut |s| {
            if let Sk::Let { b: Bind::Name { n, .. }, .. } = &s.k {
                declared.insert(n);
            }
        });
        let mut inner = with(live, |l| l.extend(used.difference(&declared)));
        self.scopes.push(Names::new());
        // The source whose `next` the head of each pass calls; what an earlier pass kept of it ends there.
        let mut walked: Option<(Path, usize)> = None;
        let mut held_by = None;
        if let (Some(src), Some(v)) = (&x.src, &x.v) {
            if let K::Rng(_, a, b) = &src.k {
                self.value(a, &with(&inner, |x| named_in(b, x)));
                self.value(b, &inner);
                self.bind(v, &usize_(), &Loans::new(), None, None, None);
            } else {
                let mut loans = self.value(src, &inner);
                if matches!(self.t(src), T::N(..)) && (self.holder(&self.t(src)) || self.t(src).n() == "passes" || self.s.i(src).next.is_some()) {
                    let p = self.path(src).unwrap_or_else(|| {
                        // A source without a name is a value of the loop: each pass writes it, as one with a name.
                        let own = name(&format!("the source of the loop{}", "'".repeat(self.scopes.len())));
                        self.set(own, self.t(src), loans.clone());
                        Path { root: own, way: vec![] }
                    });
                    self.access(&p, true, src.l, live);
                    loans = self.reach(&p, true);
                    walked = self.s.i(src).next.is_some().then(|| (p, src.l));
                }
                // The loop holds its source until its end.
                let held = name(&format!("the loop over {}{}", text(src), "'".repeat(self.scopes.len())));
                self.set(held, T::Nil, loans.clone());
                held_by = Some(held);
                inner.insert(held);
                if let Some(f) = self.s.i(src).next {
                    let loans2 = self.result_loans(Some(f), vec![Given { n: Some("self"), loans: loans.clone(), x: src.clone(), mode: Some(true), moved: None }]);
                    if !sources(&self.s.d(f)).is_empty() {
                        // An element that lies in the source itself lives until the next pass: the body reads it, and
                        // the source beside it, but nobody writes the source except the head of the loop.
                        if let Some((p, _)) = walked.as_ref().filter(|w| loans2.iter().any(|(q, _)| q.root == w.0.root)) {
                            let writes = loans2.iter().any(|(q, m)| q.root == p.root && *m);
                            let mut kept: Loans = loans.iter().filter(|(q, _)| q.root != p.root)
                                .map(|(q, m)| (q.clone(), *m && !loans2.contains(&(q.clone(), false)))).collect();
                            if writes {
                                kept.extend(loans2.iter().filter(|(q, _)| q.root == p.root).cloned());
                            } else {
                                kept.insert((p.clone(), false));
                            }
                            self.loans.insert(held, kept);
                        }
                        loans = loans2;
                    }
                }
                let mode = if self.t(src).is_mut() { "mut" } else { "" };
                let t = if loans.is_empty() { T::Nil } else { borrow(mode, T::Any) };
                let sdesc = self.describe(src);
                let src = self.source_root(src);
                self.bind(v, &t, &loans, src, None, None);
                if sdesc.is_ticket {
                    if let Bind::Name { n, .. } = v {
                        self.ticket_holds.insert(Path { root: *n, way: vec![] }, sdesc.ticket.clone());
                    }
                }
            }
            if let Bind::Name { n, .. } = v {
                inner.remove(n);
            }
            if let Some(n) = x.n {
                self.bind(&Bind::Name { n, mutable: false, l: src.l }, &usize_(), &Loans::new(), None, None, None);
                inner.remove(n);
            }
        }
        if x.on.is_some() || x.lanes.is_some() {
            let mut outside: Names = self.scopes.iter().flatten().chain(self.sig.params.iter().map(|p| &p.0)).copied().collect();
            if let Some(Bind::Name { n, .. }) = &x.v {
                outside.remove(n);
            }
            x.n.iter().for_each(|n| {
                outside.remove(n);
            });
            // A signed sum that stops at the ends of its type depends on the order.
            let signed = |n: Name| self.ty.get(n).is_some_and(|t| t.deref().to_string().starts_with('i'));
            let folds = crate::base::ast::folds(&x.b).into_iter().filter(|(n, op)| *op != "+|" || !signed(n)).map(|f| f.0).collect();
            self.passes.push(Passes { outside, folds, did: BTreeSet::new() });
        }
        self.around.push(x);
        self.loop_defers.push(self.defers.len());
        self.loop_exits.push((x.label.clone(), vec![], vec![]));
        let my_loop = self.loop_exits.len() - 1;
        let mut breaks_all: Vec<Exit> = vec![];
        // A name of the body is gone behind its pass.
        let outer: Names = self.scopes.iter().flatten().chain(self.sig.params.iter().map(|p| &p.0)).copied().collect();
        let stays = |b: BTreeMap<Name, Loans>| -> BTreeMap<Name, Loans> {
            b.into_iter().filter(|x| outer.contains(x.0)).collect()
        };
        // The second pass sees what the first one left behind, and every way
        // back to the head: the fall-through and each `continue`. A `break`
        // joins the state after the loop.
        for pass in 0..2 {
            if let Some((p, l)) = walked.as_ref().filter(|_| pass == 1) {
                let mut rest = inner.clone();
                held_by.iter().for_each(|h| {
                    rest.remove(h);
                });
                self.access(p, true, *l, &rest);
            }
            x.c.iter().for_each(|c| {
                self.value(c, &inner);
            });
            let before = self.loans.clone();
            let before_loan = self.loan_snap();
            let (c0, b0) = (self.loop_exits[my_loop].1.len(), self.loop_exits[my_loop].2.len());
            self.block(&x.b, &inner);
            let after_loan = self.loan_snap();
            let conts: Vec<Exit> = self.loop_exits[my_loop].1.drain(c0..).collect();
            let brks: Vec<Exit> = self.loop_exits[my_loop].2.drain(b0..).collect();
            breaks_all.extend(brks);
            self.loan_restore(before_loan);
            self.loan_join(after_loan);
            if pass == 0 {
                for (c, borrowed) in conts {
                    self.join(stays(borrowed));
                    self.loan_join(c);
                }
            }
            self.join(before);
        }
        let (_, _, rest_breaks) = self.loop_exits.pop().unwrap();
        breaks_all.extend(rest_breaks);
        for (b, borrowed) in breaks_all {
            self.join(stays(borrowed));
            self.loan_join(b);
        }
        self.loop_defers.pop();
        self.around.pop();
        if x.on.is_some() || x.lanes.is_some() {
            let f = self.passes.pop().unwrap();
            self.check_passes(f);
        }
        self.leave();
        for e in x.e.iter() {
            let snap0 = self.loan_snap();
            self.block(e, live);
            let after = self.loan_snap();
            self.loan_restore(snap0);
            if !definite_leaves(self.s, e) {
                self.loan_join(after);
            }
        }
    }
    /// A function may not return normally while a loan behind one of its
    /// borrows, or inside its result, is in quarantine: the refusal stands
    /// at the call that put it there.
    fn check_return(&mut self, l: usize, vals: &[Ep]) {
        if loan_plant() == 7 {
            return;
        }
        let mut bad: Vec<Path> = vec![];
        for (pname, pt) in self.sig.params.clone() {
            if pt.is_ref() {
                for (p, st) in self.loan_state.clone() {
                    if p.root == pname && st == LState::Quarantine && !bad.contains(&p) {
                        bad.push(p);
                    }
                }
            }
        }
        for v in vals {
            let mut whole: Vec<Path> = vec![];
            if let Some(pp) = self.path(v) {
                whole.push(pp);
            }
            v.visit(&mut |x| {
                // An owner that a call has taken by value and lost is no part of what is returned instead.
                if let Some(pp) = self.path(x).filter(|_| std::ptr::eq(&**x, &**v) || self.t(x).n() != "own") {
                    if let Some(c) = self.loan_prefix(&pp) {
                        if self.lstate(&c) == LState::Quarantine && !bad.contains(&c) {
                            bad.push(c);
                        }
                    }
                }
            });
            for pp in whole {
                for q in self.container_quar(&pp) {
                    if !bad.contains(&q) {
                        bad.push(q);
                    }
                }
            }
        }
        for p in bad {
            let rep = Self::loan_rep(&self.loan_groups, &p);
            let line = self.loan_cause.get(&rep).copied().unwrap_or(l);
            let text = format!("{p} is in quarantine while the function returns");
            self.refuse(line, "borrow-conflict", text);
        }
    }
    /// A function may not fail while a loan behind one of its borrows is in
    /// quarantine, unless its header says it may (`wait event`, an opaque
    /// `of`, or `Quarantined`): the caller then finds it quarantined by the
    /// header alone. With `uses dispatch x` it may fail with the loans
    /// behind `x` in quarantine, and with no others (19.3). The refusal
    /// stands at the call that put it there.
    fn check_fail(&mut self, l: usize) {
        let named = self.dispatch_names(self.me);
        if loan_plant() == 7 || self.in_defer > 0 || named.is_none() && self.callee_qualifies(self.me) {
            return;
        }
        for (pname, pt) in self.sig.params.clone() {
            if !pt.is_ref() {
                continue;
            }
            for (rep, st) in self.loan_state.clone() {
                if st != LState::Quarantine {
                    continue;
                }
                if named.as_ref().is_some_and(|ns| ns.contains(&pname)) {
                    continue;
                }
                let behind = rep.root == pname
                    || self.loan_groups.iter().any(|g| g.contains(&rep) && g.iter().any(|q| q.root == pname));
                if behind {
                    let line = self.loan_cause.get(&rep).copied().unwrap_or(l);
                    let text = format!("{pname} holds a loan in quarantine while the function fails");
                    self.refuse(line, "borrow-conflict", text);
                }
            }
        }
    }
    /// The result borrows only from what its signature names.
    fn check_result(&mut self, loans: &Loans, l: usize) {
        self.n.sources += 1;
        let from = sources(&self.d);
        // What stands for a type parameter borrows what its argument did; the rest borrows what the header names.
        let said = !from.is_empty() || lasting(self.s, &self.d, &self.sig.result);
        let mut seen = BTreeSet::new();
        for (q, _) in loans {
            let r = q.root;
            // A loan from a parameter stands only where the header names
            // it. Where it names a source, that source must be this one;
            // where it names none, the claim of lasting (or a result
            // type that shows no borrow, as an associated type does)
            // does not cover a loan that came from a parameter.
            // A result whose type shows no borrow and no associated type
            // is given, not borrowed (an element taken out of a
            // container): where the header names nothing, its loans are
            // where the value came from, not a source to name.
            let proves = self.s.borrows(&self.sig.result) || assoc_in(&self.sig.result);
            let named = !said && !from.is_empty()
                || from.iter().any(|f| q.within(f))
                || self.d.name.starts_with("literal_")
                || self.d.name == "break_at"
                || from.is_empty() && !proves;
            if !seen.insert((r, named, q.leaves())) {
                continue;
            }
            let param = self.sig.params.iter().find(|p| p.0 == r).map(|p| p.1.clone());
            if self.guards.contains(r) {
                self.refuse(l, "borrow-escapes", format!("the result borrows from the guard {r}"));
            } else if let Some(t) = param {
                if self.dies(q, &t) {
                    self.refuse(l, "borrow-escapes", format!("the result borrows from {r}, which ends here"));
                } else if !named {
                    let names = if from.is_empty() { "no source".to_string() } else { from.join(", ") };
                    let text = format!("the result borrows from {r}, the header names {names}");
                    self.refuse(l, "source-missing", text);
                }
            } else if self.ty.get(r).is_some_and(|t| !t.is_nil() && self.dies(q, t)) {
                self.refuse(l, "borrow-escapes", format!("the result borrows from the local {r}"));
            }
        }
    }
}

/// The parameters behind `from` of a parameter.
/// Changes behind a `&`: its guard or operations put values in.
fn opens(t: &T) -> bool {
    matches!(t.n(), "locked" | "rw_locked" | "spin_locked" | "atomic" | "per_context" | "per_cpu" | "Fifo" | "chain")
}
fn named_sources(d: &Decl) -> Vec<(Name, Name, bool)> {
    let mut r = vec![];
    d.node.visit(&mut |x| {
        if x.n == "param" {
            let n = x.names()[0];
            for p in x.all(&["path"]) {
                // `from self.rest` names what `self` reaches there: the root is enough here.
                let t = p.text();
                r.push((n, name(t.split('.').next().unwrap()), t.contains('.')));
            }
        }
    });
    r
}

fn called(f: &Ep) -> &Ep {
    if let K::Fld(a, _) = &f.k { a } else { f }
}

fn called_receiver<'e>(e: &'e Ep, recv: &Option<Ep>) -> Option<&'e Ep> {
    let r = recv.as_ref()?;
    let mut found = None;
    e.visit(&mut |x| {
        if found.is_none() && Arc::ptr_eq(x, r) {
            found = Some(x);
        }
    });
    found
}

/// Does the header say, by naming no source, that what the result borrows lives as long as the program?
/// Not where nothing but a type parameter may hold the borrow.
fn lasting(s: &Sem, d: &Decl, result: &T) -> bool {
    s.borrows(result) && !writes(result) && !d.name.starts_with("literal_") && d.name != "break_at"
}

/// What stands for a function type, or for a function of an interface, borrows from no more than that one says.
fn check_sources(s: &mut Sem, r: &mut Report, face: Di, own: Di, at: Option<(Name, usize)>) {
    let (a, b) = (s.signature(face), s.signature(own));
    if !s.borrows(&b.result) {
        return;
    }
    let (said, named) = (sources(&s.d(face)), sources(&s.d(own)));
    let place = |all: &crate::sem::Sig, n: &str| all.params.iter().position(|p| p.0 == n.split('.').next().unwrap());
    let skip = b.params.len().saturating_sub(a.params.len());
    let given: BTreeSet<Option<usize>> = said.iter().map(|n| place(&a, n).map(|k| k + skip)).collect();
    for n in named {
        let k = place(&b, n);
        if k.is_some() && !given.contains(&k) {
            let d = s.d(own);
            let text = format!("{} borrows from {n}, {} names no such source", d.name, s.d(face).name);
            match at {
                Some((file, line)) => { let site = crate::mutate::site_at(file!(), line!()); if !crate::mutate::is_muted(site) { r.refusals.push(super::Refusal { file, line, name: "source-missing", text, site }); } }
                None => r.refuse_whole(&d, "source-missing", text),
            }
        }
    }
}

/// A result that borrows names its source; one that writes comes from a borrow that writes, a guard or fresh memory.
fn check_header(s: &mut Sem, r: &mut Report, n: &mut Counts, d: &Decl, i: Di) {
    let sig = s.signature(i);
    for t in sig.params.iter().map(|p| &p.1).chain([&sig.result]) {
        let hidden = matches!(t, T::Ref("out", x) if s.borrows(x));
        if hidden {
            r.refuse(d, d.at.2, "borrow-stored", format!("{}: {t}", d.name));
        }
    }
    if !s.borrows(&sig.result) {
        return;
    }
    n.headers += 1;
    let from = sources(d);
    if d.name.starts_with("literal_") {
        return;
    }
    // Without a source it borrows nothing that a call gives: it lives as long as the program.
    if from.is_empty() && d.name != "break_at" && writes(&sig.result) && !d.has("guard") && !d.has("fresh") {
        return r.refuse(d, d.at.2, "source-missing", format!("result {} names no source", sig.result));
    }
    if !writes(&sig.result) || d.has("guard") || d.has("fresh") {
        return;
    }
    for z in from {
        let root = z.split('.').next().unwrap();
        let Some((_, t)) = sig.params.iter().find(|p| p.0 == root) else { continue };
        if let Some(f) = z.strip_prefix(root).and_then(|f| f.strip_prefix('.')) {
            let of = t.deref().decl().map(|i| s.fields(i));
            if !of.is_some_and(|x| x.iter().any(|x| x.0 == f && x.1.mode() == Some(""))) {
                r.refuse(d, d.at.2, "source-missing", format!("{z} is no field of the kind &"));
            }
        }
        let other = sig.params.iter().any(|p| p.0 != z && writes(&p.1));
        if !writes(t) && !other {
            r.refuse(d, d.at.2, "source-missing", format!("&mut result from {z}: {t}"));
        }
    }
}



pub fn run(s: &mut Sem) -> Report {
    let (mut r, mut n) = (Report::new("bor"), Counts::default());
    for i in super::declarations_all(s) {
        let d = s.d(i);
        for (_, f) in d.parts.iter().filter(|p| s.d(p.1).kind == "fn").copied().collect::<Vec<_>>() {
            for (k, cfg) in s.configs_for(f).into_iter().enumerate() {
                s.prepare(f, &cfg);
                let mut part = (*s.d(f)).clone();
                part.owner = Some(d.name);
                let mut dummy = Counts::default();
                check_header(s, &mut r, if k == 0 { &mut n } else { &mut dummy }, &part, f);
            }
        }
    }
    for (face, own, at, l, _) in s.values.clone() {
        check_sources(s, &mut r, face, own, Some((at.0, at.1 + l)));
    }
    for i in super::functions(s) {
        for (k, cfg) in s.configs_for(i).into_iter().enumerate() {
            s.prepare(i, &cfg);
            let mut dummy = Counts::default();
            run_one(s, &mut r, if k == 0 { &mut n } else { &mut dummy }, i);
        }
    }
    r.summary = format!(
        "{} functions, {} accesses, {} borrows, {} pairs, {} calls, {} sources, {} headers, {} by solver",
        n.functions, n.accesses, n.borrows, n.pairs, n.calls, n.sources, n.headers, n.by_solver
    );
    r
}

fn run_one(s: &mut Sem, r: &mut Report, n: &mut Counts, i: Di) {
        let d = s.d(i);
        check_header(s, r, n, &d, i);
        if let Some(face) = d.implements.and_then(|q| s.d(q).part(d.name)) {
            check_sources(s, r, face, i, None);
        }
        let Some(body) = s.known(i).body.clone() else { return };
        n.functions += 1;
        let sig = s.signature(i);
        let ty = sig.params.iter().cloned().collect();
        let loans = sig.params.iter().map(|p| (p.0, Loans::new())).collect();
        let (scopes, guards) = (vec![Names::new()], Names::new());
        let growing: Names = sig.params.iter().filter(|p| (p.1.is_mut() || p.1.is_ref() && opens(p.1.deref())) && s.borrows(p.1.deref())).map(|p| p.0).collect();
        let from = named_sources(&d);
        let mut deferred = Names::new();
        for s in body.iter() {
            s.visit(&mut |s| if let Sk::Defer { b, .. } = &s.k { named(b, &mut deferred) });
        }
        let mut f =
            Bor { s, r, n, d, me: i, sig, ty, loans, scopes, guards, space_guards: BTreeMap::new(), passes: vec![], around: vec![], lent: BTreeMap::new(), starting: None, temps: 0, siblings: BTreeMap::new(), groups: 0, begin: None, only_read: false, own: BTreeMap::new(), defers: vec![], loop_defers: vec![], in_defer: 0, deferred,
                loan_state: BTreeMap::new(), loan_groups: vec![], ticket_holds: BTreeMap::new(), queue_loans: BTreeMap::new(), gone_paths: BTreeSet::new(), memory_groups: vec![], loan_fails: vec![], loan_cause: BTreeMap::new(), loan_kind: BTreeMap::new(), loop_exits: vec![], qual_cache: std::collections::HashMap::new(), loan_suppress: false, loan_defer_check: false };
        let params0: Vec<(Name, T)> = f.sig.params.iter().cloned().collect();
        for (pname, pt) in &params0 {
            if Bor::loan_ty(&pt) {
                let base = Path { root: pname, way: vec![] };
                let st = if pt.deref().n() == "moving" { LState::Moving } else { LState::Held };
                f.set_lstate(&base, st);
            }
        }
        f.block(&body, &growing);
        f.check_return(body.last().map_or(0, |s| s.l), &[]);
        for p in growing {
            let taken: Names = f.loans.get(p).into_iter().flatten().map(|q| q.0.root).collect();
            for q in taken.into_iter().filter(|q| *q != p && !from.iter().any(|x| (x.0, x.1) == (p, *q))) {
                f.r.refuse_whole(&f.d, "source-missing", format!("{p} takes up a borrow from {q}, the header names it nowhere"));
            }
        }
        // Disjointness the rules above proved: pairs of writing loans of this
        // function whose paths cannot overlap (`Path::overlaps` false) — two
        // fields of one owner, or two parameters. Their loan lines bound the
        // range in which both stood.
        {
            let mut paths: Vec<Path> = vec![];
            for loans in f.loans.values() {
                for (p, writes) in loans {
                    if *writes && !paths.contains(p) {
                        paths.push(p.clone());
                    }
                }
            }
            let param_roots: BTreeSet<Name> = params0.iter().map(|p| p.0).collect();
            for (x, a) in paths.iter().enumerate() {
                for b in &paths[x + 1..] {
                    if a.overlaps(b) {
                        continue;
                    }
                    if a.root != b.root && !(param_roots.contains(&a.root) && param_roots.contains(&b.root)) {
                        continue;
                    }
                    let ca = f.loan_cause.get(a).copied().unwrap_or(f.d.at.2);
                    let cb = f.loan_cause.get(b).copied().unwrap_or(f.d.at.2);
                    let (lo, hi) = (ca.min(cb), ca.max(cb));
                    let fact = super::Fact::Holds(format!("{a} disjoint {b} (loans at lines {}..{})", f.d.at.1 + lo, f.d.at.1 + hi));
                    f.r.facts.push(super::ProvedFact {
                        file: f.d.at.0.to_string(),
                        line: (f.d.at.1 + lo) as i64,
                        decl: i.0 as usize,
                        kind: "disjoint".into(),
                        fact,
                    });
                }
            }
        }
}
