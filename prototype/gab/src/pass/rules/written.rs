//! Memory without contents (10.1): per variable, the set of its written parts.
//!
//! One walk decides every read of a place that may hold no value that `vc` does not decide: a
//! `let` without a value, `= uninit` (whole or in a part), an `&out` parameter, a place emptied
//! by a failing call. The parts decided here are scalars, fields of a record or tuple, the parts
//! of a union case, the parts a literal or an `uninit` assignment gives or leaves, and every
//! place behind an array index or a case. The front of an array or slice reached from its root
//! over fields only, symbolic indices included, and the completeness of a root array or slice
//! given `&out`, are decided by `vc` (`vc/run/written.rs`); here an array step in that front is
//! only refused where a literal part is unwritten. Ways that meet are joined by intersection, a
//! loop by its entry and its end, a failing exit by the state its failure leaves. `&x` and
//! `&mut x` demand the place they name, a value demands the part its place names. `defer` bodies
//! count at the exits where they run: their reads against the state of that exit, their writes
//! only on that exit. `own[unwritten[T]]` is not tracked here: `filled` and `filled_mut` already
//! carry their written prefix to `vc`, which refuses a read past it.
use super::super::Func;
use super::Cx;
use crate::base::ast::{self, Args, Bind, Body, End, Ep, K, Loop, Pat, Sk, S};
use crate::base::name::{name, Name};
use crate::sem::ty::T;
use crate::sem::typ::literal_value;
use crate::sem::Sem;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub fn check(x: &mut Cx, f: &Func) {
    let Some(body) = &f.body else { return };
    let mut w = Written::new(&f, x.s, body);
    let mut st = St::default();
    for (n, t) in &f.sig.params {
        w.types.insert(*n, t.clone());
        if t.mode() == Some("out") {
            st.w.insert(*n, W::None);
            st.tracked.insert(*n);
        }
    }
    let end = w.block(body, st);
    if let Some(st) = &end {
        w.complete(st);
    }
    for (l, n) in &w.found {
        x.r.refuse(&f.d, *l, "read-before-write", n);
    }
    for n in &w.out_bad {
        x.r.refuse_whole(&f.d, "out-unwritten", n);
    }
}

/// A bound of an array: a number, the text of an expression that stands for it, the end
/// (a `len` or an open range), or a prefix only `vc` knows the number of.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Bound {
    Lit(usize),
    Dyn(String),
    End,
    Vc,
}

/// One step of a place below its root.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Step {
    F(Name),
    /// A literal index.
    I(usize),
    /// An index by an expression, by its key.
    D(String),
    /// A range of indices.
    R(Bound, Bound),
    /// A part of a union case, by its place among the parts.
    U(Name, usize),
    /// Several indices at once: the whole element counts.
    M,
}

/// What is written of one array.
#[derive(Clone, PartialEq, Debug)]
struct ArrW {
    /// What every element holds, where a loop or a whole write says so.
    every: Option<Box<W>>,
    /// Literal indices that differ from `every`.
    each: BTreeMap<usize, W>,
    /// Indices by an expression that differ, by the key of that expression.
    dyns: BTreeMap<String, W>,
    /// Elements from the front that are written whole.
    prefix: Option<Bound>,
    /// Ranges written whole, as `&out x[a ..< b]` or a `copy_from` writes them.
    ranges: Vec<(Bound, Bound)>,
    /// The number written is known to `vc` alone (`ensures written(x) == result`).
    vc: bool,
}

impl ArrW {
    fn blank() -> ArrW {
        ArrW { every: None, each: BTreeMap::new(), dyns: BTreeMap::new(), prefix: None, ranges: vec![], vc: false }
    }
}

/// What is written of a value.
#[derive(Clone, PartialEq, Debug)]
enum W {
    All,
    None,
    Rec(BTreeMap<Name, W>),
    Arr(Box<ArrW>),
    Uni { tag: bool, cases: BTreeMap<Name, Vec<W>> },
}

/// The written parts of the tracked roots on one way, and what a borrow in a local reaches.
#[derive(Clone, PartialEq)]
struct St {
    w: BTreeMap<Name, W>,
    alias: BTreeMap<Name, (Name, Vec<Step>)>,
    /// Roots given `uninit` whole or `&out`, whose front `vc` follows from nothing on.
    /// A root that is still `None` there has had nothing written to it; `vc` says of
    /// the read what conditions hold where it stands.
    tracked: BTreeSet<Name>,
    /// A scalar root last given a literal number, unchanged since: enough to know
    /// that a `while` on it runs at least once where it stands.
    vals: BTreeMap<Name, i128>,
}

impl Default for St {
    fn default() -> St {
        St { w: BTreeMap::new(), alias: BTreeMap::new(), tracked: BTreeSet::new(), vals: BTreeMap::new() }
    }
}

#[derive(Clone)]
struct Place {
    root: Name,
    steps: Vec<Step>,
    /// One occurrence of the root, for its type where the declarations do not say it.
    src: Ep,
    /// The expressions an index of the place reads, in the order they stand.
    reads: Vec<Ep>,
}

#[derive(Clone, Copy, PartialEq)]
enum Ctx {
    Value,
    Read,
    Mut,
    Out,
    None,
}

/// What an expression leaves: the way that goes on, a failure its `else` takes, and a
/// failure a `?` carries out of the function.
struct Ev {
    ok: St,
    mf: Option<St>,
    tf: Option<St>,
}

struct Written<'a> {
    s: &'a mut Sem,
    f: &'a Func,
    tracked: BTreeSet<Name>,
    types: BTreeMap<Name, T>,
    found: BTreeSet<(usize, Name)>,
    out_bad: BTreeSet<Name>,
    defers: Vec<(Body, bool)>,
    loop_defers: Vec<usize>,
    loops: Vec<(Option<St>, Option<St>)>,
    in_defer: usize,
}

fn meet_opt(a: Option<St>, b: Option<St>) -> Option<St> {
    match (a, b) {
        (Some(a), Some(b)) => Some(meet_st(&a, &b)),
        (a, None) => a,
        (None, b) => b,
    }
}

fn meet_st(a: &St, b: &St) -> St {
    let mut w = BTreeMap::new();
    let keys: BTreeSet<Name> = a.w.keys().chain(b.w.keys()).copied().collect();
    for k in keys {
        let x = a.w.get(&k).cloned().unwrap_or(W::All);
        let y = b.w.get(&k).cloned().unwrap_or(W::All);
        w.insert(k, meet_w(&x, &y, &None));
    }
    let mut alias = BTreeMap::new();
    for (n, t) in &a.alias {
        if b.alias.get(n) == Some(t) {
            alias.insert(*n, t.clone());
        }
    }
    let tracked: BTreeSet<Name> = a.tracked.intersection(&b.tracked).copied().collect();
    let mut vals = BTreeMap::new();
    for (n, v) in &a.vals {
        if b.vals.get(n) == Some(v) {
            vals.insert(*n, *v);
        }
    }
    St { w, alias, tracked, vals }
}

fn meet_w(a: &W, b: &W, ty: &Option<T>) -> W {
    match (a, b) {
        (W::All, x) | (x, W::All) => x.clone(),
        (W::None, _) | (_, W::None) => W::None,
        (W::Rec(x), W::Rec(y)) => {
            let mut r = BTreeMap::new();
            let keys: BTreeSet<Name> = x.keys().chain(y.keys()).copied().collect();
            for k in keys {
                let ft = ty.as_ref().and_then(|t| field_ty_of(t, &k));
                let xv = x.get(&k).cloned().unwrap_or(W::None);
                let yv = y.get(&k).cloned().unwrap_or(W::None);
                r.insert(k, meet_w(&xv, &yv, &ft));
            }
            W::Rec(r)
        }
        (W::Arr(x), W::Arr(y)) => W::Arr(Box::new(meet_arr(x, y, ty))),
        (W::Uni { tag: t1, cases: c1 }, W::Uni { tag: t2, cases: c2 }) => {
            // A case that stands on one way alone keeps its parts: on the other way the
            // tag is another case, and its part there is never read. A case on both ways
            // meets part by part.
            let mut cases = BTreeMap::new();
            let keys: BTreeSet<Name> = c1.keys().chain(c2.keys()).copied().collect();
            for k in keys {
                let parts = match (c1.get(&k), c2.get(&k)) {
                    (Some(p1), Some(p2)) => {
                        let n = p1.len().max(p2.len());
                        (0..n).map(|i| meet_w(p1.get(i).unwrap_or(&W::None), p2.get(i).unwrap_or(&W::None), &None)).collect()
                    }
                    (Some(p), None) | (None, Some(p)) => p.clone(),
                    (None, None) => vec![],
                };
                cases.insert(k, parts);
            }
            W::Uni { tag: *t1 && *t2, cases }
        }
        _ => W::None,
    }
}

fn meet_arr(a: &ArrW, b: &ArrW, ty: &Option<T>) -> ArrW {
    let et = ty.as_ref().and_then(elem_ty);
    // What stands for an index on one way, and whether it stands there at all: an
    // index known only from the front (a promised, range or symbolic write) is
    // absent here, and absence is not a part left unwritten.
    let at = |x: &ArrW, i: i64| -> (W, bool) {
        if i >= 0 {
            if let Some(w) = x.each.get(&(i as usize)) {
                return (w.clone(), true);
            }
            if x.prefix_covers(i as usize) {
                return (W::All, true);
            }
        }
        match x.every.as_ref() {
            Some(w) => ((**w).clone(), true),
            None => (W::None, false),
        }
    };
    let every = match (&a.every, &b.every) {
        (Some(x), Some(y)) => Some(Box::new(meet_w(x, y, &et))),
        _ => None,
    };
    let mut each = BTreeMap::new();
    let keys: BTreeSet<usize> = a.each.keys().chain(b.each.keys()).copied().collect();
    for i in keys {
        let (x, ex) = at(a, i as i64);
        let (y, ey) = at(b, i as i64);
        let w = meet_w(&x, &y, &et);
        if w == W::None && !(ex && ey) {
            continue;
        }
        each.insert(i, w);
    }
    let mut dyns = BTreeMap::new();
    let dkeys: BTreeSet<String> = a.dyns.keys().chain(b.dyns.keys()).cloned().collect();
    for k in dkeys {
        let (x, ex) = match a.dyns.get(&k) {
            Some(w) => (w.clone(), true),
            None => match a.every.as_ref() {
                Some(w) => ((**w).clone(), true),
                None => (W::None, false),
            },
        };
        let (y, ey) = match b.dyns.get(&k) {
            Some(w) => (w.clone(), true),
            None => match b.every.as_ref() {
                Some(w) => ((**w).clone(), true),
                None => (W::None, false),
            },
        };
        let w = meet_w(&x, &y, &et);
        if w == W::None && !(ex && ey) {
            continue;
        }
        dyns.insert(k, w);
    }
    let prefix = meet_prefix(a.prefix.clone(), b.prefix.clone());
    let ranges = a
        .ranges
        .iter()
        .filter(|r| b.ranges.contains(r))
        .cloned()
        .collect();
    ArrW { every, each, dyns, prefix, ranges, vc: a.vc || b.vc }
}

fn meet_prefix(a: Option<Bound>, b: Option<Bound>) -> Option<Bound> {
    match (a, b) {
        (Some(Bound::Vc), _) | (_, Some(Bound::Vc)) => Some(Bound::Vc),
        (Some(Bound::Lit(x)), Some(Bound::Lit(y))) => Some(Bound::Lit(x.min(y))),
        (Some(Bound::Dyn(x)), Some(Bound::Dyn(y))) if x == y => Some(Bound::Dyn(x)),
        (Some(Bound::End), Some(b)) | (Some(b), Some(Bound::End)) => Some(b),
        (Some(Bound::End), None) | (None, Some(Bound::End)) => None,
        _ => None,
    }
}

impl ArrW {
    fn prefix_covers(&self, i: usize) -> bool {
        match &self.prefix {
            Some(Bound::Lit(k)) => i < *k,
            _ => false,
        }
    }
    fn at_lit(&self, i: usize) -> W {
        if let Some(w) = self.each.get(&i) {
            return w.clone();
        }
        if self.prefix_covers(i) {
            return W::All;
        }
        self.every.as_ref().map_or(W::None, |w| (**w).clone())
    }
}

/// Is `a` known to be no more than `b`?
fn bound_le(a: &Bound, b: &Bound) -> bool {
    match (a, b) {
        (Bound::Lit(x), Bound::Lit(y)) => x <= y,
        (Bound::End, Bound::End) => true,
        (Bound::Dyn(x), Bound::Dyn(y)) => x == y,
        (Bound::Dyn(_), Bound::End) => true,
        (_, Bound::Vc) | (Bound::Vc, _) => false,
        _ => a == b,
    }
}

/// The type behind borrows and labels.
fn plain(t: &T) -> T {
    let mut t = t.clone();
    loop {
        match &t {
            T::Ref(_, x) => t = (**x).clone(),
            T::N(n, a, ..) if matches!(&**n, "secret" | "labeled" | "own" | "lent" | "common" | "exposed" | "moving") && !a.is_empty() => t = a[0].clone(),
            _ => return t,
        }
    }
}

fn elem_ty(t: &T) -> Option<T> {
    match &plain(t) {
        T::Slice(x) | T::Array(_, x) => Some((**x).clone()),
        T::N(n, a, ..) if matches!(&**n, "own" | "lent" | "common" | "exposed") && !a.is_empty() => elem_ty(&a[0]),
        _ => None,
    }
}

fn field_ty_of(t: &T, f: &Name) -> Option<T> {
    match &plain(t) {
        T::Tuple(fs) => fs.iter().find(|x| x.0 == *f).map(|x| x.1.clone()),
        _ => None,
    }
}

fn array_len(t: &T) -> Option<usize> {
    match &plain(t) {
        T::Array(n, _) => literal_value_of(n),
        _ => None,
    }
}

fn literal_value_of(n: &Name) -> Option<usize> {
    crate::sem::typ::number_literal(n).and_then(|v| if v >= 0 { Some(v as usize) } else { None })
}

/// A key for an expression: the names in it stand between markers, so that a later
/// assignment to one of them is seen to leave the key.
fn key(e: &Ep) -> String {
    match &e.k {
        K::Id(n) => format!("§{n}§"),
        K::Lit(_, s) => format!("«{s}»"),
        K::Dot(n) => format!(".{n}"),
        K::Fld(a, f) => format!("{}.{}", key(a), f),
        K::Idx(a, x) => format!("{}[{}]", key(a), key(x)),
        K::Un(o, a) => format!("{o}{}", key(a)),
        K::Bin(o, a, b) => format!("({} {o} {})", key(a), key(b)),
        K::Call(f, a) => format!("{}({})", key(f), a.iter().map(|x| key(&x.1)).collect::<Vec<_>>().join(",")),
        K::As(a, _) | K::Try(a) | K::Gen(a, _) => key(a),
        K::Rng(o, a, b) => format!("{} {o} {}", key(a), key(b)),
        K::Idxn(a, xs) => format!("{}[{}]", key(a), xs.iter().map(key).collect::<Vec<_>>().join(",")),
        _ => e.kind().to_string(),
    }
}

fn bound_of(e: &Ep) -> Bound {
    if let Some(v) = literal_value(e) {
        if v >= 0 {
            return Bound::Lit(v as usize);
        }
    }
    if let K::Fld(_, f) = &e.k {
        if matches!(&**f, "len" | "count") {
            return Bound::End;
        }
    }
    Bound::Dyn(key(e))
}

fn root_name(e: &Ep) -> Option<Name> {
    match &e.k {
        K::Id(n) => Some(*n),
        K::Fld(a, _) | K::Idx(a, _) | K::Un(_, a) | K::Gen(a, _) | K::Idxn(a, _) | K::Try(a) => root_name(a),
        _ => None,
    }
}

/// What a `written(param)` clause says, as a bound.
#[derive(Clone, Debug)]
enum WBound {
    Whole,
    Lit(usize),
    Dyn(String),
    /// A number only `vc` is given: it stands in a clause over `result`.
    Vc,
    /// Nothing is promised written.
    Empty,
}

fn written_call(e: &Ep, param: &Name) -> bool {
    let Some((f, a)) = e.call() else { return false };
    f.id() == Some("written") && a.first().is_some_and(|x| root_name(&x.1) == Some(*param))
}

/// The right-hand sides of `written(param) == ..` in the clauses, and whether any
/// other comparison on `written(param)` stands there.
fn written_bounds(clauses: &[Ep], param: &Name) -> (Vec<Ep>, bool) {
    let mut rhs = vec![];
    let mut other = false;
    for c in clauses {
        c.visit(&mut |e| {
            if let K::Bin(op, a, b) = &e.k {
                if **op == *"==" && written_call(a, param) {
                    rhs.push((*b).clone());
                } else if **op == *"==" && written_call(b, param) {
                    rhs.push((*a).clone());
                } else if written_call(a, param) || written_call(b, param) {
                    other = true;
                }
            }
        });
    }
    (rhs, other)
}

fn mentions(e: &Ep, n: &str) -> bool {
    let mut hit = false;
    e.visit(&mut |x| hit |= x.id().is_some_and(|i| i == n));
    hit
}

impl<'a> Written<'a> {
    fn new(f: &'a Func, s: &'a mut Sem, body: &Body) -> Written<'a> {
        let mut w = Written {
            s,
            f,
            tracked: BTreeSet::new(),
            types: BTreeMap::new(),
            found: BTreeSet::new(),
            out_bad: BTreeSet::new(),
            defers: vec![],
            loop_defers: vec![],
            loops: vec![],
            in_defer: 0,
        };
        w.tracked = w.scan(body);
        for (n, t) in &f.sig.params {
            w.types.insert(*n, t.clone());
        }
        w
    }

    /// The roots that can hold memory without contents anywhere in the body.
    fn scan(&mut self, body: &Body) -> BTreeSet<Name> {
        let mut roots: BTreeSet<Name> = self
            .f
            .sig
            .params
            .iter()
            .filter(|p| p.1.mode() == Some("out"))
            .map(|p| p.0)
            .collect();
        let mut edges: Vec<(Name, Name)> = vec![];
        let mut unwritten_typed: BTreeSet<Name> = BTreeSet::new();
        fn put(roots: &mut BTreeSet<Name>, b: &Bind) {
            match b {
                Bind::Name { n, .. } => {
                    roots.insert(*n);
                }
                Bind::Parts(ps) => ps.iter().for_each(|p| put(roots, &p.1)),
                Bind::Skip => {}
            }
        }
        fn names_of(b: &Bind, out: &mut Vec<Name>) {
            match b {
                Bind::Name { n, .. } => out.push(*n),
                Bind::Parts(ps) => ps.iter().for_each(|p| names_of(&p.1, out)),
                Bind::Skip => {}
            }
        }
        fn binds_of_pat(p: &Pat, out: &mut Vec<Name>) {
            if let Pat::Case(_, ps) = p {
                if let Some(ps) = ps {
                    ps.iter().for_each(|x| names_of(&x.1, out));
                }
            }
        }
        let has_uninit = |e: &Ep| {
            let mut hit = false;
            e.visit(&mut |x| hit |= matches!(x.k, K::Uninit));
            hit
        };
        for (n, _) in self.f.sig.params.iter().filter(|p| p.1.mode() == Some("out")) {
            let _ = n;
        }
        ast::each(body, &mut |st| {
            match &st.k {
                Sk::Let { b, v, .. } => {
                    let mut names = vec![];
                    names_of(b, &mut names);
                    match v {
                        None => put(&mut roots, b),
                        Some(e) => {
                            if has_uninit(e) {
                                put(&mut roots, b);
                            }
                            if let Some(r) = root_name(e) {
                                for n in names {
                                    edges.push((n, r));
                                }
                            }
                        }
                    }
                }
                Sk::Assign { p, v, .. } => {
                    if let Some(r) = root_name(p) {
                        if has_uninit(v) {
                            roots.insert(r);
                        }
                        if let Some(q) = root_name(v) {
                            edges.push((r, q));
                        }
                    }
                }
                Sk::Match { e, arms, .. } => {
                    if let Some(r) = root_name(e) {
                        for a in arms {
                            let mut names = vec![];
                            a.pats.iter().for_each(|p| binds_of_pat(p, &mut names));
                            for n in names {
                                edges.push((n, r));
                            }
                        }
                    }
                }
                Sk::Loop(l) => {
                    if let (Some(src), Some(r)) = (&l.src, l.src.as_ref().and_then(|e| root_name(e))) {
                        let _ = src;
                        let mut names = vec![];
                        if let Some(b) = &l.v {
                            names_of(b, &mut names);
                        }
                        for n in names {
                            edges.push((n, r));
                        }
                    }
                }
                _ => {}
            }
            // places handed over to be written, and owners of unwritten memory
            for e in st.exprs() {
                e.visit(&mut |x| {
                    if let K::Id(n) = &x.k {
                        let t = self.s.i(x).ty.deref();
                        let t = if t.n() == "own" { t.arg(0) } else { t };
                        if t.n() == "unwritten" {
                            unwritten_typed.insert(*n);
                        }
                    }
                    if let Some((_, args)) = x.call() {
                        for (_, a) in args {
                            if let K::Un(o, p) = &a.k {
                                if &**o == "&out" {
                                    if let Some(r) = root_name(p) {
                                        roots.insert(r);
                                    }
                                }
                            }
                        }
                    }
                });
            }
        });
        loop {
            let mut grew = false;
            for (to, from) in &edges {
                if roots.contains(from) && roots.insert(*to) {
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        roots.retain(|n| !unwritten_typed.contains(n));
        roots
    }

    fn clauses_of(&mut self, g: crate::sem::ty::Di, kind: &str) -> Vec<Ep> {
        let known: Vec<Ep> = self.s.known(g).clauses.iter().filter(|c| &*c.0 == kind).map(|c| c.1.clone()).collect();
        if !known.is_empty() {
            return known;
        }
        self.s.d(g).clauses.iter().filter(|c| &*c.0 == kind).map(|c| ast::expr(&c.1)).collect()
    }

    /// The bound a callee promises for one of its parameters, in the caller's words.
    fn caller_bound(&mut self, g: crate::sem::ty::Di, param: &Name, args: &BTreeMap<Name, Ep>, failing: bool) -> WBound {
        let kind = if failing { "ensures else" } else { "ensures" };
        let clauses = self.clauses_of(g, kind);
        let (rhs, other) = written_bounds(&clauses, param);
        if rhs.is_empty() {
            return if failing {
                WBound::Empty
            } else if other {
                WBound::Vc
            } else {
                WBound::Whole
            };
        }
        let mut best: Option<WBound> = None;
        for r in &rhs {
            let b = self.classify(r, param, args);
            best = Some(match (best, b) {
                (Some(WBound::Whole), _) | (_, WBound::Whole) => WBound::Whole,
                (Some(WBound::Lit(x)), WBound::Lit(y)) => WBound::Lit(x.max(y)),
                (Some(WBound::Vc), x) => x,
                (Some(WBound::Empty), x) => x,
                (Some(x), _) => x,
                (None, x) => x,
            });
        }
        let b = best.unwrap_or(WBound::Whole);
        if failing {
            match b {
                WBound::Vc | WBound::Empty => WBound::Empty,
                _ => b,
            }
        } else {
            b
        }
    }

    fn classify(&self, r: &Ep, param: &Name, args: &BTreeMap<Name, Ep>) -> WBound {
        if let K::Fld(a, f) = &r.k {
            if root_name(a) == Some(*param) && matches!(&**f, "len" | "count") {
                return WBound::Whole;
            }
        }
        if let Some(v) = literal_value(r) {
            if v >= 0 {
                return WBound::Lit(v as usize);
            }
        }
        if mentions(r, "result") || mentions(r, "old") {
            return WBound::Vc;
        }
        WBound::Dyn(key_subst(r, args))
    }

    /// `&out` completeness at a normal return.
    fn complete(&mut self, st: &St) {
        let outs: Vec<(Name, T)> = self
            .f
            .sig
            .params
            .iter()
            .filter(|p| p.1.mode() == Some("out"))
            .map(|(n, t)| (*n, t.deref().clone()))
            .collect();
        for (n, ty) in &outs {
            // The front of a root array or slice is decided by `vc`, whole or as far as
            // `ensures written` says; the other roots are decided here.
            if matches!(plain(ty), T::Slice(_) | T::Array(..)) {
                continue;
            }
            let w = st.w.get(n).cloned().unwrap_or(W::All);
            let clauses = self.clauses_of(self.f.i, "ensures");
            let (rhs, _) = written_bounds(&clauses, n);
            if rhs.is_empty() {
                if !self.fully(&w, &Some(ty.clone())) {
                    self.out_bad.insert(*n);
                }
                continue;
            }
            for r in &rhs {
                if !self.satisfies(&w, n, ty, r) {
                    self.out_bad.insert(*n);
                }
            }
        }
    }

    fn satisfies(&mut self, w: &W, param: &Name, ty: &T, r: &Ep) -> bool {
        let empty: BTreeMap<Name, Ep> = BTreeMap::new();
        match self.classify(r, param, &empty) {
            WBound::Whole => self.fully(w, &Some(ty.clone())),
            WBound::Lit(k) => self.range_ok(w, ty, &Bound::Lit(0), &Bound::Lit(k)),
            WBound::Dyn(kkey) => {
                if self.fully(w, &Some(ty.clone())) {
                    return true;
                }
                match w {
                    W::Arr(a) => a.prefix.as_ref() == Some(&Bound::Dyn(kkey)),
                    _ => false,
                }
            }
            WBound::Vc => self.fully(w, &Some(ty.clone())),
            WBound::Empty => false,
        }
    }

    fn range_ok(&mut self, w: &W, ty: &T, lo: &Bound, hi: &Bound) -> bool {
        match w {
            W::All => true,
            W::Arr(a) => arr_range_covered(a, lo, hi),
            _ => self.fully(w, &Some(ty.clone())),
        }
    }

    fn fully(&mut self, w: &W, ty: &Option<T>) -> bool {
        match w {
            W::All => true,
            W::None => false,
            W::Rec(m) => {
                let fields: Vec<(Name, Option<T>)> = match ty.as_ref().map(|t| plain(t)) {
                    Some(T::Tuple(fs)) => fs.iter().map(|x| (x.0.clone(), Some(x.1.clone()))).collect(),
                    Some(t) => match t.decl() {
                        Some(d) if matches!(&*self.s.d(d).kind, "record" | "layout") => {
                            self.s.members(&t).iter().map(|x| (x.0.clone(), Some(x.1.clone()))).collect()
                        }
                        _ => m.keys().map(|k| (*k, None)).collect(),
                    },
                    None => m.keys().map(|k| (*k, None)).collect(),
                };
                !fields.is_empty()
                    && fields.iter().all(|(n, ft)| m.get(n).map_or(false, |x| self.fully(x, ft)))
            }
            W::Arr(a) => arr_fully(a, ty.as_ref().and_then(array_len)),
            W::Uni { tag, cases } => {
                if !*tag {
                    return false;
                }
                let mut all = true;
                for parts in cases.values() {
                    for p in parts {
                        all &= self.fully(p, &None);
                    }
                }
                all
            }
        }
    }

    fn root_ty(&mut self, place: &Place) -> Option<T> {
        if let Some(t) = self.types.get(&place.root) {
            return Some(plain(t));
        }
        let t = self.s.i(&place.src).ty.clone();
        if t.is_nil() {
            return None;
        }
        let t = plain(&t);
        self.types.insert(place.root, t.clone());
        Some(t)
    }

    fn expand(&mut self, ty: &Option<T>, all: bool) -> W {
        let Some(t) = ty.as_ref().map(plain) else {
            return if all { W::All } else { W::Rec(BTreeMap::new()) };
        };
        match &t {
            T::Tuple(fs) => W::Rec(fs.iter().map(|x| (x.0.clone(), if all { W::All } else { W::None })).collect()),
            T::Slice(_) | T::Array(..) => {
                let mut a = ArrW::blank();
                if all {
                    a.every = Some(Box::new(W::All));
                }
                W::Arr(Box::new(a))
            }
            _ => match t.decl() {
                Some(d) if matches!(&*self.s.d(d).kind, "record" | "layout") => {
                    W::Rec(self.s.members(&t).iter().map(|x| (x.0.clone(), if all { W::All } else { W::None })).collect())
                }
                Some(d) if &*self.s.d(d).kind == "union" => {
                    let mut cases = BTreeMap::new();
                    for (cn, fs) in self.s.cases(d) {
                        cases.insert(cn, fs.iter().map(|_| if all { W::All } else { W::None }).collect());
                    }
                    W::Uni { tag: all, cases }
                }
                _ => {
                    if all {
                        W::All
                    } else {
                        W::None
                    }
                }
            },
        }
    }

    fn field_ty(&mut self, ty: &Option<T>, f: &Name) -> Option<T> {
        let t = ty.as_ref().map(plain)?;
        if let Some(ft) = field_ty_of(&t, f) {
            return Some(ft);
        }
        match t.decl() {
            Some(d) if matches!(&*self.s.d(d).kind, "record" | "layout") => {
                let bound = self.s.bound_of(&t);
                self.s.members(&t).iter().find(|x| x.0 == *f).map(|x| {
                    let _ = &bound;
                    x.1.clone()
                })
            }
            _ => None,
        }
    }

    /// Does the place reach an array or slice over fields only, or stand on one whole?
    fn front_array(&mut self, place: &Place) -> bool {
        let mut ty = self.root_ty(place);
        for step in &place.steps {
            match step {
                Step::F(_) => ty = match step {
                    Step::F(f) => self.field_ty(&ty, f),
                    _ => None,
                },
                Step::I(_) | Step::D(_) | Step::R(..) => return ty.as_ref().is_some_and(|t| elem_ty(t).is_some()),
                _ => return false,
            }
        }
        ty.as_ref().is_some_and(|t| elem_ty(t).is_some())
    }

    fn demand(&mut self, st: &mut St, place: &Place, line: usize) {
        let root = place.root;
        if !self.tracked.contains(&root) {
            return;
        }
        let w = st.w.get(&root).cloned().unwrap_or(W::All);
        // A root given `uninit` whole, or `&out`, that nothing has been written to:
        // its front is `vc`'s from nothing on, conditions where the read stands
        // included. A part given `uninit` inside a value is not such a root.
        if matches!(w, W::None) && st.tracked.contains(&root) && self.front_array(place) {
            // `vc` decides this read; behind it the place counts as read here, so a
            // value taken from it is a written value in this rule's state.
            let place = place.clone();
            self.put_at(st, &place, W::All);
            return;
        }
        let ty = self.root_ty(place);
        if !self.demands(&w, &ty, &place.steps, true) {
            self.found.insert((line, root));
            // the read is refused once; behind it the place counts as read, not as a new error
            let place = place.clone();
            self.put_at(st, &place, W::All);
        }
    }

    /// What a function written in a call reads around it, it reads at the call.
    fn demand_captured(&mut self, info: &crate::sem::Info, st: &mut St, line: usize) {
        let mut names: Vec<Name> = vec![];
        if let Some(g) = info.func {
            if let Some((captured, _)) = self.s.captured.get(&g) {
                names.extend(captured.iter().filter_map(|c| c.id()));
            }
        }
        for t in info.bound.iter().flat_map(|b| b.values()) {
            let T::Const(n) = t else { continue };
            let Some(i) = self.s.m(self.f.d.m).d.get(n).copied() else { continue };
            if let Some((captured, _)) = self.s.captured.get(&i) {
                names.extend(captured.iter().filter_map(|c| c.id()));
            }
        }
        for n in names {
            if !self.tracked.contains(&n) {
                continue;
            }
            let w = st.w.get(&n).cloned().unwrap_or(W::All);
            let ty = self.types.get(&n).cloned().map(|t| plain(&t));
            if !self.fully(&w, &ty) {
                self.found.insert((line, n));
                st.w.insert(n, W::All);
            }
        }
    }

    /// `zone` is the front `vc` follows: from the root over fields only. An array step there is
    /// decided by `vc`, except a part a literal or an `uninit` assignment left unwritten, which
    /// stays here. Behind an array step, and behind a case, this rule decides again.
    fn demands(&mut self, w: &W, ty: &Option<T>, steps: &[Step], zone: bool) -> bool {
        if steps.is_empty() {
            if zone {
                if let W::Arr(a) = w {
                    // The front is `vc`'s; a part a literal left unwritten stays here: an
                    // element in `each`, or every element, that is not written whole.
                    if self.fully(w, ty) {
                        return true;
                    }
                    // A slice root is read as its handle: the elements
                    // behind it are judged at their own places, so a part
                    // a failing `&out` left unwritten (zeroed at allocation,
                    // lent, failed) does not refuse reading the slice
                    // itself, as `defer s.free()` does.
                    if matches!(ty, Some(T::Slice(_))) {
                        let et = ty.as_ref().and_then(elem_ty);
                        return a.every.as_deref().is_some_and(|x| self.fully(x, &et));
                    }
                    let et = ty.as_ref().and_then(elem_ty);
                    let hole = a.each.values().any(|x| !self.fully(x, &et))
                        || a.every.as_deref().is_some_and(|x| !self.fully(x, &et));
                    return !hole;
                }
            }
            return self.fully(w, ty);
        }
        if matches!(w, W::All) {
            return true;
        }
        // An empty range reads nothing, whatever stands in the array.
        if zone {
            if let Step::R(lo, hi) = &steps[0] {
                if lo == hi && steps[1..].iter().all(|s| matches!(s, Step::F(f) if matches!(&**f, "len" | "count"))) {
                    return true;
                }
            }
        }
        let (step, rest) = (&steps[0], &steps[1..]);
        match w {
            W::None => {
                // `len` of an array reads no element.
                matches!(step, Step::F(f) if matches!(&**f, "len" | "count"))
                    && ty.as_ref().is_some_and(|t| elem_ty(t).is_some())
            }
            W::All => true,
            W::Rec(m) => match step {
                Step::F(f) => {
                    if matches!(&**f, "len" | "count") && ty.as_ref().is_some_and(|t| elem_ty(t).is_some()) {
                        return rest.is_empty();
                    }
                    let ft = self.field_ty(ty, f);
                    match m.get(f) {
                        Some(x) => self.demands(x, &ft, rest, zone),
                        None => matches!(step, Step::F(f) if matches!(&**f, "len" | "count")),
                    }
                }
                _ => false,
            },
            W::Arr(a) => {
                let et = ty.as_ref().and_then(elem_ty);
                match step {
                    Step::F(f) if matches!(&**f, "len" | "count") => rest.is_empty(),
                    Step::I(i) => {
                        if a.vc {
                            return true;
                        }
                        if zone {
                            if rest.is_empty() {
                                // The element itself: a literal part in `each`, or every
                                // element from `every`, is decided here; an element known
                                // only from the front (a symbolic, range or promised
                                // write, or none at all) is `vc`'s.
                                if let Some(ew) = a.each.get(i) {
                                    let ew = ew.clone();
                                    return self.fully(&ew, &et);
                                }
                                if let Some(ev) = a.every.as_deref() {
                                    let ev = ev.clone();
                                    return self.fully(&ev, &et);
                                }
                                return true;
                            }
                            // Behind the index this rule decides the element again.
                            let ew = match a.each.get(i) {
                                Some(x) => x.clone(),
                                None => match a.every.as_deref() {
                                    Some(x) => x.clone(),
                                    None => return false,
                                },
                            };
                            return self.demands(&ew, &et, rest, false);
                        }
                        let ew = a.at_lit(*i);
                        self.demands(&ew, &et, rest, false)
                    }
                    Step::D(k) => {
                        if a.vc {
                            return true;
                        }
                        if zone && rest.is_empty() {
                            // The element itself, at the index as written: what stands
                            // for this index, or for every index, is decided here. A
                            // literal part left unwritten may be the one this index
                            // names, and `vc` follows no front of a literal array, so
                            // it stays here too. Anything else is `vc`'s front.
                            if let Some(ew) = a.dyns.get(k) {
                                let ew = ew.clone();
                                return self.fully(&ew, &et);
                            }
                            if a.each.values().any(|x| !self.fully(x, &et)) {
                                return false;
                            }
                            if let Some(ev) = a.every.as_deref() {
                                let ev = ev.clone();
                                return self.fully(&ev, &et);
                            }
                            return true;
                        }
                        if let Some(ew) = a.dyns.get(k) {
                            let ew = ew.clone();
                            return self.demands(&ew, &et, rest, false);
                        }
                        match &a.every {
                            Some(ew) => {
                                let ew = (**ew).clone();
                                self.demands(&ew, &et, rest, false)
                            }
                            None => false,
                        }
                    }
                    Step::R(lo, hi) => {
                        if a.vc {
                            return true;
                        }
                        if zone {
                            if rest.iter().all(|s| matches!(s, Step::F(f) if matches!(&**f, "len" | "count"))) {
                                // The range itself: `vc` decides whether it lies in the
                                // front. A literal part it covers that is not written
                                // whole stays here, as does every element where `every`
                                // is unwritten.
                                if let (Bound::Lit(l), Bound::Lit(h)) = (lo, hi) {
                                    if a.each.iter().any(|(i, x)| *i >= *l && i < h && !self.fully(x, &et)) {
                                        return false;
                                    }
                                } else if a.each.values().any(|x| !self.fully(x, &et)) {
                                    return false;
                                }
                                if let Some(ev) = a.every.as_deref() {
                                    let ev = ev.clone();
                                    if !self.fully(&ev, &et) {
                                        return false;
                                    }
                                }
                                return true;
                            }
                            let hole = matches!(a.every.as_deref(), Some(W::None))
                                || match (lo, hi) {
                                    (Bound::Lit(l), Bound::Lit(h)) => (*l..*h).any(|i| matches!(a.each.get(&i), Some(W::None))),
                                    _ => a.each.values().any(|x| matches!(x, W::None)),
                                };
                            if !hole {
                                let whole = W::Arr(a.clone());
                                return self.demands(&whole, ty, rest, false);
                            }
                        }
                        if !arr_range_covered(a, lo, hi) {
                            return false;
                        }
                        // behind a range only `len` or a further index can stand, and the
                        // range itself already covers every element of it
                        rest.iter().all(|s| matches!(s, Step::F(f) if matches!(&**f, "len" | "count")))
                            || matches!(rest.first(), Some(Step::I(_)) | Some(Step::D(_)))
                    }
                    Step::M => self.fully(w, ty),
                    _ => false,
                }
            }
            W::Uni { tag, cases } => match step {
                Step::U(case, idx) => {
                    if !*tag {
                        return false;
                    }
                    match cases.get(case).and_then(|ps| ps.get(*idx)) {
                        Some(p) => self.demands(p, &None, rest, false),
                        None => false,
                    }
                }
                _ => false,
            },
        }
    }

    fn sub_w(&mut self, w: &W, ty: &Option<T>, steps: &[Step]) -> W {
        if steps.is_empty() {
            return w.clone();
        }
        let (step, rest) = (&steps[0], &steps[1..]);
        match w {
            W::All => W::All,
            W::None => W::None,
            W::Rec(m) => match step {
                Step::F(f) => match m.get(f) {
                    Some(x) => {
                        let ft = self.field_ty(ty, f);
                        self.sub_w(x, &ft, rest)
                    }
                    None => W::None,
                },
                _ => W::None,
            },
            W::Arr(a) => {
                let et = ty.as_ref().and_then(elem_ty);
                match step {
                    Step::I(i) => {
                        let ew = a.at_lit(*i);
                        self.sub_w(&ew, &et, rest)
                    }
                    Step::D(k) => {
                        let ew = a.dyns.get(k).cloned().unwrap_or_else(|| W::None);
                        self.sub_w(&ew, &et, rest)
                    }
                    Step::R(_, _) => W::Arr(a.clone()),
                    _ => W::None,
                }
            }
            W::Uni { cases, .. } => match step {
                Step::U(case, idx) => match cases.get(case).and_then(|ps| ps.get(*idx)) {
                    Some(p) => self.sub_w(p, &None, rest),
                    None => W::None,
                },
                _ => W::None,
            },
        }
    }

    /// The written state of the value an expression gives, in `st` before it is stored.
    fn subst(&mut self, e: &Ep, st: &St) -> W {
        match &e.k {
            K::Uninit => W::None,
            K::Lit(..) | K::Dot(_) => W::All,
            K::Try(a) | K::As(a, _) | K::Gen(a, _) => self.subst(a, st),
            K::OrElse(a, b) => {
                let x = self.subst(a, st);
                let y = self.subst(b, st);
                meet_w(&x, &y, &None)
            }
            K::Arr(xs) => {
                let mut a = ArrW::blank();
                let mut prefix = 0usize;
                let mut still = true;
                for (i, x) in xs.iter().enumerate() {
                    let w = self.subst(x, st);
                    if still && w == W::All {
                        prefix += 1;
                    } else {
                        still = false;
                    }
                    a.each.insert(i, w);
                }
                if prefix > 0 {
                    a.prefix = Some(Bound::Lit(prefix));
                }
                W::Arr(Box::new(a))
            }
            K::Rep(x, n) => {
                let w = self.subst(x, st);
                let mut a = ArrW::blank();
                a.every = Some(Box::new(w.clone()));
                if w == W::All {
                    if let Some(ln) = literal_value(n).and_then(|v| if v >= 0 { Some(v as usize) } else { None }) {
                        a.prefix = Some(Bound::Lit(ln));
                    }
                }
                W::Arr(Box::new(a))
            }
            K::Call(fc, ca) => {
                let info = self.s.i(e);
                if let Some(d) = info.ctor {
                    let args: Args = info.filled.clone().unwrap_or_else(|| ca.clone());
                    let fields = self.s.fields(d).iter().map(|x| x.0).collect::<Vec<_>>();
                    let mut m = BTreeMap::new();
                    for (i, (n, x)) in args.iter().enumerate() {
                        let fname = n.clone().or_else(|| fields.get(i).copied());
                        if let Some(fname) = fname {
                            m.insert(fname, self.subst(x, st));
                        }
                    }
                    if m.values().all(|w| *w == W::All) && m.len() == fields.len() {
                        return W::All;
                    }
                    return W::Rec(m);
                }
                if let K::Dot(case) = &fc.k {
                    let mut parts = vec![];
                    for (_, x) in ca {
                        parts.push(self.subst(x, st));
                    }
                    let mut cases = BTreeMap::new();
                    cases.insert(case.clone(), parts);
                    return W::Uni { tag: true, cases };
                }
                W::All
            }
            _ => {
                if let Some(place) = self.parse_place(st, e) {
                    if self.tracked.contains(&place.root) {
                        let w = st.w.get(&place.root).cloned().unwrap_or(W::All);
                        let ty = self.types.get(&place.root).cloned().map(|t| plain(&t));
                        return self.sub_w(&w, &ty, &place.steps);
                    }
                }
                W::All
            }
        }
    }

    fn parse_place(&self, st: &St, e: &Ep) -> Option<Place> {
        match &e.k {
            K::Id(n) => {
                if let Some((root, steps)) = st.alias.get(n) {
                    return Some(Place { root: *root, steps: steps.clone(), src: e.clone(), reads: vec![] });
                }
                Some(Place { root: *n, steps: vec![], src: e.clone(), reads: vec![] })
            }
            K::Fld(a, f) => {
                let mut p = self.parse_place(st, a)?;
                p.steps.push(Step::F((*f).clone()));
                Some(p)
            }
            K::Idx(a, x) => {
                let mut p = self.parse_place(st, a)?;
                if let K::Rng(o, lo, hi) = &x.k {
                    let hib = if **o == *"..<" { bound_of(hi) } else { inc_bound(hi) };
                    p.steps.push(Step::R(bound_of(lo), hib));
                    p.reads.push((*lo).clone());
                    p.reads.push((*hi).clone());
                } else if let Some(v) = literal_value(x) {
                    if v >= 0 {
                        p.steps.push(Step::I(v as usize));
                    } else {
                        p.steps.push(Step::D(key(x)));
                        p.reads.push((*x).clone());
                    }
                } else {
                    p.steps.push(Step::D(key(x)));
                    p.reads.push((*x).clone());
                }
                Some(p)
            }
            K::Idxn(a, _) => {
                let mut p = self.parse_place(st, a)?;
                p.steps.push(Step::M);
                Some(p)
            }
            K::Un(o, a) if &**o == "*" => self.parse_place(st, a),
            K::Gen(a, _) => self.parse_place(st, a),
            K::Try(a) => self.parse_place(st, a),
            _ => None,
        }
    }

    /// Writes `value` at the place, in a state.
    fn put_at(&mut self, st: &mut St, place: &Place, value: W) {
        let root = place.root;
        if !self.tracked.contains(&root) {
            return;
        }
        let cur = st.w.get(&root).cloned().unwrap_or(W::All);
        let ty = self.root_ty(place);
        let new = self.write_at(&cur, &ty, &place.steps, value);
        st.w.insert(root, new);
    }

    fn write_at(&mut self, w: &W, ty: &Option<T>, steps: &[Step], value: W) -> W {
        if steps.is_empty() {
            return value;
        }
        let base = match w {
            W::All => self.expand(ty, true),
            W::None => self.expand(ty, false),
            x => x.clone(),
        };
        let (step, rest) = (&steps[0], &steps[1..]);
        match base {
            W::Rec(mut m) => {
                if let Step::F(f) = step {
                    let ft = self.field_ty(ty, f);
                    let old = m.get(f).cloned().unwrap_or(W::None);
                    let new = self.write_at(&old, &ft, rest, value);
                    m.insert((*f).clone(), new);
                    W::Rec(m)
                } else {
                    W::None
                }
            }
            W::Arr(mut a) => {
                let et = ty.as_ref().and_then(elem_ty);
                match step {
                    Step::I(i) => {
                        let old = a.at_lit(*i);
                        let new = self.write_at(&old, &et, rest, value);
                        let full = self.fully(&new, &et);
                        a.each.insert(*i, new);
                        if full {
                            if let Some(Bound::Lit(k)) = a.prefix {
                                if *i == k {
                                    let mut nk = k + 1;
                                    while a.each.get(&nk) == Some(&W::All) {
                                        nk += 1;
                                    }
                                    a.prefix = Some(Bound::Lit(nk));
                                }
                            } else if *i == 0 && a.prefix.is_none() {
                                a.prefix = Some(Bound::Lit(1));
                            }
                        }
                        W::Arr(a)
                    }
                    Step::D(k) => {
                        let old = a.dyns.get(k).cloned().unwrap_or_else(|| W::None);
                        let new = self.write_at(&old, &et, rest, value);
                        a.dyns.insert(k.clone(), new);
                        W::Arr(a)
                    }
                    Step::R(lo, hi) => {
                        if value == W::All {
                            a.ranges.push((lo.clone(), hi.clone()));
                            if *lo == Bound::Lit(0) {
                                a.prefix = Some(hi.clone());
                            }
                        } else if value == W::None {
                            a.ranges.retain(|r| !(bound_le(lo, &r.0) && bound_le(&r.1, hi)));
                            a.prefix = None;
                            a.each.retain(|i, _| !(matches!(lo, Bound::Lit(l) if *i >= *l) && matches!(hi, Bound::Lit(h) if *i < *h)));
                            a.dyns.clear();
                            a.every = None;
                        }
                        W::Arr(a)
                    }
                    Step::M => value,
                    _ => W::None,
                }
            }
            W::Uni { tag, mut cases } => {
                if let Step::U(case, idx) = step {
                    let parts = cases.entry((*case).clone()).or_default();
                    while parts.len() <= *idx {
                        parts.push(W::None);
                    }
                    let old = parts[*idx].clone();
                    let new = self.write_at(&old, &None, rest, value);
                    parts[*idx] = new;
                    W::Uni { tag: true, cases }
                } else {
                    let _ = tag;
                    W::None
                }
            }
            other => other,
        }
    }

    /// Forgets dynamic indices and prefixes that read a variable now assigned.
    fn scrub(&self, st: &mut St, n: &Name) {
        let mark = format!("§{n}§");
        fn go(w: &mut W, mark: &str) {
            match w {
                W::Arr(a) => {
                    a.dyns.retain(|k, _| !k.contains(mark));
                    if let Some(Bound::Dyn(k)) = &a.prefix {
                        if k.contains(mark) {
                            a.prefix = None;
                        }
                    }
                    a.ranges.retain(|(lo, hi)| !bound_has(lo, mark) && !bound_has(hi, mark));
                    if let Some(e) = &mut a.every {
                        go(e, mark);
                    }
                    a.each.values_mut().for_each(|x| go(x, mark));
                    a.dyns.values_mut().for_each(|x| go(x, mark));
                }
                W::Rec(m) => m.values_mut().for_each(|x| go(x, mark)),
                W::Uni { cases, .. } => cases.values_mut().for_each(|ps| ps.iter_mut().for_each(|x| go(x, mark))),
                _ => {}
            }
        }
        fn bound_has(b: &Bound, mark: &str) -> bool {
            matches!(b, Bound::Dyn(k) if k.contains(mark))
        }
        for w in st.w.values_mut() {
            go(w, &mark);
        }
    }

    fn ev_many(&mut self, items: Vec<(Ep, Ctx)>, st: St) -> Ev {
        let mut ok = st;
        let mut mf: Option<St> = None;
        let mut tf: Option<St> = None;
        for (e, ctx) in &items {
            let r = self.ev(e, ok, *ctx);
            ok = r.ok;
            mf = meet_opt(mf.take(), r.mf);
            tf = meet_opt(tf.take(), r.tf);
        }
        Ev { ok, mf, tf }
    }

    fn ev(&mut self, e: &Ep, st: St, ctx: Ctx) -> Ev {
        // a place of a tracked root: the index expressions are reads, the place is the demand
        if let Some(place) = self.parse_place(&st, e) {
            if self.tracked.contains(&place.root) {
                let reads: Vec<(Ep, Ctx)> = place.reads.iter().map(|x| (x.clone(), Ctx::Value)).collect();
                let mut r = self.ev_many(reads, st.clone());
                if !matches!(ctx, Ctx::Out | Ctx::None) {
                    self.demand(&mut r.ok, &place, e.l);
                }
                return Ev { ok: r.ok, mf: r.mf, tf: r.tf };
            }
        }
        let plain_st = |ok: St| Ev { ok, mf: None, tf: None };
        match &e.k {
            K::Uninit | K::Lit(..) | K::Dot(_) | K::Id(_) => plain_st(st),
            K::Fun(_) => {
                let info = self.s.i(e).clone();
                let mut st = st;
                self.demand_captured(&info, &mut st, e.l);
                plain_st(st)
            }
            K::Un(o, a) => {
                let c = match &**o {
                    "&" => Ctx::Read,
                    "&mut" => Ctx::Mut,
                    "&out" => Ctx::Out,
                    "*" => Ctx::Read,
                    _ => Ctx::Value,
                };
                self.ev(a, st, c)
            }
            K::Bin(op, a, b) => {
                if matches!(&**op, "&&" | "||" | "==>") {
                    let ra = self.ev(a, st, Ctx::Value);
                    let ok_a = ra.ok.clone();
                    let rb = self.ev(b, ok_a.clone(), Ctx::Value);
                    Ev { ok: meet_st(&ok_a, &rb.ok), mf: meet_opt(ra.mf, rb.mf), tf: meet_opt(ra.tf, rb.tf) }
                } else {
                    self.ev_many(vec![(a.clone(), Ctx::Value), (b.clone(), Ctx::Value)], st)
                }
            }
            K::Call(f, a) => self.ev_call(e, f, a, st),
            K::Try(a) => {
                let r = self.ev(a, st, Ctx::Value);
                Ev { ok: r.ok, mf: None, tf: meet_opt(r.tf, r.mf) }
            }
            K::OrElse(a, b) => {
                let ra = self.ev(a, st, Ctx::Value);
                match &ra.mf {
                    Some(f) => {
                        let rb = self.ev(b, f.clone(), Ctx::Value);
                        Ev { ok: meet_st(&ra.ok, &rb.ok), mf: rb.mf, tf: meet_opt(ra.tf, rb.tf) }
                    }
                    None => ra,
                }
            }
            _ => {
                let items: Vec<(Ep, Ctx)> = e.parts().into_iter().map(|x| (x.clone(), Ctx::Value)).collect();
                self.ev_many(items, st)
            }
        }
    }

    fn ev_call(&mut self, e: &Ep, cf: &Ep, ca2: &Args, st: St) -> Ev {
        let info = self.s.i(e).clone();
        let mut st = st;
        self.demand_captured(&info, &mut st, e.l);
        if let Some(name) = cf.id() {
            if matches!(&*name, "written" | "old" | "given" | "given_empty" | "elements" | "distinct") {
                return Ev { ok: st, mf: None, tf: None };
            }
        }
        // a constructor or a case: its parts are values
        if info.ctor.is_some() || matches!(cf.k, K::Dot(_)) {
            let items: Vec<(Ep, Ctx)> = ca2.iter().map(|x| (x.1.clone(), Ctx::Value)).collect();
            return self.ev_many(items, st);
        }
        let Some(g) = info.func else {
            // an unresolved call: the receiver for reading, the arguments as written
            let mut items: Vec<(Ep, Ctx)> = vec![];
            if let K::Fld(a, m) = &cf.k {
                let ctx = if matches!(&**m, "len" | "count" | "length") { Ctx::None } else { Ctx::Read };
                items.push((a.clone(), ctx));
            } else if !matches!(cf.k, K::Id(_) | K::Fld(..)) {
                items.push((cf.clone(), Ctx::Value));
            }
            for (_, a) in ca2 {
                items.push((a.clone(), arg_ctx(a)));
            }
            return self.ev_many(items, st);
        };
        let sig = self.s.signature(g).clone();
        let d = self.s.d(g);
        let mut argmap: BTreeMap<Name, Ep> = BTreeMap::new();
        let mut outs: Vec<(Place, Name)> = vec![];
        let mut muts: Vec<(Place, Name)> = vec![];
        let mut writes_recv: Option<Place> = None;
        let receiver = info.receiver.clone();
        let skip_self = receiver.is_some() && sig.params.first().is_some_and(|p| p.0 == "self");
        let params: &[(Name, T)] = if skip_self { &sig.params[1..] } else { &sig.params[..] };
        let mut items_head: Vec<(Ep, Ctx)> = vec![];
        if let Some(recv) = &receiver {
            let is_slice_fill = (&*d.name == "copy_from" || &*d.name == "fill") && matches!(d.owner.as_deref(), Some("slice"));
            let mode = sig.params.first().and_then(|p| p.1.mode());
            if is_slice_fill {
                if let Some(place) = self.parse_place(&st, recv) {
                    writes_recv = Some(place.clone());
                    for r in &place.reads {
                        items_head.push((r.clone(), Ctx::Value));
                    }
                } else {
                    items_head.push((recv.clone(), Ctx::None));
                }
            } else {
                let ctx = match mode.as_deref() {
                    Some("mut") => Ctx::Mut,
                    Some("out") => Ctx::Out,
                    Some("") => Ctx::Read,
                    _ => Ctx::Value,
                };
                items_head.push((recv.clone(), ctx));
                if mode.as_deref() == Some("out") {
                    if let Some(place) = self.parse_place(&st, recv) {
                        outs.push((place, sig.params[0].0));
                    }
                } else if mode.as_deref() == Some("mut") {
                    if let Some(place) = self.parse_place(&st, recv) {
                        muts.push((place, sig.params[0].0));
                    }
                }
            }
            if let Some(p0) = sig.params.first() {
                argmap.insert(p0.0, recv.clone());
            }
        }
        let mut items: Vec<(Ep, Ctx)> = items_head;
        for (i, (n, a)) in ca2.iter().enumerate() {
            let param = n
                .and_then(|n| params.iter().find(|p| &*&*p.0 == &*n))
                .or_else(|| params.get(i));
            let (mode, pname) = match param {
                Some((pn, pt)) => (pt.mode(), Some(*pn)),
                None => (None, None),
            };
            if let Some(pn) = pname {
                argmap.insert(pn, a.clone());
            }
            let ctx = match mode.as_deref() {
                Some("out") => Ctx::Out,
                Some("mut") => Ctx::Mut,
                Some("") => Ctx::Read,
                _ => arg_ctx(a),
            };
            items.push((a.clone(), ctx));
            match mode.as_deref() {
                Some("out") => {
                    let target = match &a.k {
                        K::Un(_, p) => Some(p.clone()),
                        _ => Some(a.clone()),
                    };
                    if let (Some(pn), Some(t)) = (pname, target) {
                        if let Some(place) = self.parse_place(&st, &t) {
                            outs.push((place, pn));
                        }
                    }
                }
                Some("mut") => {
                    let target = match &a.k {
                        K::Un(_, p) => Some(p.clone()),
                        _ => Some(a.clone()),
                    };
                    if let (Some(pn), Some(t)) = (pname, target) {
                        if let Some(place) = self.parse_place(&st, &t) {
                            muts.push((place, pn));
                        }
                    }
                }
                _ => {}
            }
        }
        let r = self.ev_many(items, st);
        let mut ok = r.ok.clone();
        // failure leaves an `&out` place unwritten, unless its `ensures else` says a prefix
        let mf = if !sig.error.is_nil() {
            let mut cand = r.ok.clone();
            for (place, pn) in &outs {
                let b = self.caller_bound(g, pn, &argmap, true);
                self.apply_bound(&mut cand, place, &b, true);
            }
            meet_opt(r.mf.clone(), Some(cand))
        } else {
            r.mf.clone()
        };
        if let Some(place) = &writes_recv {
            self.put_at(&mut ok, place, W::All);
        }
        for (place, pn) in &outs {
            let b = self.caller_bound(g, pn, &argmap, false);
            self.apply_bound(&mut ok, place, &b, false);
        }
        for (place, pn) in &muts {
            let clauses = self.clauses_of(g, "ensures");
            let (rhs, other) = written_bounds(&clauses, pn);
            if !rhs.is_empty() || other {
                let b = self.caller_bound(g, pn, &argmap, false);
                self.apply_bound(&mut ok, place, &b, false);
            }
        }
        // A place lent for writing may have any number afterwards.
        for (place, _) in outs.iter().chain(muts.iter()) {
            ok.vals.remove(&place.root);
        }
        let mf = mf.map(|mut f| {
            for (place, _) in &outs {
                f.vals.remove(&place.root);
            }
            f
        });
        Ev { ok, mf, tf: r.tf }
    }

    fn apply_bound(&mut self, st: &mut St, place: &Place, b: &WBound, failing: bool) {
        if !self.tracked.contains(&place.root) {
            return;
        }
        let _ = failing;
        if matches!(b, WBound::Empty) {
            // After a failing return the memory counts as unwritten (10.1): the
            // front `vc` follows from nothing on is gone with the promise.
            st.tracked.remove(&place.root);
        }
        // a whole place, or a whole range of it, is written whole
        if matches!(b, WBound::Whole) {
            self.put_at(st, place, W::All);
            return;
        }
        if let Some(Step::R(lo, hi)) = place.steps.last() {
            // a written prefix of a range that was itself given: written whole where the
            // promised prefix reaches the end of the range that was given, else nothing
            let _ = (lo, hi);
            self.put_at(st, place, W::None);
            return;
        }
        let value = match b {
            WBound::Whole => W::All,
            WBound::Lit(k) => arr_with_prefix(Bound::Lit(*k), false),
            WBound::Dyn(kk) => arr_with_prefix(Bound::Dyn(kk.clone()), false),
            WBound::Vc => arr_with_prefix(Bound::Vc, true),
            WBound::Empty => W::None,
        };
        self.put_at(st, place, value);
    }

    fn exits(&mut self, st: Option<St>, from: usize, failing: bool) -> Option<St> {
        let Some(mut cur) = st else { return None };
        let all: Vec<(Body, bool)> = self.defers[from..].to_vec();
        self.in_defer += 1;
        for (b, on_error) in all.iter().rev() {
            if *on_error && !failing {
                continue;
            }
            match self.block(b, cur) {
                Some(s) => cur = s,
                None => {
                    self.in_defer -= 1;
                    return None;
                }
            }
        }
        self.in_defer -= 1;
        Some(cur)
    }

    /// A failure that no `else` here takes leaves the function: the defers run on it.
    fn fail_exit(&mut self, st: St) {
        if self.in_defer == 0 {
            let _ = self.exits(Some(st), 0, true);
        }
    }

    fn block(&mut self, b: &Body, st: St) -> Option<St> {
        let base = self.defers.len();
        let mut cur = Some(st);
        for y in b {
            let Some(s) = cur.take() else { break };
            cur = self.statement(y, s);
        }
        if let Some(s) = cur {
            cur = self.exits(Some(s), base, false);
        }
        self.defers.truncate(base);
        cur
    }

    /// The states on which a statement's value stands: its own way, and the way behind
    /// its `else`. A failure none of them takes leaves through `tf`/`mf` handling by the caller.
    fn end_states(&mut self, ev: &Ev, end: &End) -> (St, Option<St>) {
        let fail = meet_opt(ev.mf.clone(), ev.tf.clone());
        match end {
            End::None => (ev.ok.clone(), None),
            End::Val(e) => {
                let Some(f) = &fail else { return (ev.ok.clone(), None) };
                let r = self.ev(e, f.clone(), Ctx::Value);
                if let Some(x) = meet_opt(r.mf.clone(), r.tf.clone()) {
                    self.fail_exit(x);
                }
                (ev.ok.clone(), Some(r.ok))
            }
            End::Block(n, b) | End::Arm(n, b) => {
                let Some(f) = &fail else { return (ev.ok.clone(), None) };
                let mut fs = f.clone();
                if let Some(n) = n {
                    fs.w.remove(n);
                }
                let out = self.block(b, fs);
                (ev.ok.clone(), out)
            }
        }
    }

    fn statement(&mut self, y: &S, st: St) -> Option<St> {
        match &y.k {
            Sk::Defer { b, on_error } => {
                self.defers.push((b.clone(), *on_error));
                Some(st)
            }
            Sk::Block(b) => self.block(b, st),
            Sk::If { c, a, e, .. } => {
                let r = self.ev(c, st.clone(), Ctx::Value);
                if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                    self.fail_exit(f);
                }
                let t = self.block(a, r.ok.clone());
                let el = match e {
                    Some(el) => self.block(el, r.ok.clone()),
                    None => Some(r.ok),
                };
                meet_opt(t, el)
            }
            Sk::Match { e, arms, .. } => self.matching(e, arms, st),
            Sk::With { guards, b, e, .. } => {
                let before = st.clone();
                let items: Vec<(Ep, Ctx)> = guards.iter().map(|g| (g.1.clone(), Ctx::Value)).collect();
                let r = self.ev_many(items, st);
                if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                    self.fail_exit(f);
                }
                let mut inside = r.ok;
                for (n, g) in guards {
                    if let Some(n) = n {
                        self.types.insert(*n, self.s.i(g).ty.clone());
                        inside.w.remove(n);
                        inside.alias.remove(n);
                        inside.tracked.remove(n);
                        inside.vals.remove(n);
                    }
                }
                let body = self.block(b, inside);
                match e {
                    Some(el) => meet_opt(body, self.block(el, before)),
                    None => body,
                }
            }
            Sk::Repeated { b, e, .. } => {
                let inside = self.block(b, st.clone());
                match e {
                    Some((_, el)) => meet_opt(inside, self.block(el, st)),
                    None => inside,
                }
            }
            Sk::Loop(l) => self.looped(l, st),
            Sk::Jump { word, .. } => {
                let from = if self.in_defer == 0 { self.loop_defers.last().copied().unwrap_or(0) } else { self.defers.len() };
                let s = self.exits(Some(st), from, false);
                if let Some(top) = self.loops.last_mut() {
                    let to = if &**word == "break" { &mut top.0 } else { &mut top.1 };
                    *to = meet_opt(to.take(), s);
                }
                None
            }
            Sk::Return { v, end, err, parts } => {
                if let Some(er) = err {
                    let r = self.ev(er, st, Ctx::Value);
                    if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                        self.fail_exit(f);
                        return None;
                    }
                    let _ = self.exits(Some(r.ok), 0, true);
                    return None;
                }
                let mut items: Vec<(Ep, Ctx)> = vec![];
                if let Some(v) = v {
                    items.push((v.clone(), Ctx::Value));
                }
                if let Some(ps) = parts {
                    for (_, x) in ps {
                        items.push((x.clone(), Ctx::Value));
                    }
                }
                let r = self.ev_many(items, st);
                let (succ, handled) = self.end_states(&r, end);
                let mut states = vec![succ];
                if let Some(h) = handled {
                    states.push(h);
                }
                if end.is_none() {
                    if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                        self.fail_exit(f);
                    }
                }
                for s in states {
                    let after = if self.in_defer == 0 { self.exits(Some(s), 0, false) } else { Some(s) };
                    if let Some(after) = after {
                        self.complete(&after);
                    }
                }
                None
            }
            Sk::Assert(e) => {
                let r = self.ev(e, st, Ctx::Value);
                if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                    self.fail_exit(f);
                }
                Some(r.ok)
            }
            Sk::Let { b, v, end, .. } => {
                let Some(v) = v else {
                    let mut st = st;
                    self.bind_none(b, &mut st);
                    return Some(self.after_end(st, end, None));
                };
                let r = self.ev(v, st, Ctx::Value);
                let value = self.subst(v, &r.ok);
                let (succ, handled) = self.end_states(&r, end);
                let mut succ = succ;
                self.bind_value(b, &value, v, &mut succ);
                if end.is_none() {
                    if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                        self.fail_exit(f);
                    }
                    return Some(succ);
                }
                meet_opt(Some(succ), handled)
            }
            Sk::Assign { p, op, v, end } => {
                let compound = !op.trim_end_matches('!').starts_with('=');
                let place = self.parse_place(&st, p);
                let mut head: Vec<(Ep, Ctx)> = vec![];
                if compound {
                    if let Some(pl) = &place {
                        head.push((p.clone(), Ctx::Value));
                        let _ = pl;
                    }
                } else if let Some(pl) = &place {
                    for rd in &pl.reads {
                        head.push((rd.clone(), Ctx::Value));
                    }
                }
                let rh = self.ev_many(head, st);
                let rv = self.ev(v, rh.ok.clone(), Ctx::Value);
                let ev = Ev { ok: rv.ok.clone(), mf: meet_opt(rh.mf, rv.mf.clone()), tf: meet_opt(rh.tf, rv.tf.clone()) };
                let value = if compound { W::All } else { self.subst(v, &ev.ok) };
                let (succ, handled) = self.end_states(&ev, end);
                let mut succ = succ;
                if let Some(pl) = &place {
                    self.put_at(&mut succ, pl, value.clone());
                    if matches!(v.k, K::Uninit) {
                        succ.tracked.insert(pl.root);
                    } else if pl.steps.is_empty() {
                        succ.tracked.remove(&pl.root);
                    }
                    note_val(&mut succ, pl, op, v);
                }
                let mut handled = handled;
                if let Some(h) = &mut handled {
                    if matches!(end, End::Val(_)) {
                        if let Some(pl) = &place {
                            self.put_at(h, pl, value.clone());
                            if matches!(v.k, K::Uninit) {
                                h.tracked.insert(pl.root);
                            } else if pl.steps.is_empty() {
                                h.tracked.remove(&pl.root);
                            }
                            note_val(h, pl, op, v);
                        }
                    }
                }
                if end.is_none() {
                    if let Some(f) = meet_opt(ev.mf.clone(), ev.tf.clone()) {
                        self.fail_exit(f);
                    }
                    return Some(succ);
                }
                meet_opt(Some(succ), handled)
            }
            Sk::Expr { e, end } => {
                let r = self.ev(e, st, Ctx::Value);
                let (succ, handled) = self.end_states(&r, end);
                if end.is_none() {
                    if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
                        self.fail_exit(f);
                    }
                    if self.s.i(e).ty.is_never() {
                        return handled;
                    }
                    return Some(succ);
                }
                meet_opt(Some(succ), handled)
            }
        }
    }

    fn after_end(&mut self, st: St, end: &End, _x: Option<()>) -> St {
        match end {
            End::None | End::Val(_) => st,
            End::Block(_, b) | End::Arm(_, b) => {
                // a value-less let with an `else` stands behind a choice the parser made;
                // the state behind it is the handler's, met with this one
                let h = self.block(b, st.clone());
                meet_opt(Some(st.clone()), h).unwrap_or(st)
            }
        }
    }

    fn bind_none(&mut self, b: &Bind, st: &mut St) {
        match b {
            Bind::Name { n, .. } => {
                self.scrub(st, n);
                if self.tracked.contains(n) {
                    st.w.insert(*n, W::None);
                    st.tracked.insert(*n);
                }
                st.vals.remove(n);
                st.alias.remove(n);
            }
            Bind::Parts(ps) => ps.iter().for_each(|p| self.bind_none(&p.1, st)),
            Bind::Skip => {}
        }
    }

    fn bind_value(&mut self, b: &Bind, value: &W, e: &Ep, st: &mut St) {
        match b {
            Bind::Name { n, .. } => {
                self.scrub(st, n);
                self.types.insert(*n, self.s.i(e).ty.clone());
                // a borrow in a local reaches its place
                let borrowed = match &e.k {
                    K::Un(o, a) if matches!(&**o, "&" | "&mut" | "&out") => self.parse_place(st, a),
                    K::Id(m) => st.alias.get(m).map(|(r, s)| Place { root: *r, steps: s.clone(), src: e.clone(), reads: vec![] }),
                    _ => None,
                };
                if let Some(p) = borrowed {
                    if matches!(&e.k, K::Un(o, _) if &**o == "&out") {
                        st.alias.insert(*n, (p.root, p.steps));
                    } else {
                        st.alias.insert(*n, (p.root, p.steps));
                    }
                    st.w.remove(n);
                    st.tracked.remove(n);
                    st.vals.remove(n);
                    return;
                }
                st.alias.remove(n);
                st.vals.remove(n);
                if let Some(v) = literal_value(e) {
                    st.vals.insert(*n, v);
                }
                if matches!(e.k, K::Uninit) {
                    st.tracked.insert(*n);
                } else {
                    st.tracked.remove(n);
                }
                if self.tracked.contains(n) {
                    st.w.insert(*n, value.clone());
                } else if !matches!(value, W::All) {
                    st.w.insert(*n, value.clone());
                }
            }
            Bind::Parts(ps) => {
                let ty = self.s.i(e).ty.clone();
                for (fname, sub) in ps {
                    let sub_w = match (value, fname) {
                        (W::All, _) => W::All,
                        (W::Rec(m), Some(fname)) => m.get(fname).cloned().unwrap_or(W::None),
                        (W::Rec(m), None) => sub_part(m, sub),
                        _ => W::All,
                    };
                    let ft = fname.as_ref().and_then(|f| self.field_ty(&Some(ty.clone()), f));
                    let _ = ft;
                    match sub {
                        Bind::Name { n, .. } => {
                            self.scrub(st, n);
                            if self.tracked.contains(n) || !matches!(sub_w, W::All) {
                                st.w.insert(*n, sub_w);
                            }
                            st.alias.remove(n);
                            st.tracked.remove(n);
                            st.vals.remove(n);
                        }
                        other => self.bind_value(other, &sub_w, e, st),
                    }
                }
            }
            Bind::Skip => {}
        }
    }

    fn matching(&mut self, e: &Ep, arms: &[crate::base::ast::Arm], st: St) -> Option<St> {
        let tracked_place = self.parse_place(&st, e).filter(|p| self.tracked.contains(&p.root));
        let all_case = arms.iter().flat_map(|a| &a.pats).all(|p| matches!(p, Pat::Case(..) | Pat::Skip));
        let r = if tracked_place.is_some() && all_case {
            self.ev(e, st.clone(), Ctx::None)
        } else {
            self.ev(e, st.clone(), Ctx::Value)
        };
        if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
            self.fail_exit(f);
        }
        let mut out: Option<St> = None;
        for arm in arms {
            let mut a = r.ok.clone();
            if let Some(place) = &tracked_place {
                if all_case {
                    for p in &arm.pats {
                        self.demand_arm(&mut a, place, p, e.l);
                        self.bind_arm(&mut a, place, p);
                    }
                }
            }
            let got = self.block(&arm.b, a);
            out = meet_opt(out, got);
        }
        out
    }

    fn demand_arm(&mut self, st: &mut St, place: &Place, pat: &Pat, line: usize) {
        let Pat::Case(case, parts) = pat else { return };
        // the tag, and the parts this arm binds; a part no arm here binds is not read
        let ty = self.types.get(&place.root).cloned().map(|t| plain(&t));
        let w = st.w.get(&place.root).cloned().unwrap_or(W::All);
        let tag_ok = match &w {
            W::All => true,
            W::Uni { tag, .. } => *tag,
            _ => self.demands(&w, &ty, &place.steps, true),
        };
        if !tag_ok {
            self.found.insert((line, place.root));
        }
        let parts = parts.clone().unwrap_or_default();
        let fields = self.case_fields(&ty, case);
        for (j, (_, bd)) in parts.iter().enumerate() {
            if matches!(bd, Bind::Skip) {
                continue;
            }
            let idx = part_index(&fields, bd, j);
            let mut p2 = place.steps.clone();
            p2.push(Step::U((*case).clone(), idx));
            let sub = Place { root: place.root, steps: p2, src: place.src.clone(), reads: vec![] };
            let subw = self.sub_w(&w, &ty, &sub.steps);
            if !tag_ok || !self.fully(&subw, &None) {
                if tag_ok {
                    self.found.insert((line, place.root));
                }
                self.put_at(st, &sub, W::All);
            }
        }
    }

    fn bind_arm(&mut self, st: &mut St, place: &Place, pat: &Pat) {
        let Pat::Case(case, parts) = pat else { return };
        let Some(parts) = parts else { return };
        let w = st.w.get(&place.root).cloned().unwrap_or(W::All);
        let ty = self.types.get(&place.root).cloned().map(|t| plain(&t));
        let fields = self.case_fields(&ty, case);
        for (j, (_, bd)) in parts.iter().enumerate() {
            let idx = part_index(&fields, bd, j);
            let mut p2 = place.steps.clone();
            p2.push(Step::U((*case).clone(), idx));
            let subw = self.sub_w(&w, &ty, &p2);
            match bd {
                Bind::Name { n, .. } => {
                    if self.tracked.contains(n) || !matches!(subw, W::All) {
                        st.w.insert(*n, subw);
                    }
                    st.alias.remove(n);
                    st.tracked.remove(n);
                    st.vals.remove(n);
                }
                Bind::Parts(ps) => {
                    for (_, s2) in ps {
                        if let Bind::Name { n, .. } = s2 {
                            st.w.remove(n);
                            st.tracked.remove(n);
                            st.vals.remove(n);
                        }
                    }
                }
                Bind::Skip => {}
            }
        }
    }

    fn case_fields(&mut self, ty: &Option<T>, case: &Name) -> Vec<Name> {
        let Some(t) = ty.as_ref().map(plain) else { return vec![] };
        let Some(d) = t.decl() else { return vec![] };
        if &*self.s.d(d).kind != "union" {
            return vec![];
        }
        self.s.cases(d).into_iter().find(|x| x.0 == *case).map(|x| x.1.iter().map(|f| f.0.clone()).collect()).unwrap_or_default()
    }

    fn looped(&mut self, l: &Loop, st: St) -> Option<St> {
        let entry = st.clone();
        let mut head_items: Vec<(Ep, Ctx)> = vec![];
        if let Some(src) = &l.src {
            head_items.push((src.clone(), Ctx::Value));
        }
        if let Some(c) = &l.c {
            head_items.push((c.clone(), Ctx::Value));
        }
        for cl in &l.clauses {
            head_items.push((cl.1.clone(), Ctx::Value));
        }
        let r = self.ev_many(head_items, st.clone());
        if let Some(f) = meet_opt(r.mf.clone(), r.tf.clone()) {
            self.fail_exit(f);
        }
        let head_vals = r.ok.vals.clone();
        let mut cur = r.ok;
        if let (Some(b), Some(src)) = (&l.v, &l.src) {
            self.bind_value(b, &W::All, src, &mut cur);
        }
        self.loops.push((None, None));
        self.loop_defers.push(self.defers.len());
        let mut bodyend: Option<St> = None;
        for _ in 0..2 {
            let inside_items: Vec<(Ep, Ctx)> = match &l.c {
                Some(c) => vec![(c.clone(), Ctx::Value)],
                None => vec![],
            };
            let inside = self.ev_many(inside_items, cur.clone());
            if let Some(f) = meet_opt(inside.mf.clone(), inside.tf.clone()) {
                self.fail_exit(f);
            }
            bodyend = self.block(&l.b, inside.ok);
            let cont = self.loops.last().and_then(|x| x.1.clone());
            cur = meet_opt(Some(entry.clone()), meet_opt(bodyend.clone(), cont)).unwrap_or(entry.clone());
        }
        self.loop_defers.pop();
        let (broken, _cont) = self.loops.pop().unwrap();
        // a `for` over a literal range that is not empty runs, and a `while` whose
        // counter stands below its bound at the head runs: behind it stands the end
        // of a pass, not the entry; a break behind it still meets what the loop wrote
        let guaranteed = loop_guaranteed(l) || while_runs(l, &head_vals);
        let mut exhaust = if l.kind == "loop" && broken.is_none() && !l.clauses.iter().any(|c| c.0 == "bounded") {
            None
        } else if guaranteed && broken.is_none() {
            meet_opt(bodyend.clone(), _cont)
        } else {
            meet_opt(Some(entry.clone()), meet_opt(bodyend.clone(), _cont))
        };
        if let Some(e) = &mut exhaust {
            self.loop_fixup(l, e, broken.is_none());
        }
        if let Some(el) = &l.e {
            let base = exhaust.clone().unwrap_or_else(|| entry.clone());
            let other = self.block(el, base);
            exhaust = if l.c.is_some() { meet_opt(exhaust, other) } else { other };
        }
        meet_opt(exhaust, broken)
    }

    /// What a loop that runs to its end writes: a whole run over a range writes its range,
    /// where the body writes by the loop's own index on every way.
    fn loop_fixup(&mut self, l: &Loop, st: &mut St, no_break: bool) {
        if !no_break {
            return;
        }
        let Some(src) = &l.src else { return };
        let K::Rng(o, lo, hi) = &src.k else { return };
        let loopvars: BTreeSet<Name> = [l.n.clone(), match &l.v {
            Some(Bind::Name { n, .. }) => Some(*n),
            _ => None,
        }]
        .into_iter()
        .flatten()
        .collect();
        let hib = if **o == *"..<" { bound_of(hi) } else { inc_bound(hi) };
        let lob = bound_of(lo);
        for root in scan_loop_writes(&l.b, &loopvars) {
            if !self.tracked.contains(&root) {
                continue;
            }
            let ty = self.types.get(&root).cloned().map(|t| plain(&t));
            let cur = st.w.get(&root).cloned().unwrap_or(W::All);
            let mut next = self.write_at(&cur, &ty, &[Step::R(lob.clone(), hib.clone())], W::All);
            let (ll, lh) = (literal_value(lo), literal_value(hi).map(|h| if **o == *"..<" { h } else { h + 1 }));
            if let (Some(ll), Some(lh)) = (ll, lh) {
                if ll >= 0 && lh >= ll && lh - ll <= 64 {
                    for i in ll as usize..lh as usize {
                        next = self.write_at(&next, &ty, &[Step::I(i)], W::All);
                    }
                }
            }
            st.w.insert(root, next);
        }
    }
}

/// Does a `for` over a literal range certainly run once?
fn loop_guaranteed(l: &Loop) -> bool {
    let Some(src) = &l.src else { return false };
    let K::Rng(o, lo, hi) = &src.k else { return false };
    match (literal_value(lo), literal_value(hi)) {
        (Some(a), Some(b)) => a < b + i128::from(**o != *"..<"),
        _ => false,
    }
}

/// Does a `while` on a number known at the head certainly run once?
fn while_runs(l: &Loop, vals: &BTreeMap<Name, i128>) -> bool {
    let Some(c) = &l.c else { return false };
    let mut c = c;
    while let K::Gen(a, _) | K::Try(a) = &c.k {
        c = a;
    }
    let K::Bin(op, a, b) = &c.k else { return false };
    let (name, bound, flip) = match (&a.k, &b.k) {
        (K::Id(n), _) => (Some(n), literal_value(b), false),
        (_, K::Id(n)) => (Some(n), literal_value(a), true),
        _ => (None, None, false),
    };
    let (Some(n), Some(bound)) = (name, bound) else { return false };
    let Some(v) = vals.get(n).copied() else { return false };
    match (&**op, flip) {
        ("<", false) | (">", true) => v < bound,
        ("<=", false) | (">=", true) => v <= bound,
        ("!=", false) => v != bound,
        _ => false,
    }
}

/// The literal number a place got in an assignment, where the place is the root itself.
fn note_val(st: &mut St, place: &Place, op: &str, v: &Ep) {
    if !place.steps.is_empty() {
        return;
    }
    let root = place.root;
    if op.trim_end_matches('!') == "+=" {
        match (st.vals.get(&root).copied(), literal_value(v)) {
            (Some(old), Some(d)) => {
                st.vals.insert(root, old + d);
            }
            _ => {
                st.vals.remove(&root);
            }
        }
    } else if op.trim_end_matches('!') == "=" {
        match literal_value(v) {
            Some(x) => {
                st.vals.insert(root, x);
            }
            None => {
                st.vals.remove(&root);
            }
        }
    } else {
        st.vals.remove(&root);
    }
}

fn sub_part(m: &BTreeMap<Name, W>, bd: &Bind) -> W {
    let _ = (m, bd);
    W::All
}

fn inc_bound(e: &Ep) -> Bound {
    if let Some(v) = literal_value(e) {
        if v >= 0 {
            return Bound::Lit(v as usize + 1);
        }
    }
    Bound::Dyn(format!("{}+incl", key(e)))
}

fn arg_ctx(a: &Ep) -> Ctx {
    match &a.k {
        K::Un(o, _) => match &**o {
            "&" => Ctx::Read,
            "&mut" => Ctx::Mut,
            "&out" => Ctx::Out,
            _ => Ctx::Value,
        },
        _ => Ctx::Value,
    }
}

fn key_subst(e: &Ep, args: &BTreeMap<Name, Ep>) -> String {
    match &e.k {
        K::Id(n) => match args.get(n) {
            Some(a) => format!("({})", key(a)),
            None => key(e),
        },
        _ => {
            let mut s = String::new();
            // rebuild from parts with substitution at identifiers
            let mut stack = vec![e.clone()];
            let _ = &mut stack;
            s.push_str(&key_with(e, args));
            s
        }
    }
}

fn key_with(e: &Ep, args: &BTreeMap<Name, Ep>) -> String {
    match &e.k {
        K::Id(n) => match args.get(n) {
            Some(a) => format!("({})", key(a)),
            None => key(e),
        },
        K::Fld(a, f) => format!("{}.{}", key_with(a, args), f),
        K::Bin(o, a, b) => format!("({} {o} {})", key_with(a, args), key_with(b, args)),
        K::Call(f, a) => format!("{}({})", key_with(f, args), a.iter().map(|x| key_with(&x.1, args)).collect::<Vec<_>>().join(",")),
        K::Un(o, a) => format!("{o}{}", key_with(a, args)),
        K::Idx(a, x) => format!("{}[{}]", key_with(a, args), key_with(x, args)),
        K::As(a, _) | K::Try(a) => key_with(a, args),
        _ => key(e),
    }
}

fn part_index(fields: &[Name], bd: &Bind, j: usize) -> usize {
    if let Bind::Name { n, .. } = bd {
        if let Some(i) = fields.iter().position(|f| f == n) {
            return i;
        }
    }
    j
}

fn arr_with_prefix(p: Bound, vc: bool) -> W {
    let mut a = ArrW::blank();
    a.prefix = Some(p);
    a.vc = vc;
    W::Arr(Box::new(a))
}

fn arr_range_covered(a: &ArrW, lo: &Bound, hi: &Bound) -> bool {
    if lo == hi {
        return true;
    }
    if *hi == Bound::Lit(0) {
        return true;
    }
    if a.vc {
        return true;
    }
    if let Some(e) = &a.every {
        if **e == W::All {
            return true;
        }
    }
    if let (Bound::Lit(l), Bound::Lit(h)) = (lo, hi) {
        if h.saturating_sub(*l) <= 4096 {
            return (*l..*h).all(|i| a.at_lit(i) == W::All);
        }
        if let Some(Bound::Lit(p)) = a.prefix {
            if *h <= p && (*l..*h).all(|i| a.at_lit(i) == W::All) {
                return true;
            }
        }
        return false;
    }
    if let Some(p) = &a.prefix {
        let plo = Bound::Lit(0);
        if bound_le(&plo, lo) && bound_le(lo, &plo) && bound_le(hi, p) {
            return true;
        }
    }
    // a chain of written ranges, bound to bound
    let mut cur = lo.clone();
    for _ in 0..a.ranges.len() + 1 {
        if bound_le(hi, &cur) {
            return true;
        }
        match a.ranges.iter().find(|r| r.0 == cur) {
            Some(r) => cur = r.1.clone(),
            None => return bound_le(hi, &cur),
        }
    }
    false
}

fn arr_fully(a: &ArrW, len: Option<usize>) -> bool {
    let each_all = a.each.values().all(|w| *w == W::All);
    if !each_all && a.every.as_ref().map_or(true, |e| **e != W::All) {
        // an override can still be unwritten under a whole prefix
        if a.each.values().any(|w| *w != W::All) {
            // fall through to the checks below, which look at the overrides
        } else if !a.each.values().all(|w| *w == W::All) {
            return false;
        }
    }
    let overrides_ok = a.each.values().all(|w| *w == W::All);
    let every_all = a.every.as_ref().is_some_and(|e| **e == W::All);
    if every_all && overrides_ok {
        return true;
    }
    // a chain of ranges bound to bound, from the front to the end, covers the whole
    // array also where its length is not a number the text knows (a slice parameter)
    if overrides_ok {
        let mut cur = Bound::Lit(0);
        for _ in 0..a.ranges.len() + 1 {
            if cur == Bound::End {
                return true;
            }
            if let Some(p) = &a.prefix {
                if bound_le(&cur, p) && *p == Bound::End {
                    return true;
                }
            }
            match a.ranges.iter().find(|r| r.0 == cur) {
                Some(r) => cur = r.1.clone(),
                None => break,
            }
        }
        if matches!(&a.prefix, Some(Bound::End)) {
            return true;
        }
    }
    let Some(len) = len else {
        return every_all && overrides_ok;
    };
    if !overrides_ok {
        return false;
    }
    match &a.prefix {
        Some(Bound::Lit(k)) if *k >= len => true,
        Some(Bound::End) => true,
        _ => {
            // a chain of ranges to the end
            let mut cur = Bound::Lit(0);
            for _ in 0..a.ranges.len() + 1 {
                if cur == Bound::End || matches!(&cur, Bound::Lit(k) if *k >= len) {
                    return true;
                }
                match a.ranges.iter().find(|r| r.0 == cur) {
                    Some(r) => cur = r.1.clone(),
                    None => return false,
                }
            }
            (0..len).all(|i| a.at_lit(i) == W::All)
        }
    }
}

/// Assignments `root[loopvar] = ..` that stand on every way of a loop body.
fn scan_loop_writes(b: &Body, vars: &BTreeSet<Name>) -> Vec<Name> {
    let mut out = vec![];
    fn go(b: &Body, vars: &BTreeSet<Name>, out: &mut Vec<Name>) {
        for s in b {
            match &s.k {
                Sk::Assign { p, .. } => {
                    if let K::Idx(a, x) = &p.k {
                        if let (K::Id(root), K::Id(v)) = (&a.k, &x.k) {
                            if vars.contains(v) && !out.contains(root) {
                                out.push(*root);
                            }
                        }
                    }
                }
                Sk::Block(inner) => go(inner, vars, out),
                _ => {}
            }
        }
    }
    go(b, vars, &mut out);
    out
}

fn _unused(_: Arc<S>, _: &Loop) {
    let _ = name("");
}
