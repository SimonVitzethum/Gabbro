//! One function while it is checked: its variables, what has moved away, what is held.
use super::ty::*;
use super::{Decl, Sem, Uses};
use crate::base::ast::{Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq)]
pub enum Change {
    No,
    Yes,
    /// `let x: T;` takes its value once.
    Once,
    Guard,
}

#[derive(Clone)]
pub struct Var {
    pub t: T,
    pub change: Change,
    pub l: usize,
}

/// How a value is wanted: moved out, only named, or called.
#[derive(Clone, Copy, PartialEq)]
pub enum Place {
    Value,
    Named,
    Called,
}

/// Who handles a failure.
#[derive(Clone, Copy, PartialEq)]
pub enum Fail {
    Nobody,
    /// `(a else b)`
    Default,
    /// `?`
    Up,
    /// `else` behind the statement
    Else,
}

pub type Moved = BTreeSet<Name>;

pub struct LoopState {
    /// Takes its source apart.
    pub linear: bool,
    pub label: Option<Name>,
    pub depth: usize,
    pub breaks: Vec<Moved>,
    pub passes: Vec<Moved>,
    /// The passes run on a pool: the end of the loop waits for them, judged
    /// against what stood held when the loop began.
    pub on_pool: bool,
    pub no_wait: Vec<(Name, String)>,
    pub spinning: Vec<String>,
}

/// Jobs started into one job scope, with what stood held when the scope began:
/// the end of the scope joins them all, so every job is judged against that
/// snapshot, at the end of the block and at every way out of it.
pub struct ScopeJobs {
    pub name: Name,
    pub jobs: Vec<Di>,
    pub held: Vec<Name>,
    pub no_wait: Vec<(Name, String)>,
    pub spinning: Vec<String>,
    /// Locks (and wait texts) a job was already judged on, so one way out does
    /// not report the same join twice.
    pub reported: Vec<Name>,
    pub said: Vec<String>,
}

pub struct Fun<'a> {
    pub c: &'a mut Sem,
    pub i: Di,
    pub d: Arc<Decl>,
    pub m: Mi,
    /// `S.T` for a parameter `S: Walk`, with what the interface asks of its `T`.
    pub associated: Vec<(Name, Vec<Name>)>,
    pub vars: Vec<Vec<(Name, Var)>>,
    pub gs: Vec<Name>,
    pub own: T,
    pub uses: Uses,
    pub fatal: Uses,
    /// Paths that have moved away; `x=none` for a value known to be `.none`. None: no way leads here.
    pub moved: Option<Moved>,
    pub deferred: Moved,
    pub deferred_error: Moved,
    /// Owned arguments of calls that have not begun: until then they are still here.
    pub waiting: Vec<(Option<Name>, T)>,
    pub error_groups: Vec<Moved>,
    pub loops: Vec<LoopState>,
    pub clause: bool,
    /// Entities may stand by name that nobody declared here.
    pub free: bool,
    pub folding: bool,
    pub spinning: Vec<String>,
    pub held: Vec<Name>,
    /// Locks taken while another is held, undecided in this body (see Known).
    pub nesting: Vec<(Name, Name)>,
    /// See `Known::own_locks`.
    pub own_locks: BTreeSet<Name>,
    pub no_event: Vec<Name>,
    /// A name stood before the arguments that are left, `groups:` of `k.indirect`.
    pub named_before: bool,
    /// The locks that the last call of a guard takes.
    pub taken: Vec<Name>,
    pub no_wait: Vec<(Name, String)>,
    pub guards: HashMap<Name, Name>,
    /// The job scopes that stand open, innermost last.
    pub scope_jobs: Vec<ScopeJobs>,
    /// The locks that a borrow of one may be.
    pub behind: HashMap<Name, BTreeSet<Name>>,
    pub scoped: bool,
    /// Inside the arguments of a dispatch or run: a borrow there is taken
    /// by the ticket, not moved by the caller.
    pub borrow_take: bool,
    /// The arguments in brackets of a kernel that is started.
    pub instance: Option<Arc<[crate::base::tree::Np]>>,
    /// Inside `{ }` of a text: no `?` stands there.
    pub hole: bool,
    pub label_fits: bool,
    pub shared_result: bool,
    /// Borrows of memory that is lent, and who has the loan.
    pub seen_by: BTreeMap<Name, Name>,
    /// The places a local was let from (`let p = &self.places[i]` gives
    /// `p ↦ self.places[]`), for the uses of what goes through the local.
    /// A borrow may stand for several places (both arms of a choice, the
    /// element of a loop, a call result through its `from`): every one of
    /// them is an origin, and each must be covered by a stated use.
    pub places: HashMap<Name, std::collections::BTreeSet<Name>>,
    /// The origins of a borrow kept in a field of a local record or tuple
    /// (`box.r` where the record was built with `r: &t.rows[0]`).
    pub field_places: HashMap<Name, HashMap<Name, std::collections::BTreeSet<Name>>>,
    pub line: usize,
    pub called: BTreeSet<Name>,
    /// Linear paths of the by-value parameters (a part of one where the
    /// parameter is a record or tuple of linear parts). At every exit each
    /// must stand in what the exit returns, in a place of the caller, or
    /// still standing for the ordinary end check; where it has gone and
    /// none of these holds, the function ends a right its header does not
    /// say ends, unless it is marked `@ends` (SYNTAX line 287).
    pub linear_params: Vec<Name>,
    /// Roots the caller still reaches: the `&mut` and `&out` parameters.
    pub caller_roots: BTreeSet<Name>,
    /// The linear parameter paths each root holds, now and ever through
    /// every move (the ever set names what a returned value was built of).
    pub kept: HashMap<Name, BTreeSet<Name>>,
    pub ever: HashMap<Name, BTreeSet<Name>>,
}

impl<'a> Fun<'a> {
    pub fn new(c: &'a mut Sem, i: Di) -> Fun<'a> {
        let d = c.d(i);
        let open: Vec<bool> = d.gens.iter().map(|g| !g.1.is_empty() && g.1.iter().all(|b| c.leaves_open(b, d.m))).collect();
        c.linear_gens = d.gens.iter().zip(open).filter(|g| g.1).map(|g| g.0 .0).collect();
        // What an interface writes itself serves for every type that implements it.
        if let Some(i) = d.interface {
            let of = c.d(i);
            if c.leaves_open(of.name, of.m) {
                c.linear_gens.insert("Self");
            }
        }
        let own = if d.kind == "fn" { c.owner_type(&d) } else { T::Nil };
        let mut associated = vec![];
        for (g, bounds) in &d.gens {
            for b in bounds {
                let Some(of) = c.find_kind(d.m, b.split('[').next().unwrap().trim(), "interface") else { continue };
                associated.extend(c.d(of).gens.iter().map(|p| (super::joined(g, p.0), p.1.clone())));
            }
        }
        let sig = c.signature(i);
        let mut linear_params: Vec<Name> = vec![];
        let mut caller_roots: BTreeSet<Name> = BTreeSet::new();
        let mut kept: HashMap<Name, BTreeSet<Name>> = HashMap::new();
        for (pn, pt) in sig.params.iter() {
            if pt.is_ref() {
                caller_roots.insert(*pn);
            } else {
                for q in linear_paths(c, *pn, pt, &mut vec![]) {
                    linear_params.push(q);
                    kept.entry(name(super::first_part(&q))).or_default().insert(q);
                }
            }
        }
        let ever = kept.clone();
        Fun {
            i,
            m: d.m,
            associated,
            gs: d.gen_names(),
            d,
            c,
            own,
            vars: vec![],
            uses: Uses::new(),
            fatal: Uses::new(),
            moved: Some(Moved::new()),
            deferred: Moved::new(),
            deferred_error: Moved::new(),
            waiting: vec![],
            error_groups: vec![],
            loops: vec![],
            clause: false,
            free: false,
            folding: false,
            spinning: vec![],
            held: vec![],
            nesting: vec![],
            own_locks: BTreeSet::new(),
            no_event: vec![],
            named_before: false,
            taken: vec![],
            no_wait: vec![],
            guards: HashMap::new(),
            scope_jobs: vec![],
            behind: HashMap::new(),
            scoped: false,
            borrow_take: false,
            instance: None,
            hole: false,
            label_fits: false,
            shared_result: false,
            seen_by: BTreeMap::new(),
            places: HashMap::new(),
            field_places: HashMap::new(),
            line: 0,
            called: BTreeSet::new(),
            linear_params,
            caller_roots,
            kept,
            ever,
        }
    }
    #[track_caller]
    pub fn err(&mut self, l: usize, n: Name, text: impl Into<String>) {
        self.c.err(l, n, text);
    }
    pub fn bounds(&self, g: &str) -> &[Name] {
        self.d.gens.iter().chain(&self.associated).find(|x| x.0 == g).map_or(&[], |x| &x.1)
    }
    pub fn get(&self, n: &str) -> Option<&Var> {
        self.vars.iter().rev().find_map(|s| s.iter().rev().find(|v| v.0 == n)).map(|v| &v.1)
    }
    pub fn declare(&mut self, n: Name, t: T, change: Change, l: usize) {
        if self.get(n).is_some() || self.c.m(self.m).d.contains_key(n) {
            self.err(l, "name-twice", format!("{n} is already in scope"));
        }
        self.vars.last_mut().unwrap().push((n, Var { t, change, l }));
        if let Some(m) = &mut self.moved {
            let part = format!("{n}.");
            m.retain(|x| *x != n && !x.starts_with(&part));
        }
    }
    pub fn has_moved(&self, p: &str) -> bool {
        self.moved.as_ref().is_some_and(|m| m.contains(p))
    }
    pub fn move_away(&mut self, p: Name) {
        if let Some(m) = &mut self.moved {
            m.insert(p);
        }
    }
    pub fn come_back(&mut self, p: &str) {
        if let Some(m) = &mut self.moved {
            m.remove(p);
        }
    }
    pub fn gone(&self, p: &str) -> bool {
        self.has_moved(p) || self.deferred.contains(p)
    }
    /// Every linear value of these scopes must be gone.
    pub fn check_end(&mut self, from: usize, l: usize, at: &str, fails: bool) {
        if from > 0 || self.waiting.is_empty() {
            return self.check_gone(from, l, at, fails);
        }
        let all = self.moved.clone();
        for (n, t) in self.waiting.clone() {
            match n {
                Some(n) => drop(self.moved.as_mut().map(|m| m.remove(n))),
                None if all.is_some() => {
                    self.err(l, "value-leaked", format!("an argument of type {t}, whose call has not begun, at {at}: name it before, `let x = ...?; defer else x.free();`"));
                }
                None => {}
            }
        }
        self.check_gone(from, l, at, fails);
        self.moved = all;
    }
    /// An owned argument has been computed; its call begins when all have.
    pub fn waits_for_call(&mut self, x: &Ep) {
        let t = self.c.i(x).ty.clone();
        if !self.clause && self.moved.is_some() && self.c.linear(&t) {
            self.waiting.push((self.path(x), t));
        }
    }
    fn check_gone(&mut self, from: usize, l: usize, at: &str, fails: bool) {
        let Some(moved) = &self.moved else { return };
        let before = self.deferred.clone();
        if fails {
            let show = |s: Vec<&Name>| s.into_iter().copied().collect::<Vec<_>>().join(", ");
            let split = |g: &Moved| {
                let (a, b): (Vec<_>, Vec<_>) = g.iter().partition(|x| moved.contains(*x));
                (!a.is_empty() && !b.is_empty()).then(|| {
                    format!("{} has moved on, {} of the same `defer else` has not", show(a), show(b))
                })
            };
            let split: Vec<String> = self.error_groups.iter().filter_map(split).collect();
            split.into_iter().for_each(|t| self.err(l, "used-after-move", t));
            self.deferred.extend(self.deferred_error.iter().copied());
        }
        for (n, v) in self.vars[from..].concat() {
            if self.c.linear(&v.t) && !self.gone(n) && !self.taken_apart(n, &v.t) {
                let line = self.c.at.1 + v.l;
                self.err(l, "value-leaked", format!("{n}: {} (declared line {line}) at {at}", v.t));
            }
        }
        self.deferred = before;
    }
    /// Has every linear part of the value gone?
    pub fn taken_apart(&mut self, n: Name, t: &T) -> bool {
        if self.has_moved(&format!("{n}=none")) {
            return true;
        }
        if t.n() == "NotStarted" {
            let p = format!("{n}.arguments");
            let known = self.moved.iter().flatten().chain(&self.deferred);
            return known.into_iter().any(|x| x.starts_with(&p));
        }
        let parts = match t {
            T::Tuple(f) => f.to_vec(),
            _ => match t.decl().map(|d| self.c.d(d)) {
                // a sealed one ends with its parts, in a function of its module that says so
                Some(d) if d.has("sealed") && d.has("linear") && !(self.d.has("ends") && self.d.m == d.m) => return false,
                Some(d) if d.kind == "record" && (d.has("sealed") || !d.has("linear")) && !d.has("opaque") => {
                    self.c.members(t)
                }
                _ => return false,
            },
        };
        parts.into_iter().all(|(f, x)| {
            let part = super::joined(n, f);
            !self.c.linear(&x) || self.gone(part) || self.taken_apart(part, &x)
        })
    }
    /// The linear parameter paths the value of `e` holds, through every
    /// place named in it and what those places ever held.
    pub fn expr_holds(&self, e: &Ep) -> BTreeSet<Name> {
        let mut out: BTreeSet<Name> = BTreeSet::new();
        e.visit(&mut |x| {
            if let Some(p) = self.path(x) {
                for q in &self.linear_params {
                    if *q == p || q.starts_with(&format!("{p}.")) {
                        out.insert(*q);
                    }
                }
                if let Some(h) = self.ever.get(super::first_part(&p)) {
                    out.extend(h.iter().copied());
                }
            }
        });
        out
    }
    /// The `kept` state at a branch point; the branches that meet again
    /// join it by union, as `moved` joins by its merge.
    pub fn kept_snap(&self) -> HashMap<Name, BTreeSet<Name>> {
        self.kept.clone()
    }
    pub fn kept_join(&mut self, other: &HashMap<Name, BTreeSet<Name>>) {
        for (r, h) in other {
            self.kept.entry(*r).or_default().extend(h.iter().copied());
        }
    }
    /// One exit of the function: a linear parameter path that has gone on
    /// this way and stands neither in `given` (what the exit returns) nor
    /// in a place of the caller, and is not still held (the end check
    /// refuses that as `value-leaked`), ends without `@ends` saying so.
    pub fn ends_check(&mut self, l: usize, given: &BTreeSet<Name>) {
        let part_ends = |i: Di| {
            let d = self.c.d(i);
            d.has("ends")
                || d.parts
                    .iter()
                    .find(|q| q.0 == self.d.name)
                    .is_some_and(|q| self.c.d(q.1).has("ends"))
        };
        let its_ends = self.d.has("ends")
            || self.d.interface.is_some_and(|i| part_ends(i))
            || self.d.implements.is_some_and(|i| part_ends(i));
        // The programs of the language document itself are illustrations;
        // the library they repeat stands in `std/` and is judged there,
        // file by file (`gab <file>`), where no document piece stands.
        let from_document = self
            .c
            .m(self.m)
            .sources
            .iter()
            .any(|&i| self.c.srcs.get(i).is_some_and(|s| s.file == super::source::DOCUMENT));
        if its_ends || self.linear_params.is_empty() || self.clause || from_document {
            return;
        }
        let held: BTreeSet<Name> = self.kept.values().flatten().copied().collect();
        let mut caller: BTreeSet<Name> = BTreeSet::new();
        for (r, h) in &self.kept {
            let reaches = self.caller_roots.contains(r)
                || self.guards.get(r).is_some_and(|o| self.caller_roots.contains(&name(super::first_part(o))))
                || self.seen_by.get(r).is_some_and(|h0| self.caller_roots.contains(h0))
                || self.places.get(r).is_some_and(|os| {
                    os.iter()
                        .any(|o| self.caller_roots.contains(&name(super::first_part(o))))
                });
            if reaches {
                caller.extend(h.iter().copied());
            }
        }
        let moved: Moved = self.moved.clone().unwrap_or_default();
        let deferred = self.deferred.clone();
        let deferred_error = self.deferred_error.clone();
        let gone = |q: &Name| {
            deferred.contains(q)
                || deferred_error.contains(q)
                || moved.iter().any(|m| {
                    *m == *q
                        || q.starts_with(&format!("{m}."))
                        || m.starts_with(&format!("{q}."))
                })
        };
        for q in self.linear_params.clone() {
            if given.contains(&q) || caller.contains(&q) || held.contains(&q) {
                continue;
            }
            if gone(&q) {
                self.err(
                    l,
                    "contract-missing",
                    format!("{} ends {} without @ends: give it back or mark the function", self.d.name, q),
                );
            }
        }
    }
    pub fn path(&self, e: &Ep) -> Option<Name> {
        match &e.k {
            K::Id(n) => Some(n),
            K::Fld(a, n) => self.path(a).map(|p| super::joined(p, n)),
            _ => None,
        }
    }
    /// Can the place be changed?
    pub fn mutable(&self, e: &Ep) -> bool {
        let writes = |t: &T| matches!(t.mode(), Some("mut" | "out"));
        let mut x = e;
        // Behind a `&mut` that is a part, the value around it need not change; a `&` around it stays one.
        let mut part = false;
        loop {
            if let K::Id(n) = x.k {
                let on = |c, t: &T| c != Change::No || writes(t) || part && !t.is_ref();
                return self.get(n).is_some_and(|v| on(v.change, &v.t));
            }
            let t = &self.c.i(x).ty;
            if t.is_ref() && !Arc::ptr_eq(x, e) {
                if !writes(t) || !matches!(x.k, K::Fld(..) | K::Idx(..)) {
                    return writes(t);
                }
                part = true;
            }
            if let K::Fld(a, _) | K::Idx(a, _) | K::Un("*", a) = &x.k {
                // Nobody writes what has several owners.
                let t = self.c.i(a).ty.deref();
                if t.n() == "common" || matches!(t.n(), "own" | "lent") && t.arg(0).n() == "common" {
                    if !(matches!(x.k, K::Un(..)) && self.c.i(a).ty.is_ref()) {
                        return false;
                    }
                }
            }
            match &x.k {
                K::Idx(a, _) if self.c.i(a).ty.deref().n() == "group_memory" => return true,
                K::Fld(a, _) | K::Idx(a, _) => x = a,
                K::Un("*", a) => {
                    x = a;
                    let t = &self.c.i(x).ty;
                    if t.is_ref() && !matches!(x.k, K::Fld(..) | K::Idx(..)) {
                        return writes(t);
                    }
                }
                // What a call gives can be changed, but not what it lends for reading.
                _ => return !self.c.i(x).ty.is_ref() || writes(&self.c.i(x).ty),
            }
        }
    }
    /// Does the module promise with `given_empty(...)` that a place it takes from is refilled?
    fn refills(&self, field: Option<&str>) -> bool {
        let text = &self.c.m(self.m).text;
        match field {
            Some(f) => rx(&format!(r"given_empty\({}\b", crate::base::rx::quote(f))).is(text),
            None => text.contains("given_empty("),
        }
    }
    /// The root text when `others still see` the place `e` stands in: a static (or a
    /// constant) reached by fields, elements or dereferences, or a variable behind a
    /// borrow, a loan or a shared owner that a field, element or dereference reaches
    /// through. A plain local that is itself moved whole is not such a place: moving a
    /// part out of it is the ordinary way to take a record apart, and the moved set
    /// keeps the rest honest. `Some(true)`: the root is a static place; `Some(false)`:
    /// it is reached through a borrow.
    pub fn shared_root(&mut self, e: &Ep) -> Option<(Name, bool)> {
        let mut x = e;
        let mut through = false;
        loop {
            match &x.k {
                K::Fld(a, _) | K::Idx(a, _) => {
                    through = true;
                    x = a;
                }
                K::Un(op, a) if *op == "*" => {
                    through = true;
                    x = a;
                }
                _ => break,
            }
        }
        let deref_borrow = {
            let mut y = e;
            let mut found = false;
            loop {
                match &y.k {
                    K::Fld(a, _) | K::Idx(a, _) => y = a,
                    K::Un(op, a) if *op == "*" => {
                        let at = &self.c.i(a).ty;
                        if at.is_ref() {
                            found = true;
                        }
                        y = a;
                    }
                    _ => break,
                }
            }
            found
        };
        if let K::Id(n) = &x.k {
            if let Some(v) = self.get(n) {
                let vt = v.t.deref();
                if through && (v.t.is_ref() || vt.n() == "lent" || vt.n() == "common") {
                    return Some((Self::txt(e), false));
                }
                if deref_borrow {
                    return Some((Self::txt(e), false));
                }
                return None;
            }
            if let Some(super::Named::D(i)) = self.c.find(self.m, n) {
                let d = self.c.d(i);
                if matches!(d.kind, "static" | "const") {
                    return Some((*n, true));
                }
            }
            // `other.box`, a static of another module reached through the module name:
            // the field directly above the module name is the static.
            if let Some(super::Named::M(mm)) = self.c.find(self.m, n) {
                let mut y = e;
                while let K::Fld(a, f) = &y.k {
                    if std::ptr::eq(a, x) {
                        if let Some(&si) = self.c.m(mm).d.get(f) {
                            let d = self.c.d(si);
                            if matches!(d.kind, "static" | "const") {
                                return Some((Self::txt(e), true));
                            }
                        }
                        break;
                    }
                    y = a;
                }
            }
            return None;
        }
        if deref_borrow {
            return Some((Self::txt(e), false));
        }
        None
    }
    /// The value of the place is moved.
    pub fn take(&mut self, e: &Ep, t: &T) {
        if self.clause || !self.c.movable_only(t) {
            return;
        }
        // From a place that others still see — a static, what stands behind a borrow,
        // a loan or a shared owner, a field or element of such a place, what a closure
        // captured by borrow — only plain values are copied out. Every other value
        // stays there, unless the place is one that is handed back filled
        // (`given_empty`), or something is put in its place (`replace`, `take`, which
        // reach the place by name, never by value, and so never stand here).
        if let Some((root, is_static)) = self.shared_root(e) {
            let p = self.path(e);
            let refilled = !is_static
                && (match &p {
                    Some(p) if p.contains('.') => self.refills(Some(super::last_part(p))),
                    _ => match &e.k {
                        K::Idx(..) => self.refills(None),
                        K::Fld(_, f) => self.refills(Some(f)) && self.refills(None),
                        _ => false,
                    },
                });
            if !refilled {
                if is_static {
                    self.err(e.l, "used-after-move", format!("{}: a static {t} is borrowed, never given by value", root));
                } else {
                    self.err(e.l, "value-leaked", format!("{} moved out of a borrow", p.unwrap_or_else(|| Self::txt(e))));
                }
                return;
            }
        }
        let Some(p) = self.path(e) else {
            let stays = match &e.k {
                K::Idx(..) => !self.refills(None),
                K::Fld(_, f) => !(self.refills(Some(f)) && self.refills(None)),
                _ => false,
            };
            if stays {
                self.err(e.l, "value-leaked", format!("linear value moved out of a place that stays: {t}"));
            }
            return;
        };
        let Some(v) = self.get(super::first_part(p)) else { return };
        if p.contains('.') && v.t.is_ref() && !self.refills(Some(super::last_part(p))) {
            self.err(e.l, "value-leaked", format!("{p} moved out of a borrow"));
        }
        let Some(moved) = &self.moved else { return };
        let covers = |q: &Name| *q == p || p.strip_prefix(*q).is_some_and(|r| r.starts_with('.'));
        // What a plain `defer` will end at the exit does not stop a use
        // before it: the exit is where the borrows and the defer are judged.
        let deferred_hits = !self.borrow_take && self.deferred.iter().any(covers);
        if moved.iter().any(covers) || deferred_hits {
            self.err(e.l, "used-after-move", p);
        }
        self.move_away(p);
        for h in self.kept.values_mut() {
            h.retain(|q| !(*q == p || q.starts_with(&format!("{p}.")) || p.starts_with(&format!("{q}."))));
        }
    }
    /// A short text of an expression, as names of locks and places use it.
    pub fn txt(e: &Ep) -> Name {
        match &e.k {
            K::Id(n) | K::Lit(_, n) => n,
            K::Dot(n) => name(&format!(".{n}")),
            K::Fld(a, n) => super::joined(Self::txt(a), n),
            K::Idx(a, _) => name(&format!("{}[]", Self::txt(a))),
            _ => e.kind(),
        }
    }
    /// The number behind the forms it is stored in; in a clause an atomic place stands for its value.
    pub fn lift<'t>(&'t self, t: &'t T) -> &'t T {
        match t {
            T::N("le" | "be" | "inverted" | "cleared", a, ..) if !a.is_empty() => self.lift(&a[0]),
            x @ T::N(..) if self.c.stored.contains_key(&self.c.owner_key(x)) => &self.c.stored[&self.c.owner_key(x)],
            T::N("atomic" | "published", a, ..) if self.clause && !a.is_empty() => self.lift(&a[0]),
            T::N("smooth" | "flat", a, ..) if !self.clause && !a.is_empty() => self.lift(&a[0]),
            t => t,
        }
    }
    /// The pool or lock behind the name of a guard.
    pub fn behind_guard(&self, e: &Ep) -> Name {
        let t = Self::txt(e);
        let (head, rest) = t.split_once('.').map_or((t, None), |(h, r)| (h, Some(r)));
        let head = self.guards.get(head).copied().unwrap_or(name(head));
        rest.map_or(head, |r| super::joined(head, r))
    }
}

/// The paths of `t` under `n` that are linear: the whole value, or the
/// linear fields of a record, union or tuple. A type parameter that may
/// be linear counts (the caller set `linear_gens` for this function).
fn linear_paths(c: &mut Sem, n: Name, t: &T, seen: &mut Vec<Name>) -> Vec<Name> {
    if !c.linear(t) {
        return vec![];
    }
    match t {
        T::Tuple(p) => p
            .iter()
            .enumerate()
            .flat_map(|(i, (f, x))| {
                let f = if f.is_empty() { name(&i.to_string()) } else { *f };
                linear_paths(c, super::joined(n, &f), x, seen)
            })
            .collect(),
        T::N(..) => {
            let Some(di) = t.decl() else { return vec![n] };
            let d = c.d(di);
            if seen.contains(&d.name) {
                return vec![n];
            }
            if d.kind == "record" || d.kind == "union" {
                let members = c.members(t);
                if members.is_empty() {
                    return vec![n];
                }
                seen.push(d.name);
                let out: Vec<Name> = members
                    .iter()
                    .flat_map(|(f, x)| linear_paths(c, super::joined(n, f), x, seen))
                    .collect();
                seen.pop();
                if out.is_empty() { vec![n] } else { out }
            } else {
                vec![n]
            }
        }
        _ => vec![n],
    }
}

/// Every name a binding declares.
pub fn bind_names(b: &crate::base::ast::Bind) -> Vec<Name> {
    use crate::base::ast::Bind;
    match b {
        Bind::Name { n, .. } => vec![*n],
        Bind::Parts(ps) => ps.iter().flat_map(|(_, x)| bind_names(x)).collect(),
        Bind::Skip => vec![],
    }
}
