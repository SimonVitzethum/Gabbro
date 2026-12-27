//! What functions use, which locks are taken after which, and where nobody may wait.
use super::call::{called_name, Call};
use super::fun::Fun;
use super::ty::*;
use super::{first_part, last_part, Sem, Use, Uses};
use crate::base::ast::{Args, Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use std::collections::BTreeSet;
use std::sync::Arc;

/// Uses that a predicate must not have: it is evaluated any number of times.
const CHANGING: [&str; 8] = ["lock", "wait", "ask", "send", "allocate", "device", "switch", "write"];

// A planted error for the mutant fuzzer, by GAB_PLANT_CHECK=1..6: the
// origins of one container kind are skipped (1 a record field, 2 a tuple
// element, 3 a union case field, 4 an optional, 5 an array element, 6 a
// local), so a mutant that hides a swapped place behind that container
// is accepted until the plant is found by the mutants.
fn check_plant() -> u8 {
    static P: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *P.get_or_init(|| std::env::var("GAB_PLANT_CHECK").ok().and_then(|v| v.parse().ok()).unwrap_or(0))
}

/// A borrow that writes stands for one that reads.
fn readable(t: &T) -> T {
    match t {
        T::Ref(_, x) => borrow("", readable(x)),
        t => t.clone(),
    }
}

/// The value behind borrows, owners and arrays.
fn inside(t: &T) -> &T {
    let mut t = t.deref();
    loop {
        t = match t.element() {
            Some(x) => x,
            None if t.n() == "own" => t.arg(0),
            None => return t,
        }
        .deref();
    }
}

/// The word `[]` says that the lock is one of an array.
fn is_lock(t: &T) -> bool {
    matches!(t.n(), "locked" | "rw_locked" | "spin_locked")
}
fn lock_name(p: &str) -> Name {
    name(p.trim_end_matches("[]"))
}
/// The first part of a place, without an index: `t.rows[].x` gives `t`.
fn head_name(p: Name) -> &'static str {
    p.split('.').next().unwrap_or("").split('[').next().unwrap_or("")
}

impl Sem {
    /// The uses of a function as a caller sees them: the stated ones, or those of its body.
    pub fn uses_of(&mut self, f: Di) -> Uses {
        let d = self.d(f);
        let mut r: Uses = d.uses.iter().copied().collect();
        if d.body.is_some() && d.uses.is_empty() {
            r = (*self.effects(f)).clone();
        }
        let params: Vec<Name> = self.signature(f).params.iter().map(|x| x.0).collect();
        let mut all = Uses::new();
        for (w, p) in r {
            // A lock in a local of the function is nobody's to name but its own: see `own_locks`.
            if matches!(w, "lock" | "shared") && self.own_place(f, p) {
                continue;
            }
            // A lock or shared place rooted at a parameter keeps its path:
            // the caller stands its argument in that place (see `effects`).
            // Other locks take the key by type here, as before, for the
            // order of locks and for statics.
            let headed = params.iter().any(|x| *x == head_name(p));
            let p = if matches!(w, "lock" | "shared") && !headed { self.lock_place(f, p) } else { p };
            // The uses as a caller sees them carry resolved names: an `ask`,
            // `send` or `of` written in this function's module stands for the
            // declaration or module it denotes there, so a caller compares
            // declarations and never a text without its module.
            let u = self.canonical_use(d.m, (w, p));
            all.insert(u);
        }
        all
    }
    /// Does the place begin at a local of the function: neither a parameter nor a name its module knows?
    pub fn own_place(&mut self, f: Di, p: Name) -> bool {
        let head = head_name(p);
        let m = self.d(f).m;
        !matches!(head, "" | "?" | "Self")
            && !p.contains('#')
            && !self.signature(f).params.iter().any(|x| x.0 == head)
            && self.find(m, head).is_none()
            && self.core_d(head).is_none()
    }
    /// A lock in an object has the name of its field, `Type.field`, for every object; another one the name of the
    /// static or of the parameter.
    pub fn lock_place(&mut self, f: Di, p: Name) -> Name {
        let mut parts = p.split('.');
        let head = parts.next().unwrap().split('[').next().unwrap();
        let d = self.d(f);
        let param = self.signature(f).params.iter().find(|x| x.0 == head).map(|x| x.1.clone());
        let mut t = match param {
            Some(t) => t,
            None => match self.find_kind(d.m, head, "static") {
                Some(i) => self.own_type(i),
                None => return p,
            },
        };
        let mut key = name(head);
        for part in parts {
            let part = part.split('[').next().unwrap();
            let of = inside(&t).clone();
            let Some(m) = self.members(&of).iter().find(|m| m.0 == part).cloned() else { return p };
            key = super::joined(of.n(), name(part));
            t = m.1;
        }
        if p.ends_with(']') { name(&format!("{key}[]")) } else { key }
    }
    /// Checks the function, once, and gives the uses of its body.
    pub fn effects(&mut self, i: Di) -> Arc<Uses> {
        if let Some(u) = &self.known(i).uses {
            return u.clone();
        }
        if !self.in_progress.insert(i) {
            return Arc::default();
        }
        let (at, gens) = (self.at, self.linear_gens.clone());
        let flags = (self.dispatching, self.running, self.copying, std::mem::take(&mut self.hold));
        (self.dispatching, self.running, self.copying) = (false, false, false);
        self.enter(i);
        let d = self.d(i);
        let mut f = Fun::new(self, i);
        if d.kind == "fn" && d.body.is_some() {
            // The numbers of a function whose result is an `integer` have no width.
            f.clause = f.c.signature(i).result == T::Int;
            f.run();
        }
        let (uses, fatal, nesting) = (Arc::new(f.uses), Arc::new(f.fatal), f.nesting.clone());
        let own_locks = std::mem::take(&mut f.own_locks);
        let k = self.k(i);
        (k.uses, k.fatal) = (Some(uses.clone()), fatal);
        k.nesting = nesting;
        k.own_locks = own_locks;
        (self.at, self.linear_gens) = (at, gens);
        (self.dispatching, self.running, self.copying, self.hold) = flags;
        self.in_progress.remove(&i);
        uses
    }
    /// Does the path from a parameter of the function go through a field that only the module of its record can name?
    pub fn member_hidden(&mut self, f: Di, path: &str) -> bool {
        let mut parts = path.split('.');
        let head = parts.next().unwrap_or("");
        let Some(mut t) = self.signature(f).params.iter().find(|x| x.0 == head).map(|x| x.1.clone()) else { return false };
        for part in parts {
            let of = inside(&t).clone();
            let record = of.decl().map(|i| self.d(i)).filter(|r| r.kind == "record");
            let named = |x: &&crate::base::tree::Np| x.names().first() == Some(&name(part));
            let f_m = self.d(f).m;
            if record.is_some_and(|r| r.node.all(&["member"]).find(named).is_some_and(|x| !self.member_visible(x, r.m, f_m))) {
                return true;
            }
            let Some(field) = self.members(&of).iter().find(|x| x.0 == part).cloned() else { return false };
            t = field.1;
        }
        false
    }
    /// Does the path from a parameter of the function reach a field that is private outside its module, seen from `m`?
    pub fn private_field(&mut self, f: Di, path: Name, m: Mi) -> bool {
        let mut parts = path.split('.');
        let head = parts.next().unwrap_or("");
        let Some(mut t) = self.signature(f).params.iter().find(|x| x.0 == head).map(|x| x.1.clone()) else { return false };
        for part in parts {
            let (part, of) = (part.split('[').next().unwrap(), inside(&t).clone());
            let record = of.decl().map(|i| self.d(i)).filter(|r| r.kind == "record" && r.m != m);
            let record_m = record.as_ref().map(|r| r.m);
            let public = |x: &&crate::base::tree::Np| x.names().first() == Some(&name(part)) && record_m.is_some_and(|rm| self.member_visible(x, rm, m));
            if record.is_some_and(|r| !r.node.all(&["member"]).any(|x| public(&x))) {
                return true;
            }
            let Some(field) = self.members(&of).iter().find(|x| x.0 == part).cloned() else { return false };
            t = field.1;
        }
        false
    }
    /// Does the use name state that only the module knows?
    pub fn hidden(&mut self, m: Mi, (w, p): Use) -> bool {
        let head = first_part(p);
        match w {
            "read" | "write" | "lock" | "shared" => {
                let d = self.m(m).d.get(head.split('[').next().unwrap()).copied();
                d.is_some_and(|d| self.d(d).kind == "static" && !self.d(d).public)
            }
            "of" => self.module_named(p).is_some() || matches!(self.find(m, head), Some(super::Named::M(_))),
            _ => false,
        }
    }
}

/// The argument for `head` among `params`: the receiver stands for the
/// first (the `self` of a method), a named argument for its name, the
/// positional arguments for the rest in their places.
pub fn argument_for(params: &[Name], receiver: Option<&Ep>, ar: &Args, head: &str) -> Option<Ep> {
    if let Some(r) = receiver {
        if params.first().is_some_and(|x| &**x == head) {
            return Some((*r).clone());
        }
    }
    if let Some((_, e)) = ar.iter().find(|(n, _)| n.is_some_and(|n| &*n == head)) {
        return Some(e.clone());
    }
    let named: Vec<Name> = ar.iter().filter_map(|(n, _)| *n).collect();
    let mut pos = ar.iter().filter(|(n, _)| n.is_none()).map(|(_, e)| e.clone());
    for (i, x) in params.iter().enumerate() {
        if receiver.is_some() && i == 0 {
            continue;
        }
        if named.contains(x) {
            continue;
        }
        let e = pos.next()?;
        if &**x == head {
            return Some(e);
        }
    }
    None
}

impl Fun<'_> {
    fn add(&mut self, fx: &mut Uses, u: Use) {
        fx.insert(u);
        self.uses.insert(u);
    }
    /// What the call does, added to what this function does.
    pub fn effects(&mut self, c: &Call, ar: &Args) -> Uses {
        self.c.edges.insert((self.i, c.f));
        let mut fx = Uses::new();
        for (w, p) in self.c.uses_of(c.f) {
            let p = if w == "join" { c.b.get(p).map_or(p, |t| name(&t.to_string())) } else { p };
            if w == "of" {
                self.uses_of_argument(c, p, &mut fx);
                continue;
            }
            if w == "lock" {
                for q in self.lock_paths_of_argument(c, ar, p) {
                    if self.c.own_place(self.i, q) {
                        let key = self.c.lock_place(c.f, p);
                        self.own_lock(c.d.m, key);
                    }
                    self.add(&mut fx, (w, q));
                }
                continue;
            }
            if matches!(w, "read" | "write" | "shared" | "atomic" | "touch" | "device" | "dispatch") {
                if let Some(subs) = self.places_of_argument(c, ar, w, p) {
                    for q in subs {
                        // A dispatch through a call charges only a loan
                        // behind a borrow of this function: an own loan
                        // given over is this function's to reset (19.3,
                        // the `twice` example), a borrowed one is not.
                        if w == "dispatch" {
                            let root = head_name(&q);
                            let borrowed = self.c.signature(self.i).params.iter().any(|x| x.0 == root && x.1.is_ref());
                            if !borrowed {
                                continue;
                            }
                        }
                        self.add(&mut fx, (w, q));
                    }
                    continue;
                }
            }
            self.add(&mut fx, (w, p));
            if w == "join" {
                self.joined(c.e.l, p, &mut fx);
            }
        }
        if !self.clause && self.c.m(c.d.m).is_std() {
            self.uses_of_functions(c, &mut fx);
        }
        // What the callee takes in its own locals is no use of this function, but stands in the order of locks.
        if c.d.uses.iter().any(|u| u.0 == "lock" && self.c.own_place(c.f, u.1)) {
            self.c.effects(c.f);
        }
        for key in self.c.known(c.f).own_locks.clone() {
            fx.insert(("lock", key));
            self.own_locks.insert(key);
        }
        // Locks the callee takes nested, as its parameters stand for them here,
        // must stand in their order too.
        for (new, old) in self.c.known(c.f).nesting.clone() {
            for n in self.lock_of_argument(c, ar, new) {
                for o in self.lock_of_argument(c, ar, old) {
                    if n == o {
                        continue;
                    }
                    let (nk, ok) = (self.c.named_key(self.m, lock_name(&n)), self.c.named_key(self.m, lock_name(&o)));
                    if self.c.locks.contains_key(&nk) && self.c.locks.contains_key(&ok) {
                        if !self.stands_after(nk, ok) {
                            self.err(c.e.l, "lock-order", format!("{} is taken while {} is held and does not stand after it", nk.1, ok.1));
                        }
                    } else {
                        let pair = (lock_name(&n), lock_name(&o));
                        if !self.nesting.contains(&pair) {
                            self.nesting.push(pair);
                        }
                    }
                }
            }
        }
        fx
    }
    /// The function takes the lock with this name by type, written in `m`, in a local of its own.
    fn own_lock(&mut self, m: Mi, key: Name) {
        let u = self.c.canonical_use(m, ("lock", key));
        self.own_locks.insert(u.1);
    }
    /// A lock that is a parameter itself is the one that the call gives.
    fn lock_of_argument(&mut self, c: &Call, ar: &Args, p: Name) -> Vec<Name> {
        let s = self.c.signature(c.f);
        let Some(i) = s.params.iter().position(|x| x.0 == p) else {
            // A path behind a parameter: the argument stands in its place,
            // field by field, so two names of one lock are one lock here too.
            if s.params.iter().any(|x| x.0 == head_name(p)) {
                return self.lock_paths_of_argument(c, ar, p);
            }
            return vec![p];
        };
        let own = usize::from(c.receiver.is_some());
        let e = if own > i { c.receiver } else { ar.get(i - own).map(|a| &a.1) };
        e.map_or(vec![p], |e| self.lock_keys(&e.clone()))
    }
    /// The origins of the value behind an expression: the places a borrow
    /// of it may stand for. A local stands for the places it was let or
    /// assigned from; a field of a record or tuple held in a local for the
    /// origins of what was put in that field; an index for the element;
    /// a call result for the origins of the argument its `from` names.
    /// Every origin is one a stated use must cover; an origin that is not
    /// known is `?`, and no stated use covers it.
    /// Does a value of this type carry a borrow, whatever the shape: a
    /// borrow itself, or one behind a record, union, optional, tuple,
    /// array, slice, a generic argument, a captured function value, a
    /// guard, or a `dyn` (whose concrete value may hold one). This is the
    /// one test by which every rule that needs the origins of a local
    /// decides whether to record them.
    pub fn carries(&self, t: &T) -> bool {
        self.c.borrows(t) || matches!(t.deref(), T::Dyn(_))
    }
    /// The container kind a value of this type is, for the plants below:
    /// 1 record, 2 tuple, 3 union, 4 optional, 0 neither.
    fn container_kind(&self, t: &T) -> u8 {
        match t.deref() {
            T::Tuple(_) => 2,
            T::N(_, _, di, _) if t.n() == "optional" => 4,
            T::N(_, _, Some(di), _) => {
                let k = &self.c.d(*di).kind;
                if *k == "record" {
                    1
                } else if *k == "union" {
                    3
                } else {
                    0
                }
            }
            _ => 0,
        }
    }
    pub fn origins(&mut self, e: &Ep) -> Vec<Name> {
        match &e.k {
            K::Un(op, a) if matches!(&**op, "&" | "&mut" | "*") => self.origins(a),
            K::Id(n) => {
                // Plant 6: a local's origins are skipped; the places it
                // was bound from are forgotten.
                if check_plant() == 6 {
                    return vec![];
                }
                self.places.get(n).map_or_else(|| vec![*n], |s| s.iter().copied().collect())
            }
            K::Fld(a, f) => {
                if let Some(head) = a.id() {
                    if let Some(m) = self.field_places.get(&head).and_then(|m| m.get(f)) {
                        return m.iter().copied().collect();
                    }
                }
                if matches!(a.k, K::Call(..)) && self.c.i(a).ctor.is_some() {
                    if let K::Call(_, ar) = &a.k {
                        let ty = self.c.i(a).ty.clone();
                        // Plants 1-4: a field of a value built here stands
                        // for none of its parts; its origin is skipped.
                        if check_plant() != 0 && check_plant() == self.container_kind(&ty) {
                            return vec![];
                        }
                        if true {
                            let members = self.c.members(&ty);
                            for (i, (an, ae)) in ar.iter().enumerate() {
                                let field = an.or_else(|| members.get(i).map(|m| &m.0 as &str));
                                if field == Some(f) {
                                    return self.origins(ae);
                                }
                            }
                        }
                    }
                }
                self.origins(a).iter().map(|o| super::joined(o, f)).collect()
            }
            K::Idx(a, _) | K::Idxn(a, _) => self.origins(a).iter().map(|o| name(&format!("{o}[]"))).collect(),
            K::Try(a) | K::As(a, _) | K::Gen(a, _) | K::Lend(a, ..) => self.origins(a),
            // A choice stands for both ways, never only the first.
            K::OrElse(a, b) => {
                let mut out = self.origins(a);
                for o in self.origins(b) {
                    if !out.contains(&o) {
                        out.push(o);
                    }
                }
                out
            }
            K::Arr(v) => {
                // Plant 5: an array literal stands for none of its elements.
                if check_plant() == 5 {
                    return vec![];
                }
                let mut out: Vec<Name> = vec![];
                for x in v {
                    for o in self.origins(x) {
                        if !out.contains(&o) {
                            out.push(o);
                        }
                    }
                }
                if out.is_empty() { vec![name("?")] } else { out }
            }
            K::Rep(a, _) => {
                if check_plant() == 5 {
                    vec![]
                } else {
                    self.origins(a)
                }
            }
            K::Call(..) => self.call_origins(e),
            K::Dot(n) => vec![name(&format!(".{n}"))],
            _ => vec![name("?")],
        }
    }
    fn call_origins(&mut self, e: &Ep) -> Vec<Name> {
        let unknown = || vec![name("?")];
        let K::Call(fexpr, ar) = &e.k else { return unknown() };
        let info = self.c.i(e).clone();
        // Plants 1-4: a call whose result is a value of the planted
        // container kind (a case built here, a tuple returned) stands
        // for none of its parts; its origin is skipped. Case
        // constructions carry no ctor mark, so the kind is read from
        // the result type here as well as in the ctor branch below.
        if check_plant() != 0 && check_plant() == self.container_kind(&info.ty) {
            return vec![];
        }
        let Some(f) = info.func else {
            // A call through a function value or `dyn` (or a value a call
            // gives): the result may stand for the place of the value it
            // was called on, for its receiver, or for any borrowed
            // argument. Coarser is allowed, missing never: take them all.
            let mut x = fexpr;
            while let K::Fld(a, _) | K::Gen(a, _) | K::Try(a) | K::Un(_, a) | K::Idx(a, _) = &x.k {
                x = a;
            }
            let mut out: Vec<Name> = vec![];
            let mut add = |o: &mut Vec<Name>, v: Vec<Name>| {
                for n in v {
                    if !o.contains(&n) {
                        o.push(n);
                    }
                }
            };
            match &x.k {
                K::Id(_) | K::Call(..) => {
                    let v = self.origins(x);
                    add(&mut out, v);
                }
                _ => {}
            }
            if let Some(r) = &info.receiver {
                let r = r.clone();
                let v = self.origins(&r);
                add(&mut out, v);
            }
            for (_, a) in ar {
                if self.carries(&self.c.i(a).ty.clone()) {
                    let a = a.clone();
                    let v = self.origins(&a);
                    add(&mut out, v);
                }
            }
            return if out.is_empty() { unknown() } else { out };
        };
        // A value built here (record, union case, optional) stands for the
        // origins of every borrowed part put into it.
        if info.ctor.is_some() {
            // Plants 1-4: a value built here stands for none of its parts.
            if check_plant() != 0 && check_plant() == self.container_kind(&info.ty) {
                return vec![];
            }
            let mut out: Vec<Name> = vec![];
            for (_, a) in ar {
                if self.carries(&self.c.i(a).ty.clone()) {
                    for o in self.origins(a) {
                        if !out.contains(&o) {
                            out.push(o);
                        }
                    }
                }
            }
            if !out.is_empty() {
                let v = out;
                return v;
            }
        }
        let d = self.c.d(f);
        let sig = self.c.signature(f);
        let text = d.node.the("signature").one("result").map_or(String::new(), |r| r.text());
        if let Some((_, tail)) = text.split_once("from") {
            // Every name the `from` names: `from a, b`, `from self.rows`.
            // The written text joins the words without spaces (`&Rowfroma,b`),
            // so split on commas and blanks, keeping a suffix with its name.
            let mut toks: Vec<String> = vec![];
            let mut cur = String::new();
            let mut depth = 0i32;
            for ch in tail.chars() {
                match ch {
                    '[' => {
                        depth += 1;
                        cur.push(ch);
                    }
                    ']' => {
                        depth -= 1;
                        cur.push(ch);
                    }
                    ',' | ' ' | '\t' if depth <= 0 => {
                        if !cur.is_empty() {
                            toks.push(std::mem::take(&mut cur));
                        }
                    }
                    _ => cur.push(ch),
                }
            }
            if !cur.is_empty() {
                toks.push(cur);
            }
            if toks.is_empty() {
                return unknown();
            }
            let params: Vec<Name> = sig.params.iter().map(|x| x.0).collect();
            let mut out: Vec<Name> = vec![];
            for tail in &toks {
                let head = tail.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
                if sig.params.iter().any(|x| &*x.0 == head) {
                    let Some(arg) = argument_for(&params, info.receiver.as_ref(), ar, head) else {
                        return unknown();
                    };
                    let suffix = &tail[head.len()..];
                    for o in self.origins(&arg) {
                        let n = name(&format!("{o}{suffix}"));
                        if !out.contains(&n) {
                            out.push(n);
                        }
                    }
                } else {
                    // `from net.pool`: a borrow of a module's own place, whose part
                    // no caller text names. Unknown, never skipped.
                    if !out.contains(&name("?")) {
                        out.push(name("?"));
                    }
                }
            }
            return if out.is_empty() { unknown() } else { out };
        }
        // No `from`: a borrow result of a method stands for its receiver,
        // of a function for its first borrowed argument, where it has one.
        if let Some(r) = &info.receiver {
            let r = r.clone();
            return self.origins(&r);
        }
        for (_, a) in ar {
            if self.c.i(a).ty.is_ref() {
                let a = a.clone();
                return self.origins(&a);
            }
        }
        unknown()
    }
    /// A call may store a borrowed argument into a local container it is
    /// given (the receiver of `push`, a `&mut` argument): the container
    /// stands afterwards for the origins of everything borrowed that was
    /// given to the call, beside what it already held. Only an owned
    /// local that is no parameter is widened; a parameter's places are
    /// its own, and a borrow parameter stands for itself.
    pub fn note_stored(&mut self, c: &Call, ar: &Args) {
        fn root_id(mut e: &Ep) -> Option<Name> {
            loop {
                match &e.k {
                    K::Id(n) => return Some(*n),
                    K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _) | K::Un(_, a) | K::Gen(a, _) | K::Try(a) => e = a,
                    _ => return None,
                }
            }
        }
        let mut targets: Vec<Name> = vec![];
        if let Some(r) = c.receiver {
            if let Some(h) = root_id(r) {
                targets.push(h);
            }
        }
        for (_, a) in ar {
            let place = match &a.k {
                K::Un(op, inner) if matches!(&**op, "&mut" | "&out" | "&") => inner,
                _ => continue,
            };
            if let Some(h) = root_id(place) {
                targets.push(h);
            }
        }
        targets.sort();
        targets.dedup();
        for h in targets {
            let Some(v) = self.get(&h).cloned() else { continue };
            if v.t.is_ref() || !self.carries(&v.t) {
                continue;
            }
            if self.c.signature(self.i).params.iter().any(|p| p.0 == h) {
                continue;
            }
            for (_, a) in ar {
                if self.carries(&self.c.i(a).ty.clone()) {
                    let os = self.origins(a);
                    self.places.entry(h).or_default().extend(os);
                }
            }
            // A fresh container (`List.create`) is seeded with the unknown
            // `?` because its call has no borrowed input. Once a store has
            // put known borrows in, that seed is no place of the container:
            // drop the bare `?` where real origins stand beside it.
            if let Some(set) = self.places.get_mut(&h) {
                if set.iter().any(|o| *o != "?") {
                    set.retain(|o| *o != "?");
                }
            }
        }
    }
    /// The paths of a lock for a use: the places the receiver stands for.
    /// The key by type is for the order of locks only (see `lock_keys`).
    pub fn lock_paths(&mut self, e: &Ep) -> Vec<Name> {
        let mut v = self.origins(e);
        v.retain(|o| *o != "?" && !o.is_empty());
        if v.is_empty() {
            v = self.lock_keys(e);
        }
        v
    }
    /// The origins of the place behind `token ep` followed by `suffix`
    /// (`.engine.pool.disk`, `[]`): each step is followed field by field
    /// through the places a local's fields were built from, so a borrow
    /// kept in a field (`r.engine` is `e`) goes away and the rest of the
    /// path stands behind what it stood for. A step no field place
    /// answers joins the origin it stands behind.
    fn path_origins(&mut self, ep: &Ep, suffix: &str) -> Vec<Name> {
        let mut b = ep;
        loop {
            match &b.k {
                K::Un(_, a) | K::Try(a) => b = a,
                _ => break,
            }
        }
        let (mut roots, mut cur): (Vec<Name>, Vec<Name>) = match &b.k {
            K::Id(n) => (vec![*n], self.origins(b)),
            _ => (vec![], self.origins(b)),
        };
        let mut steps: Vec<(String, bool)> = vec![];
        let (mut field, mut idx) = (String::new(), false);
        for ch in suffix.chars() {
            match ch {
                '.' => {
                    if !field.is_empty() || idx {
                        steps.push((std::mem::take(&mut field), idx));
                        idx = false;
                    }
                }
                '[' => idx = true,
                ']' => {}
                _ => field.push(ch),
            }
        }
        if !field.is_empty() || idx {
            steps.push((field, idx));
        }
        for (f, indexed) in &steps {
            let followed = (!roots.is_empty() && roots.iter().all(|r| self.field_places.get(r).is_some_and(|m| m.contains_key(&name(f)))))
                .then(|| roots.iter().flat_map(|r| self.field_places[r][&name(f)].iter().copied()).collect::<Vec<Name>>());
            cur = match followed {
                Some(v) => v,
                None => cur.iter().map(|o| super::joined(*o, f)).collect(),
            };
            if *indexed {
                cur = cur.iter().map(|o| name(&format!("{o}[]"))).collect();
            }
            roots = cur.clone();
        }
        cur
    }
    fn lock_paths_of_argument(&mut self, c: &Call, ar: &Args, p: Name) -> Vec<Name> {
        let head = head_name(p);
        let ep = self.argument_ep(c, ar, &head);
        let Some(ep) = ep else { return vec![p] };
        let suffix = &p[head.len()..];
        let mut v: Vec<Name> = self.path_origins(&ep, suffix);
        v.retain(|o| *o != "?" && !o.is_empty());
        if v.is_empty() {
            // A lock behind a local borrow: the keys it stands for are paths
            // of that borrow where they name a parameter, keys where not.
            v = self.lock_keys(&ep);
        }
        if v.is_empty() { vec![p] } else { v }
    }
    /// The argument expression a call gives for callee parameter `head`:
    /// the receiver for `self`, a named argument by its name, else the
    /// positional argument in that parameter's place.
    pub fn argument_ep(&mut self, c: &Call, ar: &Args, head: &str) -> Option<Ep> {
        let s = self.c.signature(c.f);
        let params: Vec<Name> = s.params.iter().map(|x| x.0).collect();
        let receiver = c.receiver.map(|r| (*r).clone());
        argument_for(&params, receiver.as_ref(), ar, head)
    }
    /// Standing callee places in the caller's: a use rooted at a callee
    /// parameter becomes a use at each origin of the argument given, with
    /// the rest of the path behind it. `None` where the place is not rooted
    /// at a parameter. A place kind through a `&mut`/`&out` parameter, and
    /// every place kind through an owned argument, stands for the caller's
    /// own place and is not taken up (a lock is: it counts through a
    /// parameter, see `lock_paths_of_argument`).
    fn places_of_argument(&mut self, c: &Call, ar: &Args, w: Name, p: Name) -> Option<Vec<Name>> {
        let s = self.c.signature(c.f);
        let head = head_name(p);
        let (pname, ptype) = s.params.iter().find(|x| x.0 == head)?;
        let (pname, ptype) = (*pname, ptype.clone());
        let _ = pname;
        let ep = self.argument_ep(c, ar, &head)?;
        let suffix = &p[head.len()..];
        let mode = ptype.mode();
        let mut out: Vec<Name> = vec![];
        for o in self.origins(&ep) {
            let root = head_name(o);
            let own = self.get(&root).is_some_and(|v| matches!(v.t.mode(), None | Some("mut") | Some("out")));
            if own && !matches!(ptype.mode(), Some("")) {
                // An owned local holding borrows whose origins were never
                // recorded stands for a place that is not known.
                if self.get(&root).is_some_and(|v| self.carries(&v.t.clone()))
                    && !self.places.contains_key(&root)
                    && !self.c.signature(self.i).params.iter().any(|p| &*p.0 == root)
                    && o == root
                {
                    out.push(name(&format!("?{suffix}")));
                }
                continue;
            }
            if matches!(mode, Some("mut") | Some("out")) && matches!(w, "read" | "write" | "shared" | "atomic" | "touch" | "device") {
                continue;
            }
            out.push(name(&format!("{o}{suffix}")));
        }
        Some(out)
    }
    /// The locks that the expression may reach: a borrow stands for the places it was made from.
    pub fn lock_keys(&mut self, e: &Ep) -> Vec<Name> {
        let mut x = e;
        while let K::Un(_, a) = &x.k {
            x = a;
        }
        let borrowed = self.c.i(x).ty.is_ref();
        let keys = match &x.k {
            K::Id(n) if self.behind.contains_key(n) => self.behind[n].iter().copied().collect(),
            K::Id(n) if self.get(n).is_none() || self.c.signature(self.i).params.iter().any(|p| p.0 == *n) => vec![*n],
            K::Id(_) if !borrowed => vec![],
            K::Fld(..) | K::Idx(..) if !borrowed => vec![self.lock_key(x)],
            _ => vec![],
        };
        if keys.is_empty() && borrowed && is_lock(self.c.i(x).ty.deref()) {
            self.err(e.l, "lock-order", "nothing tells which lock this is");
        }
        keys
    }
    /// The variable is a borrow of a lock from now on, besides what it was.
    pub fn stands_for(&mut self, n: Name, v: &Ep, t: &T) {
        if t.is_ref() && is_lock(t.deref()) && !self.clause {
            // Which element it is only an index tells, so two of one array do not stand in order here.
            let keys: Vec<Name> = self.lock_keys(v).iter().map(|k| lock_name(k)).collect();
            self.behind.entry(n).or_default().extend(keys);
        }
    }
    /// The name of the lock that the expression reaches.
    pub fn lock_key(&self, e: &Ep) -> Name {
        match &e.k {
            K::Fld(a, n) => {
                let t = inside(&self.c.i(a).ty);
                if t.n().is_empty() { n } else { super::joined(t.n(), n) }
            }
            K::Idx(a, _) => name(&format!("{}[]", self.lock_key(a))),
            K::Un(_, a) => self.lock_key(a),
            K::Call(f, _) if self.gives_contents(e) => match &f.k {
                K::Fld(a, _) => self.lock_key(a),
                _ => Self::txt(e),
            },
            _ => Self::txt(e),
        }
    }
    /// The method gives a borrow of what the receiver holds for its user, as `items` of a list does: its own text names
    /// no lock, so one behind the result came in as an argument of the type and is known by the place of the receiver.
    fn gives_contents(&self, e: &Ep) -> bool {
        let i = self.c.i(e);
        let Some(f) = i.func.filter(|_| i.ty.is_ref()) else { return false };
        let d = self.c.d(f);
        let owner = d.owner.and_then(|o| self.c.m(d.m).d.get(o)).map(|o| self.c.d(*o));
        let text = d.node.the("signature").one("result").map_or(String::new(), |r| r.text());
        let Some((result, "self")) = text.split_once("from") else { return false };
        let words = |g: &Name| result.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == &**g);
        owner.is_some_and(|o| o.gen_names().iter().any(words))
    }
    /// `uses of F`: what the function or type does that the parameter stands for.
    fn uses_of_argument(&mut self, c: &Call, p: Name, fx: &mut Uses) {
        let own = (p == "Self").then(|| c.own.deref().clone());
        match c.b.get(p).cloned().or(own) {
            Some(T::Gen(g)) => self.add(fx, ("of", g)),
            Some(T::Const(f)) if self.gs.contains(&f) => self.add(fx, ("of", f)),
            Some(T::Const(f)) => {
                // A generic that holds no function takes its value by its
                // bare name from the callee's module; a same-named function
                // of this module is not what was given (as in `ways`).
                let holds_fn = c.d.gens.iter().find(|q| q.0 == p).is_some_and(|q| {
                    q.1.iter().any(|b| {
                        matches!(*b, "function" | "predicate")
                            || self.c.m(c.d.m).d.get(b.split('[').next().unwrap_or(b)).is_some_and(|x| self.c.is_function_type(*x))
                    })
                });
                if holds_fn {
                    if let Some(q) = self.c.find_kind(self.m, f, "fn") {
                        for u in self.c.uses_of(q) {
                            self.add(fx, u);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    /// Waiting for a worker: the locks it takes count here.
    fn joined(&mut self, l: usize, p: Name, fx: &mut Uses) {
        self.joined_locks(l, p, fx, &mut BTreeSet::new());
    }

    /// `join F` counts as taking every lock that `F` uses and joining all that `F` joins
    /// (11.2), transitively; the locks stand in the uses of the joining function too.
    fn joined_locks(&mut self, l: usize, p: Name, fx: &mut Uses, seen: &mut BTreeSet<Name>) {
        if !seen.insert(p) {
            return;
        }
        let Some(q) = self.c.find_kind(self.m, p, "fn") else { return };
        if self.c.d(q).on.is_none() {
            self.err(l, "entry-called", format!("join of {p}"));
        }
        let uses: Vec<Use> = self.c.effects(q).iter().copied().collect();
        for (w, x) in uses {
            match w {
                "lock" => self.add(fx, (w, x)),
                "join" => self.joined_locks(l, x, fx, seen),
                _ => {}
            }
        }
    }
    /// Functions given to the library are called by it: their uses are the caller's.
    fn uses_of_functions(&mut self, c: &Call, fx: &mut Uses) {
        let (l, d) = (c.e.l, c.d.clone());
        for (g, bounds) in &d.gens {
            let Some(T::Const(f)) = c.b.get(g) else { continue };
            let Some(q) = self.c.find_kind(self.m, f, "fn") else { continue };
            let called = bounds.iter().any(|b| matches!(*b, "function" | "later" | "predicate"));
            let apart = d.uses.contains(&("of", g))
                || d.owner == Some("started")
                || matches!(d.name, "costs_of" | "code" | "arguments");
            if !called || apart {
                continue;
            }
            let mut z = self.c.uses_of(q);
            if d.owner == Some("paused") {
                z.retain(|u| u.0 == "lock");
            }
            if bounds.contains(&"predicate") && z.iter().any(|u| CHANGING.contains(&u.0)) {
                let uses: Vec<String> = z.iter().map(|u| super::expr::show_use(*u)).collect();
                let text = format!("{}: {} uses {}", d.name, self.c.d(q).name, uses.join(", "));
                self.err(l, "contract-mismatch", text);
            }
            z.into_iter().for_each(|u| self.add(fx, u));
        }
    }
    /// Nobody waits while a lock is held that others spin on, or that the outside could hold up.
    pub fn check_waits(&mut self, c: &Call, fx: &Uses, params: &[(Name, T)]) {
        let (l, d) = (c.e.l, c.d.clone());
        let n = d.name;
        if n == "wait_endless" && !self.is_endless() {
            self.err(l, "deadline-missing", "only an endless entry waits without a deadline");
        }
        let event = fx.contains(&("wait", "event"));
        if d.has("guard") && !self.c.i(c.e).guard && !self.clause {
            self.err(l, "borrow-escapes", format!("{n} stands only behind with"));
        }
        if let Some(h) = self.no_event.last().filter(|_| event) {
            let text = format!("{n} waits for the outside while {h} is held");
            self.err(l, "wait-misplaced", text);
        }
        if event || fx.contains(&("wait", "")) {
            if let Some((kind, h)) = self.no_wait.last().cloned() {
                self.err(l, kind, format!("{n} waits while {h} is held"));
            }
        }
        if fx.contains(&("switch", "")) {
            let held = self.no_event.last().map(|h| h.to_string());
            if let Some(h) = held.or_else(|| self.no_wait.last().map(|w| w.1.clone())) {
                self.err(l, "wait-misplaced", format!("{n} switches while {h} is held"));
            }
        }
        if !self.clause {
            let locks: Vec<Name> = fx.iter().filter(|u| u.0 == "lock").map(|u| u.1).collect();
            if d.has("guard") {
                self.taken = locks.clone();
            }
            locks.into_iter().for_each(|p| self.check_order(p, l));
        }
        if let Some(h) = self.spinning.last().cloned() {
            let waits = self.c.uses_of(c.f).iter().any(|u| u.0 == "wait");
            if waits && !params.iter().any(|p| p.1.to_string().contains("quiet")) {
                self.err(l, "wait-misplaced", format!("{n} waits while {h} is held"));
            }
        }
        if fx.contains(&("quiet", "")) && self.spinning.iter().any(|x| x.contains("quiet")) {
            self.err(l, "guard-twice", format!("{n} turns interrupts off for a quiet while one exists"));
        }
    }
    fn is_endless(&mut self) -> bool {
        self.d.on.is_some() && self.runs_forever(self.i)
    }
    /// An entry that says so, or whose result is `never`.
    pub fn runs_forever(&mut self, i: Di) -> bool {
        endless(&self.c.d(i)) || self.c.signature(i).result.to_string().contains("never")
    }
    /// What the call does to a declared entity.
    pub fn entity_uses(&mut self, c: &Call, fx: &Uses) {
        let Some(recv) = c.receiver.filter(|_| !self.clause) else { return };
        let (d, rn) = (c.d.clone(), Self::txt(recv));
        let head = first_part(rn);
        let local = head.split('[').next().unwrap();
        if d.has("guard") && matches!(d.owner, Some("locked" | "spin_locked" | "rw_locked")) {
            let paths = self.lock_paths(recv);
            for key in self.lock_keys(recv) {
                for pth in &paths {
                    self.uses.insert(("lock", *pth));
                    if self.c.own_place(self.i, *pth) {
                        self.own_lock(self.m, key);
                    }
                }
                let level = self.c.levels.get(&self.c.named_key(self.m, lock_name(key))).copied();
                // A lock behind a parameter or a field has no declared level;
                // its type names it, for a generic helper as for a static.
                let type_level = {
                    let mut t = self.c.i(recv).ty.clone();
                    while t.is_ref() {
                        t = t.deref().clone();
                    }
                    (matches!(t.n(), "spin_locked" | "locked") && t.args().len() > 1)
                        .then(|| t.arg(1).to_string())
                };
                if (level == Some(".unmaskable") || type_level.as_deref() == Some(".unmaskable"))
                    && d.name != "try_lock"
                {
                    self.err(c.e.l, "interrupt-deadlock", format!("{key} of level .unmaskable is only tried"));
                }
                if !fx.contains(&("lock", key)) && paths.iter().all(|pth| !fx.contains(&("lock", *pth))) {
                    self.check_order(key, c.e.l);
                }
            }
        }
        let entity = if self.get(head).is_some() { None } else { self.c.find_d(self.m, head) };
        let Some(e) = entity.map(|e| self.c.d(e)) else {
            if d.owner == Some("atomic") && self.d.on.is_none() {
                // Through a borrow, every origin of the receiver is touched:
                // a local stands for the places it was let from, a call
                // result for the argument its `from` names, a loop variable
                // for the element of its source. An origin rooted at an
                // owned place or a `&mut`/`&out` borrow is the function's
                // own or its parameter's, and needs no statement; every
                // other origin -- a `&` parameter, a static, or one that is
                // not known -- is taken up, never skipped.
                let read = matches!(&*d.name, "load" | "wake" | "wait_while");
                // A receiver built here (an owned local, a value just
                // constructed) touches nothing outside, whatever its
                // fields' origins fail to name: an unknown origin of such
                // a receiver is no place, never taken up as `?`.
                let mut base: &Ep = recv;
                loop {
                    match &base.k {
                        K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _) | K::Un(_, a) | K::Gen(a, _) | K::Try(a) => base = a,
                        _ => break,
                    }
                }
                let built_here = match &base.k {
                    K::Id(n) => self.get(n).is_some_and(|v| v.t.mode().is_none()),
                    K::Call(..) => self.c.i(base).ctor.is_some(),
                    _ => false,
                };
                for o in self.origins(recv) {
                    if built_here && (&*o == "?" || o.to_string().starts_with("?.")) {
                        continue;
                    }
                    let root = head_name(o);
                    let own = self.get(&root).is_some_and(|v| matches!(v.t.mode(), None | Some("mut") | Some("out")));
                    if own {
                        // An owned local that holds borrows but whose origins
                        // were never recorded (its type was not known to
                        // carry one) stands for places that are not known:
                        // taken up as `?`, never skipped as its own.
                        let unrecorded = self.get(&root).is_some_and(|v| self.carries(&v.t.clone()))
                            && !self.places.contains_key(&root)
                            && !self.c.signature(self.i).params.iter().any(|p| &*p.0 == root)
                            && o == root;
                        if unrecorded {
                            self.uses.insert(("atomic", name("?")));
                            self.uses.insert((if read { name("read") } else { name("write") }, name("?")));
                        }
                        continue;
                    }
                    self.uses.insert(("atomic", o));
                    self.uses.insert((if read { name("read") } else { name("write") }, o));
                }
            }
            return;
        };
        // A `per_context` guard is a lock only for guard-twice and for
        // ending before a wait (11.8): no other context can hold the
        // place while this one does, so it is no `lock` use and stands
        // in no lock order.
        if e.kind == "static" && d.has("guard") && matches!(d.owner, Some("monitor" | "durable")) {
            self.uses.insert(("lock", name(&rn.replace("[]", ""))));
            if !fx.contains(&("lock", rn)) {
                self.check_order(rn, c.e.l);
            }
        }
        if e.kind == "static" && d.has("guard") && d.owner.as_deref() == Some("per_context") && !fx.contains(&("lock", rn)) {
            self.check_order(rn, c.e.l);
        }
        match d.owner {
            Some("question" | "signed_question") => {
                self.uses.insert(self.c.canonical_use(self.m, ("ask", rn)));
            }
            Some("channel") => {
                self.uses.insert(self.c.canonical_use(self.m, ("send", rn)));
            }
            Some("register") => {
                let short: Vec<&str> = rn.split('.').take(2).collect();
                let whole = !(names_platform(recv) || e.kind == "declare");
                self.uses.insert(("device", if whole { rn } else { name(&short.join(".")) }));
            }
            _ => {}
        }
    }
    /// The lock stands after every lock that is held.
    fn check_order(&mut self, p: Name, l: usize) {
        let held = self.held.clone();
        self.check_order_held(p, l, &held);
    }
    fn check_order_held(&mut self, p: Name, l: usize, held: &[Name]) {
        // The key by type serves the order of locks; a path from a receiver
        // (or a substituted argument) takes its key here.
        let p = self.c.lock_place(self.i, p);
        let held_owned: Vec<Name> = held.iter().map(|h| self.c.lock_place(self.i, *h)).collect();
        let held: &[Name] = &held_owned;
        let new = self.c.named_key(self.m, lock_name(p));
        let level = self.c.levels.get(&new).copied();
        let rank = |v: Option<Name>| match v {
            Some(".unmaskable") => 2,
            Some(".interrupt") => 1,
            _ => 0,
        };
        if let Some(lv) = level.filter(|v| *v != ".context") {
            let of = |h: &Name| self.c.levels.get(&self.c.named_key(self.m, lock_name(h))).copied();
            if let Some(held) = held.iter().filter_map(of).find(|h| rank(Some(h)) > rank(level)) {
                let text = format!("{p} of level {lv} under a lock of level {held}");
                self.err(l, "interrupt-deadlock", text);
            }
        }
        for h in held.iter().cloned().collect::<Vec<_>>() {
            let old = self.c.named_key(self.m, lock_name(&h));
            if old != new && !(self.c.locks.contains_key(&new) && self.c.locks.contains_key(&old)) {
                let pair = (lock_name(p), lock_name(&h));
                if !self.nesting.contains(&pair) {
                    self.nesting.push(pair);
                }
            }
            if old == new {
                if !(h.contains("[]") && p.contains("[]")) {
                    // A context taken twice is guard-twice (11.8), though
                    // the static stands in the locks map like any other.
                    let per_ctx = self
                        .c
                        .find_d(self.m, head_name(p))
                        .is_some_and(|i| self.c.own_type(i).deref().n() == "per_context");
                    let kind = if per_ctx || !self.c.locks.contains_key(&new) { "guard-twice" } else { "lock-order" };
                    self.err(l, kind, format!("{} is taken while it is held", new.1));
                }
            } else if level != Some(".unmaskable") && self.c.locks.contains_key(&new) && self.c.locks.contains_key(&old) && !self.stands_after(new, old) {
                let text = format!("{} is taken while {} is held and does not stand after it", new.1, old.1);
                self.err(l, "lock-order", text);
            }
        }
    }
    /// One job of a scope, joined at the end of the scope: `join F` counts as
    /// taking every lock `F` uses (11.2), and the wait stands under whatever
    /// stood held when the scope began — the locks of guards inside the scope
    /// are already let go by then, on every way out alike.
    fn check_scope(&mut self, rec: &mut super::fun::ScopeJobs, l: usize) {
        for g in rec.jobs.clone() {
            let fname = self.c.d(g).name;
            self.uses.insert(("join", fname));
            self.uses.insert(("wait", name("")));
            let mut fx = Uses::new();
            self.joined(l, fname, &mut fx);
            for (w, x) in fx {
                if w == "lock" && !rec.reported.contains(&x) {
                    rec.reported.push(x);
                    let held = rec.held.clone();
                    self.check_order_held(x, l, &held);
                }
            }
            if let Some((kind, h)) = rec.no_wait.last().cloned() {
                let text = format!("join {fname} waits while {h} is held");
                if !rec.said.contains(&text) {
                    rec.said.push(text.clone());
                    self.err(l, kind, text);
                }
            }
            if let Some(h) = rec.spinning.last().cloned() {
                let text = format!("join {fname} waits while {h} is held");
                if !rec.said.contains(&text) {
                    rec.said.push(text.clone());
                    self.err(l, "wait-misplaced", text);
                }
            }
        }
    }
    /// Every implicit join that stands open at this line: an exit of a block
    /// (`return`, `fail`, `break`, `continue`, `?`) joins the scopes it leaves,
    /// and the end of a `with` joins its own. With `remove` the scopes from
    /// `from` are ended here and taken off the stack.
    pub fn implicit_scope_waits(&mut self, l: usize, from: usize, remove: bool) {
        let all = std::mem::take(&mut self.scope_jobs);
        let mut rest = vec![];
        for (i, mut rec) in all.into_iter().enumerate() {
            if i >= from {
                self.check_scope(&mut rec, l);
            }
            if i < from || !remove {
                rest.push(rec);
            }
        }
        self.scope_jobs = rest;
    }
    /// The end of a loop on a pool waits for its passes, under what stood held
    /// when the loop began.
    pub fn pool_wait(&mut self, l: usize, no_wait: &[(Name, String)], spinning: &[String]) {
        if let Some((kind, h)) = no_wait.last() {
            self.err(l, *kind, format!("the passes wait while {h} is held"));
        }
        if let Some(h) = spinning.last() {
            self.err(l, "wait-misplaced", format!("the passes wait while {h} is held"));
        }
    }
    fn stands_after(&self, new: (Mi, Name), old: (Mi, Name)) -> bool {
        let (mut seen, mut todo) = (BTreeSet::new(), vec![new]);
        while let Some(x) = todo.pop() {
            if seen.insert(x) {
                todo.extend(self.c.locks.get(&x).into_iter().flatten());
            }
        }
        seen.contains(&old)
    }
    /// Rules of single operations.
    pub fn check_special(&mut self, c: &Call, ar: &Args, _r: &T) {
        let (l, d) = (c.e.l, c.d.clone());
        // A key operation wants its purpose: a key of a generic purpose is no key of that purpose.
        if d.owner == Some("key") {
            if let Some(recv) = c.receiver {
                let want = self.c.signature(c.f).params.first().map(|p| p.1.deref().arg(0).clone());
                let got = self.c.i(recv).ty.deref().arg(0).clone();
                if let (Some(T::Const(w)), T::Gen(g)) = (&want, &got) {
                    if !matches!(got, T::Const(_)) {
                        self.err(l, "key-misuse", format!("self is key[{w}], got a key of {g}"));
                    }
                }
            }
        }
        let module = self.c.mod_name(&d);
        if d.name == "import" && module == "gabbro.crypto" {
            if let Some(t) = ar.last().map(|x| self.c.i(&x.1).ty.clone()) {
                if !t.is_nil() && !t.is_any() && !t.to_string().contains("secret") {
                    self.err(l, "key-misuse", t.to_string());
                }
            }
        }
        if let (Some("published"), "cursor", Some(recv)) = (d.owner, d.name, c.receiver) {
            let head = first_part(Self::txt(recv)).split('[').next().unwrap();
            if self.get(head).is_some() || self.c.find_kind(self.m, head, "static").is_none() {
                self.err(l, "borrow-escapes", format!("the way of a writer begins at a static cell, not at {}", Self::txt(recv)));
            }
        }
        if (d.owner, d.name, self.clause) == (Some("writer"), "new", false) {
            let of = format!("locked[writer[{}]]", self.d.name);
            let here = self.d.kind == "static" && self.d.node.text().replace(' ', "").contains(&of);
            if !here {
                self.err(l, "made-twice", "a `writer` is made in the first value of the static that its type names");
            }
        }
        if let (Some("question"), "ask" | "begin", Some(recv), false) = (d.owner, d.name, c.receiver, self.clause) {
            let entity = self.c.find_kind(self.m, first_part(Self::txt(recv)), "declare");
            let starts = |q: Di| rx(r"\bstart\s*:").is(&self.c.d(q).node.text());
            if entity.is_some_and(|q| starts(q) != (d.name == "begin")) {
                self.err(l, "name-unknown", format!("{} of {}", d.name, Self::txt(recv)));
            }
        }
        if module == "gabbro.code" && matches!(d.name, "load" | "build") {
            self.check_loaded(c);
        }
        if let (true, Some(T::Const(p))) = (d.name == "exchange_begin", c.b.get("P")) {
            if self.c.public_party(self.m, p) {
                self.err(l, "flow-forbidden", format!("a common key with {p}, whose level is public"));
            }
        }
    }
    /// Does the declaration state `costs steps:` and `stack:` by name?
    fn states_steps_stack(node: &crate::base::tree::Np) -> bool {
        fn walk(x: &crate::base::tree::X, costs: &mut bool, steps: &mut bool, stack: &mut bool) {
            match x {
                crate::base::tree::X::T(t) => {
                    *costs = t.t == "costs"
                        || *costs && !matches!(t.t, "requires" | "ensures" | "uses" | "on" | "decreases" | "needs");
                }
                crate::base::tree::X::N(n) => {
                    if *costs && n.n == "arguments" {
                        for a in n.all(&["argument"]) {
                            if a.c.len() > 1 && a.c[1].is(&[":"]) {
                                match a.c[0].s() {
                                    "steps" => *steps = true,
                                    "stack" => *stack = true,
                                    _ => {}
                                }
                            }
                        }
                    }
                    for c in &n.c {
                        walk(c, costs, steps, stack);
                    }
                }
            }
        }
        let (mut steps, mut stack, mut costs) = (false, false, false);
        for c in &node.c {
            walk(c, &mut costs, &mut steps, &mut stack);
        }
        steps && stack
    }
    /// Loaded code gives no functions away, and its source has a key.
    fn check_loaded(&mut self, c: &Call) {
        let l = c.e.l;
        if let Some(i) = c.b.get("I").cloned() {
            let d = i.decl().or_else(|| self.c.find_d(self.m, last_part(&i.to_string())));
            for (n, f) in d.map_or(vec![], |d| self.c.d(d).parts.clone()) {
                let r = if self.c.d(f).kind == "fn" { self.c.signature(f).result.clone() } else { T::Nil };
                if matches!(r, T::Dyn(_)) || r.decl().is_some_and(|d| self.c.d(d).kind == "type") {
                    self.err(l, "borrow-escapes", format!("{n} gives a function away"));
                }
                // A caller of a loaded interface knows no body: each function
                // states `costs steps:` and `stack:` (18.3).
                if self.c.d(f).kind == "fn" && !Self::states_steps_stack(&self.c.d(f).node) {
                    self.err(l, "contract-missing", format!("{n} states no `costs steps:, stack:`"));
                }
            }
        }
        if let Some(s) = c.b.get("S").filter(|_| c.d.name == "load").map(|s| s.to_string()) {
            if self.c.find_d(self.m, &s).is_some_and(|d| !self.c.d(d).node.text().contains("signs:")) {
                self.err(l, "declaration-argument", format!("{s} has no key"));
            }
        }
    }
    /// Results that name the device or the loan they come from.
    pub fn result_of_receiver(&mut self, c: &Call, recv: &Ep, r: T) -> T {
        let (l, d) = (c.e.l, c.d.clone());
        let t = self.c.i(recv).ty.clone();
        let z = t.deref();
        let entity = Self::txt(recv);
        let writes = matches!(d.name, "as_layout_mut" | "as_slice_mut" | "bytes_mut" | "write");
        if d.owner == Some("pages") && writes && z.n() == "lent" && z.lent_for() == ".shared" {
            let device = name(last_part(&z.arg(1).to_string()));
            if let Some(layouts) = self.c.within.get(&self.c.named_key(self.m, device)) {
                let known = c.b.values().any(|v| layouts.contains(last_part(&v.to_string())));
                if !(d.name == "as_layout_mut" && known) {
                    let text = format!("memory of {device} written as no layout of its declaration");
                    self.err(l, "device-unconfined", text);
                }
            }
        }
        if d.owner == Some("lent") && d.name == "take_back" && z.n() == "lent" && z.arg(0).n() == "offsets" {
            return r.with_args([&[slice(u("u32"))], &r.args()[1..]].concat());
        }
        if d.owner == Some("device") && d.name == "region" {
            return self.c.subst(&r, &Bound::from([("self", T::Const(entity))]));
        }
        if d.owner == Some("device") && d.name == "close" && self.moved.is_some() {
            let names = rx(&format!(r"\b(lent|region)\[.*\b{}\b", crate::base::rx::quote(entity)));
            let vars: Vec<Name> = self.vars.iter().flatten().filter(|v| names.is(&v.1.t.to_string())).map(|v| v.0).collect();
            for v in vars.into_iter().filter(|v| !self.has_moved(v)).collect::<Vec<_>>() {
                self.err(l, "type-mismatch", format!("{v} still names {entity}"));
            }
        }
        r
    }
    /// What changes with the receiver when the method is done.
    pub fn after_method(&mut self, c: &Call, recv: &Ep, r: T) -> T {
        let d = c.d.clone();
        match (d.owner, d.name) {
            (Some("optional"), "take") if !self.clause => {
                if let Some(p) = self.path(recv) {
                    self.move_away(name(&format!("{p}=none")));
                }
                r
            }
            (Some("register"), "read" | "take") => match (self.c.i(recv).register.clone(), &r) {
                (Some(bits), T::N(n, a, i, _)) => {
                    let extra = Extra { fields: Some((*bits).clone()), ..Extra::default() };
                    T::N(n, a.clone(), *i, Some(Arc::new(extra)))
                }
                _ => r,
            },
            (Some("ticket"), "wait" | "hand_over") => self.taken_back(c, recv, r),
            _ => r,
        }
    }
    /// The borrows that a kernel gives back with its ticket.
    fn taken_back(&mut self, c: &Call, recv: &Ep, r: T) -> T {
        let t = self.c.i(recv).ty.deref().clone();
        let Some(k) = self.entry_of(t.arg(0)) else { return r };
        let back = &t.args()[1..];
        let s = self.c.signature(k);
        let ns: Vec<Name> = s.params.iter().filter(|p| p.1.is_ref()).map(|p| p.0).collect();
        if back.is_empty() {
            return T::Any;
        }
        if ns.len() != back.len() {
            let text =
                format!("the ticket of {} names {} types for {} borrows", self.c.d(k).name, back.len(), ns.len());
            self.err(c.e.l, "argument-mismatch", text);
        }
        let hands_over = c.d.name == "hand_over";
        if hands_over && back.iter().any(T::is_ref) {
            self.err(c.e.l, "borrow-escapes", "hand_over of a ticket that holds a borrow");
        }
        let one = |h: &T| match (hands_over, h.n() == "moving") {
            (true, false) => self.c.mod_t("gabbro.accelerator", "moving", vec![h.clone()]),
            (false, true) => h.arg(0).clone(),
            _ => h.clone(),
        };
        let parts = ns.into_iter().zip(back.iter().map(one)).filter(|p| !p.1.is_ref()).collect();
        T::Tuple(Arc::new(parts))
    }
}

impl Sem {
    /// A party whose level is public.
    pub fn public_party(&self, m: Mi, n: &str) -> bool {
        let d = self.m(m).d.get(n).map(|d| self.d(*d));
        d.is_some_and(|d| d.kind == "declare" && rx(r":\s*party\b").is(&d.node.text()) && !rx(r"level\s*:\s*\.\s*[^p\s]").is(&d.node.text()))
    }
    pub fn system_call(&self, d: Di) -> Option<String> {
        called_name(&self.d(d))
    }
}

/// `endless: true` in the clause of an entry.
pub fn endless(d: &super::Decl) -> bool {
    let Some(s) = d.node.one("signature") else { return false };
    s.the("clauses").text().contains("endless:true")
}

fn names_platform(e: &Ep) -> bool {
    e.any(&mut |x| match &x.k {
        K::Id(n) | K::Fld(_, n) => n.contains("plat"),
        _ => false,
    })
}
