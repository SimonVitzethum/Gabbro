//! `entry.start(...)`, `.spawn`, `.dispatch`, `.indirect`, `.prepare`; and which types meet a bound.
use super::call::Given;
use super::fun::{Fail, Fun};
use super::ty::*;
use crate::base::ast::{Args, Ep, K};
use crate::base::name::Name;
use std::collections::BTreeMap;
use std::sync::Arc;

/// The bounds that satisfy a wanted bound.
pub fn implied(x: &str) -> Option<&'static [&'static str]> {
    Some(match x {
        "readable" => &["readable", "scalar", "number", "integer", "floating", "wire", "register_word", "word", "atomic_word"],
        "plain" => &[
            "plain", "readable", "scalar", "number", "integer", "floating", "wire", "zeroable", "register_word", "word",
            "atomics_only",
        ],
        "copied" => &[
            "copied", "plain", "readable", "scalar", "number", "integer", "floating", "wire", "zeroable", "register_word", "word",
            "atomics_only",
        ],
        "number" => &["number", "scalar", "integer", "floating", "register_word"],
        "scalar" => &["scalar", "register_word"],
        "integer" => &["integer", "register_word"],
        "floating" => &["floating"],
        "wire" => &["wire", "register_word"],
        "zeroable" => &["zeroable", "scalar", "number", "integer", "register_word"],
        "word" => &["word", "integer"],
        "register_value" => &["register_value", "register_word", "wire"],
        _ => return None,
    })
}

const BY_VALUE: [&str; 9] =
    ["scalar", "number", "integer", "floating", "wire", "readable", "register_word", "word", "atomic_word"];

impl Fun<'_> {
    /// Does the type meet the bound, which stands in module `m`?
    pub fn meets(&mut self, v: &T, x: Name, m: Mi) -> bool {
        if matches!(v, T::Any | T::Int | T::Float | T::Const(_)) {
            return true;
        }
        if BY_VALUE.contains(&x) && !self.label_fits && self.c.has_secret(v) {
            return false;
        }
        if let T::Gen(g) = v {
            return self.parameter_meets(g, x, m);
        }
        if let Some(i) = x.strip_prefix("fields[").and_then(|x| x.strip_suffix(']')) {
            let mut parts: Vec<T> = self.c.members(v).iter().map(|m| m.1.clone()).collect();
            parts.extend(v.element().cloned());
            return !parts.is_empty() && parts.iter().all(|p| self.meets(p, i, m));
        }
        match (v, x) {
            (T::Slice(t), "wire" | "zeroable" | "plain" | "any_bits") => return self.meets(&(**t).clone(), x, m),
            (_, "readable") if self.c.incomparable(v) => return false,
            _ => {}
        }
        match x {
            "copied" => !self.c.movable_only(v) && !v.is_mut() && !matches!(v, T::Dyn(_)),
            "plain" | "readable" => !self.c.movable_only(v) && !self.c.borrows(v) && !matches!(v, T::Dyn(_)),
            "number" => v.is_number() || matches!(v.n(), "vec" | "tile") || (v.n() == "secret" && self.meets(&v.arg(0).clone(), "number", m)),
            "scalar" => v.is_number() || (v.n() == "secret" && self.meets(&v.arg(0).clone(), "scalar", m)),
            "integer" => v.is_int() || v.n() == "vec" || (v.n() == "secret" && self.meets(&v.arg(0).clone(), "integer", m)),
            "floating" => v.is_float() || matches!(v.n(), "vec" | "tile"),
            "wire" => self.c.wire(v) && !self.c.atomic_inside(v),
            "any_bits" => self.c.any_bits(v),
            "register_value" => {
                self.c.codes(v).is_some_and(|c| c.1)
                    || self.c.wire(v)
                    || v.is_int()
                    || matches!(v.n(), "bool" | "message_target" | "device_address" | "device_part")
            }
            "zeroable" => self.zeroable(v, m),
            "atomics_only" => self.atomics_only(v),
            _ => {
                let head = x.split('[').next().unwrap();
                let tail = head.rsplit('.').next().unwrap();
                // The bound as written may be qualified (`crypto.Sealing`), and its
                // own bounds stand in the interface's module, not the caller's:
                // a unique interface of the tail name in any module is that bound.
                let iface = self
                    .c
                    .find_kind(m, head, "interface")
                    .or_else(|| self.c.find_kind(m, tail, "interface"))
                    .or_else(|| {
                        let mut found: Vec<_> = self
                            .c
                            .all_mods()
                            .filter_map(|mi| self.c.m(mi).d.get(tail).copied())
                            .filter(|d| self.c.d(*d).kind == "interface")
                            .collect();
                        found.sort_unstable();
                        found.dedup();
                        match found.len() {
                            1 => found.pop(),
                            _ => None,
                        }
                    });
                // A bound that is no interface but a declaration of the language
                // (`pub type Test[T]`, a record) is checked where it is used, by
                // unification, not here.
                let alias = iface.is_none()
                    && (self.c.find_d(m, head).is_some()
                        || self.c.find_d(m, tail).is_some()
                        || self
                            .c
                            .all_mods()
                            .any(|mi| self.c.m(mi).d.get(tail).is_some_and(|d| self.c.d(*d).kind != "interface")));
                match iface {
                    Some(d) => {
                        let all = self.c.parents(d);
                        // A core interface with no members and no parents is a word of the
                        // language (`atomic_word`, `wide[I]`), not a contract: it is met as
                        // the bare words `plain` and `copied` are, by their own rules above.
                        // A core interface with members (`Draining`, `Walk`) is a contract.
                        if self.c.d(d).parts.is_empty() && all.is_empty() && self.c.mod_name(&self.c.d(d)).starts_with("gabbro.core") {
                            return true;
                        }
                        if self.c.d(d).parts.is_empty() && !all.is_empty() {
                            return all.into_iter().all(|q| self.meets(v, self.c.d(q).name, self.c.d(q).m));
                        }
                        if self.c.implemented.get(&self.c.owner_key(v)).is_some_and(|i| i.contains(x) || i.contains(tail)) {
                            return true;
                        }
                        // The language's own sources meet their interface by
                        // construction, with no `implement` to find (as
                        // `interface_arguments` knows).
                        if v.n() == "passes" && tail == "Walk" || v.n() == "drain" && tail == "Sequence" {
                            return true;
                        }
                        let dm = self.c.d(d).m;
                        let all: Vec<_> = self.c.for_all.iter().filter(|a| a.0 == x || a.0 == tail).map(|a| a.1.clone()).collect();
                        v.n() != "vec" && all.into_iter().any(|b| b.into_iter().all(|b| self.meets(v, b, dm)))
                    }
                    // No interface and no declaration of that name stands anywhere.
                    // A capitalised name is an interface name: met by nothing. A
                    // lowercase word is a bound word of the language (`small`), met
                    // as the classes are.
                    None => {
                        alias
                            || super::typ::is_class(tail)
                            || !tail.bytes().next().is_some_and(|c| c.is_ascii_uppercase())
                    }
                }
            }
        }
    }
    fn parameter_meets(&mut self, g: Name, x: Name, m: Mi) -> bool {
        let mut bounds = self.bounds(g).to_vec();
        for b in bounds.clone() {
            if let Some(i) = self.c.find_kind(self.m, b.split('[').next().unwrap(), "interface") {
                bounds.extend(self.c.d(i).node.all(&["name_type"]).map(|t| crate::base::name::name(&t.text())));
                for q in self.c.parents(i) {
                    bounds.push(self.c.d(q).name);
                    bounds.extend(self.c.d(q).node.all(&["name_type"]).map(|t| crate::base::name::name(&t.text())));
                }
            }
        }
        if x == "type" || bounds.iter().any(|b| b.split('[').next().unwrap().trim() == x) {
            return true;
        }
        match implied(x) {
            Some(by) => bounds.iter().any(|b| by.contains(b)),
            // A parameter meets an interface it does not name only where no such
            // interface stands; a word of the language (`small`) is met by any
            // parameter, as a class is met by any type.
            None => {
                let head = x.split('[').next().unwrap();
                !(self.c.find_kind(m, head, "interface").is_some() || self.c.find_kind(self.m, head, "interface").is_some())
            }
        }
    }
    /// Atomics, and arrays and records of them.
    fn atomics_only(&mut self, v: &T) -> bool {
        match v {
            T::Array(_, t) => self.atomics_only(t),
            _ if matches!(v.n(), "atomic" | "tally") => true,
            _ => v.decl().is_some_and(|d| self.c.d(d).kind == "record") && !self.c.members(v).is_empty() && self.c.members(v).iter().all(|(_, t)| self.atomics_only(t)),
        }
    }
    fn zeroable(&mut self, v: &T, m: Mi) -> bool {
        if let T::Array(_, t) = v {
            return self.meets(&(**t).clone(), "zeroable", m);
        }
        if let T::N(_, _, _, Some(x)) = v {
            if x.range.clone().is_some_and(|r| !self.from_zero(&r)) {
                return false;
            }
        }
        if v.is_number() || matches!(v.n(), "bool" | "inverted" | "device_address" | "device_part") {
            return true;
        }
        if matches!(v.n(), "le" | "be" | "atomic" | "units" | "secret" | "vec") {
            return v.args().iter().filter(|t| !matches!(t, T::Const(_))).all(|t| self.meets(t, "zeroable", m));
        }
        if v.n() == "optional" {
            return matches!(v.arg(0).n(), "device_address" | "device_part");
        }
        let Some(d) = v.decl().map(|d| self.c.d(d)) else { return false };
        matches!(d.kind, "record" | "layout")
            && !d.has("opaque")
            && !has_invariant(&d)
            && self.c.members(v).iter().all(|(_, t)| self.meets(t, "zeroable", m))
    }
    fn from_zero(&mut self, (r, m): &(crate::base::tree::Np, Mi)) -> bool {
        let text = r.text();
        let low = text.split("..").next().unwrap().to_string();
        low.is_empty() || low.starts_with('-') || &*self.c.value_of(Some(*m), &low) == "0"
    }
    /// `scope.start(entry, arguments)`: a worker that ends before the scope does.
    pub fn scoped_start(&mut self, e: &Ep, f: &Ep, ar: &Args, fail: Fail) -> Option<T> {
        let K::Fld(scope, "start_job") = &f.k else { return None };
        if self.get(scope.id()?)?.t.deref().n() != "job_scope" {
            return None;
        }
        self.ex_place(scope);
        let entry = ar.first()?.1.id()?;
        let g = self.c.find_kind(self.m, entry, "fn")?;
        self.scoped = true;
        let r = self.derived(e, g, "start", &ar[1..].to_vec(), fail);
        self.scoped = false;
        // The scope joins this job when it ends; remember it there.
        if let Some(name) = scope.id() {
            if let Some(rec) = self.scope_jobs.iter_mut().rev().find(|rec| rec.name == name) {
                rec.jobs.push(g);
            }
        }
        Some(r)
    }
    pub fn derived(&mut self, e: &Ep, f: Di, n: Name, ar: &Args, fail: Fail) -> T {
        let (l, d) = (e.l, self.c.d(f));
        let s = self.c.signature(f);
        let info = self.c.i_mut(e);
        (info.func, info.derived) = (Some(f), Some(n));
        let kinds: &[&str] = match n {
            "start" => &["worker"],
            "spawn" => &["task"],
            "dispatch" | "run" => &["grid", "batch"],
            "indirect" => &["grid"],
            "prepare" => &[],
            _ => {
                self.err(l, "name-unknown", format!("{}.{n}", d.name));
                return T::Any;
            }
        };
        let on = d.on.as_ref().and_then(|o| o.call().map_or(o, |c| c.0).id()).unwrap_or("");
        if !kinds.is_empty() && !kinds.contains(&on) {
            let kinds = kinds.join(" or ");
            self.err(l, "entry-called", format!("{}.{n}: {} is not on {kinds}", d.name, d.name));
        }
        // A type parameter without a bound may stand for a borrow.
        let open = |t: &T| d.gens.iter().any(|g| g.1 == ["type"] && t.mentions(g.0));
        let borrows = s.params.iter().any(|p| self.c.borrows(&p.1) || open(&p.1));
        let not_started = self.c.core_t("NotStarted", vec![T::Const(d.name)]);
        let started = self.c.core_t("started", vec![T::Const(d.name)]);
        let mut params = s.params.clone();
        let mut ar = ar.clone();
        let result = match n {
            "prepare" => {
                if borrows {
                    self.err(l, "borrow-escapes", format!("{}.{n} of a borrow", d.name));
                }
                if !s.result.is_never() {
                    self.err(l, "type-mismatch", format!("{} returns", d.name));
                }
                let (pages, run) = (self.c.core_t("pages", vec![]), self.c.core_t("execution", vec![]));
                params.push(("stack", self.c.core_t("own", vec![pages])));
                self.c.core_t("own", vec![run])
            }
            "start" | "spawn" => {
                if n == "start" && self.scoped && super::order::endless(&d) && !self.runs_forever(self.i) {
                    self.err(l, "deadline-missing", format!("{} is endless and is waited for here", d.name));
                }
                if !self.scoped && borrows {
                    self.err(l, "borrow-escapes", format!("{}.{n} of a borrow", d.name));
                    return T::Any;
                }
                if self.scoped && n == "start" && !(s.result.is_unit() && d.error.is_none()) {
                    self.err(l, "type-mismatch", format!("nobody takes the result or failure of {} here", d.name));
                }
                if n == "spawn" && !ar.is_empty() {
                    self.ex(&ar.remove(0).1, &T::Any);
                }
                self.uses.insert(("start", d.name));
                if self.scoped && n == "start" { unit() } else { started }
            }
            _ => {
                self.queue_arguments(d.name, n, &mut ar, l);
                if matches!(n, "dispatch" | "run") {
                    self.dispatch_args(&ar);
                }
                self.c.mod_t("gabbro.accelerator", "ticket", vec![T::Const(d.name)])
            }
        };
        (self.c.dispatching, self.c.running) = (matches!(n, "dispatch" | "run"), n == "run");
        let mut b = Bound::new();
        for (g, z) in d.gens.iter().zip(self.instance.take().iter().flat_map(|x| x.iter())) {
            let t = self.c.argument(z, self.m, &self.gs, None);
            b.insert(g.0, t);
        }
        let given = Given { what: d.name.into(), params: &params, ctor: false, to_level: None, strip: false };
        let was_borrow = self.borrow_take;
        self.borrow_take = true;
        let named = self.arguments(&given, &ar, l, &mut b);
        self.borrow_take = was_borrow;
        (self.c.dispatching, self.c.running) = (false, false);
        // What ends in any case comes back with no error.
        let holds = n != "run" && ar.iter().any(|x| self.c.linear(&self.c.i(&x.1).ty));
        let info = self.c.i_mut(e);
        (info.bound, info.named, info.holds) = (Some(Arc::new(b)), Some(Arc::new(named)), holds);
        if n == "indirect" {
            return unit();
        }
        let (result, error) = match n {
            "dispatch" => self.ticket(f, &params, &ar, result, not_started),
            "run" => {
                self.uses.insert(("wait", "event"));
                let (ticket, _) = self.ticket(f, &params, &ar, result, not_started);
                let held = ticket.args()[1..].iter().cloned();
                let borrowed = params.iter().filter(|p| p.1.is_ref()).map(|p| p.0);
                let back: Vec<_> = borrowed.zip(held).filter(|x| !x.1.is_ref()).collect();
                let failed = self.c.core_t("Failed", vec![]);
                (if back.is_empty() { unit() } else { T::Tuple(back.into()) }, failed)
            }
            _ => (result, not_started),
        };
        self.c.i_mut(e).error = error;
        if fail == Fail::Nobody {
            self.err(l, "failure-unhandled", format!("{}.{n}", d.name));
        }
        result
    }
    /// A loan given behind a borrow to work of an accelerator is named:
    /// `uses dispatch xs` (19.3). The queue and the deadline are already
    /// taken out; what stands is what the work is given. Only a borrow
    /// parameter's place counts: a loan of this function's own stays
    /// here, and its caller sees none of it.
    fn dispatch_args(&mut self, ar: &Args) {
        fn root_of(a: &Ep) -> Option<Name> {
            match &a.k {
                K::Un(_, x) | K::Fld(x, _) | K::Idx(x, _) | K::Gen(x, _) | K::Try(x) => root_of(x),
                _ => a.id(),
            }
        }
        let params = self.c.signature(self.i).params.clone();
        for (_, a) in ar.iter() {
            let Some(root) = root_of(a) else { continue };
            if params.iter().any(|p| p.0 == root && p.1.is_ref()) {
                self.uses.insert(("dispatch", root));
            }
        }
    }
    /// `dispatch` names its queue first, `indirect` the place of its size.
    fn queue_arguments(&mut self, f: Name, n: Name, ar: &mut Args, l: usize) {
        if n == "run" {
            let until = ar.iter().position(|x| x.0 == Some("until"));
            match until {
                Some(i) => {
                    let t = self.ex(&ar.remove(i).1, &T::Nil);
                    if t.deref().n() != "deadline" {
                        self.err(l, "type-mismatch", format!("until: {t}"));
                    }
                }
                None => self.err(l, "deadline-missing", format!("{f}.run: until is missing")),
            }
        }
        if n != "indirect" {
            if ar.is_empty() {
                return;
            }
            let q = self.ex(&ar.remove(0).1, &T::Nil);
            let q = if q.deref().n() == "own" { q.deref().arg(0) } else { q.deref() };
            if q.n() != "queue" {
                self.err(l, "type-mismatch", format!("{n} into {q}"));
            }
            return;
        }
        let (groups, rest): (Args, Args) = ar.drain(..).partition(|x| x.0 == Some("groups"));
        *ar = rest;
        self.named_before = true;
        if groups.len() != 1 {
            self.err(l, "argument-mismatch", format!("{f}.indirect: groups"));
            return;
        }
        let q = self.ex(&groups[0].1, &T::Nil);
        let shown = q.deref().to_string();
        let fits = shown.strip_suffix("atomic[u32]").is_some_and(|r| r.is_empty() || r.ends_with(']'));
        if !fits {
            self.err(l, "type-mismatch", format!("groups: {q}"));
        }
    }
    /// The ticket names the borrows it holds.
    fn ticket(&mut self, f: Di, params: &Fields, ar: &Args, ticket: T, error: T) -> (T, T) {
        let mut given: BTreeMap<Name, T> = BTreeMap::new();
        let mut i = 0;
        for (n, x) in ar {
            let n = n.or_else(|| {
                i += 1;
                params.get(i - 1).map(|p| p.0)
            });
            given.insert(n.unwrap_or(""), self.c.i(x).ty.clone());
        }
        self.c.dispatched.insert((self.c.d(f).m, self.c.d(f).name), f);
        let held: Vec<T> = params
            .iter()
            .filter(|p| p.1.is_ref())
            .map(|p| given.get(p.0).filter(|t| !t.is_nil()).cloned().unwrap_or(T::Any))
            .collect();
        let inside = |h: &T| if h.n() == "moving" { h.arg(0).clone() } else { h.clone() };
        let own = ticket.arg(0).clone();
        let held_by = held.iter().map(inside);
        let ticket = ticket.with_args([own.clone()].into_iter().chain(held_by).collect());
        (ticket, error.with_args([own].into_iter().chain(held).collect()))
    }
}
pub fn has_invariant(d: &super::Decl) -> bool {
    d.node.all(&["member", "place"]).any(|m| m.c[0].is(&["invariant"]))
}
