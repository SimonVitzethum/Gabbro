//! What stands behind a dot: fields, methods, entities of modules and platforms.
use super::fun::{Fun, Place};
use super::ty::*;
use super::Named;
use crate::base::ast::{Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::base::tree::Np;
use std::sync::Arc;

/// The owners that methods of any number, value or place have.
const GENERAL: [&str; 4] = ["integer", "value", "place", "atomic"];

impl Fun<'_> {
    fn method_of(&self, t: &T, n: Name) -> Option<Di> {
        self.c.method_at(self.c.owner_key(t), n)
    }
    /// A method that every core type has, by its name in the core.
    fn method_named(&self, owner: Name, n: Name) -> Option<Di> {
        self.c.method_at((self.c.core, owner), n)
    }
    /// The method of a value of this type, with the type it was found for.
    pub fn method(&mut self, t: &T, n: Name) -> Option<(Di, T)> {
        let mut now = t.clone();
        for _ in 0..6 {
            now = now.deref().clone();
            let next = match &now {
                T::Nil | T::Any => return None,
                T::Gen(g) => {
                    let own = self.method_of_parameter(g, n).map(|d| (d, now.clone()));
                    return own.or_else(|| self.for_every(&now, n));
                }
                T::Dyn(i) => return i.decl().and_then(|i| self.c.d(i).part(n)).map(|d| (d, now.clone())),
                T::Slice(_) | T::Array(..) => return self.found((self.c.core, "slice"), n, now.clone()).or_else(|| self.general(t, n)),
                _ => match self.method_of_named(&now, n) {
                    Ok(found) => return found,
                    Err(next) => next,
                },
            };
            match next {
                Some(t) => now = t,
                None => break,
            }
        }
        self.general(t, n)
    }
    fn general(&mut self, t: &T, n: Name) -> Option<(Di, T)> {
        let own = ["place", "value"].iter().find_map(|o| self.method_named(o, n));
        own.map(|d| (d, t.clone())).or_else(|| self.for_every(&t.deref().clone(), n))
    }
    /// A function that one `implement` gives to every type of a bound, if this type meets it.
    fn for_every(&mut self, t: &T, n: Name) -> Option<(Di, T)> {
        let all: std::collections::BTreeMap<Name, Di> = self.c.for_all.iter().map(|x| (x.0, x.2)).collect();
        for (x, i) in all {
            let d = self.c.d(i);
            let Some(f) = d.part(n) else { continue };
            if !self.c.mod_name(&d).starts_with("gabbro.core") && (self.meets(t, x, d.m) || self.meets_one(t, i)) && self.walks_as(t, i) {
                if !self.is_in_sight(i, t) {
                    self.err(self.line, "name-unknown", format!("{n} of {t}: no use of {}", self.c.mod_name(&d)));
                }
                let given = self.interface_arguments(t, d.name);
                self.c.k(f).given = d.gen_names().into_iter().zip(given).collect();
                return Some((f, t.clone()));
            }
        }
        None
    }
    /// Does a type parameter have the bounds of an implementation for all types with them?
    fn meets_one(&mut self, t: &T, i: Di) -> bool {
        let all: Vec<_> = self.c.for_all.iter().filter(|a| a.2 == i).map(|a| a.1.clone()).collect();
        matches!(t, T::Gen(_)) && all.into_iter().any(|b| b.into_iter().all(|b| self.meets(t, b, self.m)))
    }
    /// `meets` leaves the interfaces of the language to the compiler; a source of a loop shows by its element that it is one.
    fn walks_as(&mut self, t: &T, i: Di) -> bool {
        let sources: Vec<Name> = self.c.parents(i).into_iter().map(|q| self.c.d(q).name).collect();
        let sources = sources.into_iter().filter(|q| matches!(*q, "Walk" | "Sequence" | "Draining"));
        sources.collect::<Vec<_>>().into_iter().all(|q| !self.interface_arguments(t, q).is_empty())
    }
    /// The functions of an interface are found where the file names its module or something of it, in its own module, and
    /// where the module of the type implements it.
    fn is_in_sight(&self, i: Di, t: &T) -> bool {
        let d = self.c.d(i);
        let (own, of) = (self.c.m(self.m), self.c.m(d.m).name);
        let named = |p: &Vec<Name>| {
            let p = p.join(".");
            let p = p.strip_prefix("std.linux.").map_or(p.clone(), |r| format!("std.{r}"));
            let of = of.strip_prefix("std.linux.").map_or(of.to_string(), |r| format!("std.{r}"));
            p == of || p.starts_with(&format!("{of}."))
        };
        let with_type = || {
            let m = t.decl().map(|x| self.c.d(x).m);
            self.c.impls.iter().any(|x| x.interface == d.name && x.target == t.n() && Some(x.m) == m)
        };
        // The holes of a text find how a value is printed by themselves.
        d.name == "Printed" || d.m == self.m || self.c.m(d.m).is_language() || own.uses.iter().any(|u| named(&u.1)) || with_type()
    }
    fn found(&mut self, owner: (Mi, Name), n: Name, t: T) -> Option<(Di, T)> {
        let d = self.c.method_at(owner, n)?;
        if !self.c.m(self.m).is_std() {
            let mut from = self.c.origins.get(&(owner, n)).cloned().unwrap_or_default();
            if self.c.d(d).implements.is_none() {
                from.insert("the type");
            }
            if let Some(i) = self.c.d(d).implements.filter(|i| !self.is_in_sight(*i, &t)) {
                let of = self.c.mod_name(&self.c.d(i));
                self.err(self.line, "name-unknown", format!("{n} of {t}: no use of {of}"));
            }
            if from.len() > 1 {
                let from: Vec<Name> = from.into_iter().collect();
                self.err(self.line, "name-ambiguous", format!("{}.{n}: {}", owner.1, from.join(", ")));
            }
        }
        Some((d, t))
    }
    /// The method, or the type to look in next.
    #[allow(clippy::type_complexity)]
    fn method_of_named(&mut self, t: &T, n: Name) -> Result<Option<(Di, T)>, Option<T>> {
        let (nm, first) = (t.n(), t.arg(0));
        if nm == "Self" {
            if let Some(i) = self.d.interface {
                let more = self.c.parents(i).into_iter().find_map(|q| self.c.d(q).part(n));
                return Ok(self.c.d(i).part(n).or(more).map(|d| (d, t.clone())));
            }
        }
        if nm == "driver" {
            if let Some(d) = first.decl().and_then(|i| self.c.d(i).part(n)) {
                return Ok(Some((d, t.clone())));
            }
        }
        if nm == "own" && matches!(first, T::N(..)) {
            if let Some(f) = self.method_of(first, n) {
                let takes_owner = self.c.signature(f).params.first().is_some_and(|p| p.1.n() == "own");
                if takes_owner {
                    return Ok(Some((f, t.clone())));
                }
            }
        }
        if let Some(f) = self.found(self.c.owner_key(t), n, t.clone()) {
            return Ok(Some(f));
        }
        // A function that the interface writes itself and the type leaves to it.
        for i in self.c.given_by.get(&self.c.owner_key(t)).cloned().unwrap_or_default() {
            let d = self.c.d(i);
            if let Some(f) = d.part(n).filter(|f| self.c.d(*f).body.is_some()) {
                if !self.is_in_sight(i, t) {
                    self.err(self.line, "name-unknown", format!("{n} of {t}: no use of {}", self.c.mod_name(&d)));
                }
                let given = self.interface_arguments(t, d.name);
                self.c.k(f).given = d.gen_names().into_iter().zip(given).collect();
                return Ok(Some((f, t.clone())));
            }
        }
        if let Some(i) = t.decl().map(|d| self.c.d(d)).filter(|d| d.kind == "interface") {
            if let Some(d) = i.part(n) {
                return Ok(Some((d, t.clone())));
            }
        }
        if nm == "secret" && !t.args().is_empty() {
            // what a program implements reads its value, and a labelled one is not handed to it
            let own = self.method_of(first, n).is_some_and(|d| self.c.d(d).implements.is_some());
            return if own { Ok(None) } else { Err(Some(first.clone())) };
        }
        if is_number(nm) || nm == "vec" {
            if let Some(d) = self.method_named("integer", n) {
                return Ok(Some((d, t.clone())));
            }
        }
        let holder = matches!(nm, "own" | "lent" | "smooth") && !t.args().is_empty();
        if holder || nm == "common" && first.n() != "pages" && n != "replace" {
            return Err(Some(first.clone()));
        }
        Err((nm == "pages").then(|| slice(u("u8"))))
    }
    /// The interface that a bound names; behind `std.core` the module of the same name.
    fn interface_of(&mut self, bound: Name) -> Option<Di> {
        let b = bound.split('[').next().unwrap().trim();
        let i = self.c.find_d(self.m, b).or_else(|| {
            // `crypto.Sealing`: the interface in the module it names.
            let (head, tail) = b.trim().rsplit_once('.')?;
            for cand in [format!("gabbro.{head}"), head.to_string(), format!("std.{head}")] {
                if let Some(mm) = self.c.module_named(&cand) {
                    if let Some(d) = self.c.find_kind(mm, tail, "interface") {
                        return Some(d);
                    }
                }
            }
            None
        })?;
        let d = self.c.d(i);
        let hidden = self.c.m(self.m).is_language() && d.m == self.c.core;
        (d.kind == "interface" && !(hidden && self.c.module_named(&format!("gabbro.{b}")).is_some())).then_some(i)
    }
    fn method_of_parameter(&mut self, g: Name, n: Name) -> Option<Di> {
        let bounds = self.bounds(g).to_vec();
        let mut with: Vec<(Name, Di, Di)> = vec![];
        for b in bounds {
            if let Some(i) = self.interface_of(b) {
                if let Some(f) = self.c.d(i).part(n) {
                    with.push((b, i, f));
                }
                for q in self.c.parents(i) {
                    if let Some(f) = self.c.d(q).part(n).filter(|f| !with.iter().any(|x| x.2 == *f)) {
                        with.push((self.c.d(q).name, q, f));
                    }
                }
            }
        }
        if with.iter().any(|x| x.0 != with[0].0) {
            let names: Vec<Name> = with.iter().map(|x| x.0).collect();
            self.err(self.line, "name-ambiguous", format!("{n}: {}", names.join(", ")));
        }
        for (bound, i, f) in with {
            if self.c.d(f).kind == "fn" {
                let words = rx(r"[\w.]+").all(bound);
                let given = words[1..].iter().map(|z| match name(z.g(0)) {
                    z if self.gs.contains(&z) || z.contains('.') => T::Gen(z),
                    _ => T::Any,
                });
                let mut given: Vec<T> = given.collect();
                let names = self.c.d(i).gen_names();
                if given.is_empty() {
                    given = names.iter().map(|n| T::Gen(super::joined(g, n))).collect();
                }
                self.c.k(f).given = names.into_iter().zip(given).collect();
                return Some(f);
            }
        }
        GENERAL.iter().find_map(|o| self.method_named(o, n))
    }
    /// The result of a method with the arguments of the type it was found for.
    pub fn result_for(&mut self, f: Di, t: &T) -> T {
        let s = self.c.signature(f);
        let mut b = Bound::new();
        if let Some((_, p)) = s.params.first().filter(|p| p.0 == "self") {
            self.c.unify(p.deref(), t.deref(), &mut b);
        }
        let d = self.c.d(f);
        self.add_associated(&d.gens.clone(), d.m, &mut b);
        self.c.subst(&s.result, &b)
    }
    pub fn field(&mut self, e: &Ep, place: Place) -> T {
        let K::Fld(b, n) = &e.k else { unreachable!() };
        let (n, l) = (*n, e.l);
        self.line = l;
        let t = self.ex_place(b);
        if let Some(f) = t.extra().and_then(|x| x.fields.as_ref()).and_then(|f| f.get(n)) {
            return self.lift(f).clone();
        }
        match &t {
            T::Any => return T::Any,
            T::Gen(g) => {
                for bound in self.bounds(g).to_vec() {
                    let iface = self.interface_of(bound).or_else(|| {
                        // `A: crypto.Sealing`: the bound names the interface
                        // by its module; find it by that last module name.
                        let last = bound.rsplit('.').next().unwrap_or("");
                        let head = bound.split('.').next().unwrap_or("");
                        (0..self.c.decls.len() as u32).map(Di).find(|di| {
                            let d = self.c.d(*di);
                            d.kind == "interface" && &*d.name == last
                                && (head == last || self.c.m(d.m).name.rsplit('.').next() == Some(head))
                        })
                    });
                    if let Some(p) = iface.and_then(|i| self.c.d(i).part(n)) {
                        if self.c.d(p).kind == "fn" {
                            return self.method_of_parameter(g, n).map_or(T::Any, |f| T::Method(f, b.clone(), Arc::new(t.clone())));
                        }
                        // A constant of the interface bound, `A.KEY` for
                        // `A: Sealing`: its value stands in the length text
                        // until the call binds `A`, where it is put in.
                        let own = self.c.d(p).node.one("type").is_some_and(|t| t.text() == "Self");
                        return if own { T::Gen(g) } else { usize_() };
                    }
                }
            }
            T::Param(g) => {
                for bound in self.bounds(g).to_vec() {
                    if let Some(p) = self.interface_of(bound).and_then(|i| self.c.d(i).part(n)) {
                        if self.c.d(p).kind == "fn" {
                            return self.method_of_parameter(g, n).map_or(T::Any, |f| T::Method(f, b.clone(), Arc::new(t.clone())));
                        }
                        // A constant of the type itself, `T.ZERO`, or a number.
                        let own = self.c.d(p).node.one("type").is_some_and(|t| t.text() == "Self");
                        return if own { T::Gen(g) } else { usize_() };
                    }
                }
            }
            T::Mod(m) => {
                let t = self.in_module(*m, n, l);
                // `other.box` given by value stands where the static itself stands.
                if place == Place::Value && !self.clause && self.c.movable_only(&t) {
                    if let Some(&si) = self.c.m(*m).d.get(n) {
                        let d = self.c.d(si);
                        if matches!(d.kind, "static" | "const") {
                            self.err(l, "used-after-move", format!("{}: a static {t} is borrowed, never given by value", Self::txt(e)));
                        }
                    }
                }
                return t;
            }
            T::Platform(p) => {
                let p = self.c.d(*p);
                return match p.part(n) {
                    Some(f) => self.entity(f),
                    None => self.unknown(l, format!("role {n} of {}", p.name)),
                };
            }
            T::Ctor(d) => return self.of_type(*d, n, e),
            T::Word(_) => return self.unknown(l, Self::txt(e).to_string()),
            T::Fn(d) => return T::Entry(*d, n),
            T::With(f, given) => {
                if let T::Fn(d) = &**f {
                    self.instance = Some(given.clone());
                    return T::Entry(*d, n);
                }
            }
            T::Tuple(parts) => {
                let Some((_, y)) = parts.iter().find(|p| p.0 == n) else {
                    return self.unknown(l, format!("part {n} of {t}"));
                };
                if place == Place::Value {
                    self.take(e, y);
                }
                return y.clone();
            }
            _ => {}
        }
        self.bits_of_place(b);
        if n == "arguments" && t.deref().n() == "NotStarted" {
            if let Some(t) = self.arguments_back(t.deref()) {
                return t;
            }
        }
        self.member(e, b, n, t, place)
    }
    fn unknown(&mut self, l: usize, text: String) -> T {
        self.err(l, "name-unknown", text);
        T::Any
    }
    fn in_module(&mut self, m: Mi, n: Name, l: usize) -> T {
        let module = self.c.m(m).name;
        let Some(d) = self.c.m(m).d.get(n).copied() else {
            return self.unknown(l, format!("{n} in module {module}"));
        };
        let dcl = self.c.d(d);
        let hidden = if m != self.m {
            !self.c.visible_to(&dcl, self.m)
        } else if self.c.facing {
            !(dcl.public && !dcl.folder_pub)
        } else {
            false
        };
        if hidden {
            self.err(l, "access-private", format!("{module}.{n}"));
        }
        self.entity(d)
    }
    /// `Type.name`: a case, or a function of the type.
    fn of_type(&mut self, i: Di, n: Name, e: &Ep) -> T {
        let d = self.c.d(i);
        if d.kind == "union" {
            let case = self.c.case(i, n);
            if case.is_none() {
                if let Some(f) = self.c.method_at((d.m, d.name), n) {
                    return T::Fn(f);
                }
                self.err(e.l, "name-unknown", format!("{}.{n}", d.name));
            }
            return if case.is_some_and(|f| !f.is_empty()) { T::Case(i, n) } else { n_of(d.name, vec![], Some(i)) };
        }
        match self.c.method_at((d.m, d.name), n) {
            Some(f) => T::Fn(f),
            None => self.unknown(e.l, Self::txt(e).to_string()),
        }
    }
    /// In a clause of a record or layout a field is named alone: its bits are known from the declaration.
    fn bits_of_place(&mut self, b: &Ep) {
        let Some(n) = b.id().filter(|_| matches!(self.d.kind, "record" | "layout")) else { return };
        if self.c.i(b).register.is_some() {
            return;
        }
        let d = self.d.clone();
        let named = |z: &&Np| z.names().first() == Some(&n) && z.one("place").is_some();
        let place = d.node.all(&["place"]).find(named).cloned();
        if let Some(z) = place {
            let bits = self.bit_fields_in(&z, d.m, &d.gen_names(), &Bound::new());
            self.c.i_mut(b).register = Some(bits);
        }
    }
    fn bit_fields_in(&mut self, place: &Np, m: Mi, gs: &[Name], b: &Bound) -> Arc<Bound> {
        let one = |y: &Np| {
            let t = self.c.typ(y.the("type"), m, gs, None);
            (y.names()[0], self.c.subst(&t, b))
        };
        Arc::new(place.all(&["place"]).map(one).collect())
    }
    /// The arguments that a worker which did not start gives back.
    fn arguments_back(&mut self, t: &T) -> Option<T> {
        if t.args().len() < 2 {
            return None;
        }
        let k = self.entry_of(t.arg(0))?;
        let mut back = t.args()[1..].iter();
        let s = self.c.signature(k);
        let part = |(n, q): &(Name, T)| {
            let q = if q.is_ref() { back.next().unwrap_or(q) } else { q };
            (*n, q.clone())
        };
        Some(T::Tuple(Arc::new(s.params.iter().map(part).collect())))
    }
    /// The entry that a constant names, here or where it was dispatched.
    pub fn entry_of(&mut self, k: &T) -> Option<Di> {
        let n = name(&k.to_string());
        match self.c.find(self.m, n) {
            Some(Named::D(d)) => Some(d),
            Some(Named::M(_)) => None,
            // Dispatched under one name in several modules: only a single one is meant.
            None => {
                let mut all = self.c.dispatched.iter().filter(|((_, k), _)| *k == n).map(|(_, v)| *v);
                let f = all.next();
                if all.next().is_some() { None } else { f }
            }
        }
    }
    fn member(&mut self, e: &Ep, b: &Ep, n: Name, mut t: T, place: Place) -> T {
        let l = e.l;
        let mut q = t.deref().clone();
        let mut shared = self.c.i(b).shared;
        if q.n() == "exposed" {
            shared = true;
            self.c.i_mut(b).shared = true;
            q = q.arg(0).clone();
            t = borrow(if t.is_mut() { "mut" } else { "" }, q.clone());
        }
        if shared {
            self.c.i_mut(e).shared = true;
        }
        for _ in 0..8 {
            q = q.deref().clone();
            if matches!(q, T::Any | T::Nil) {
                return T::Any;
            }
            let register = self.c.i(b).register.clone();
            if q.n() == "register" {
                if let Some(f) = register.as_ref().and_then(|r| r.get(n)) {
                    return self.c.core_t("register", vec![f.clone(), q.arg(1).clone()]);
                }
                break;
            }
            if let Some(r) = self.declared_member(e, b, n, &q, place) {
                return r;
            }
            if let Some(f) = register.as_ref().and_then(|r| r.get(n)) {
                if q.is_int() || matches!(q.n(), "le" | "be") {
                    return f.clone();
                }
            }
            if q.n() == "lent" && q.lent_for() == ".shared" && !(&*n == "len" && q.arg(0).n() == "pages") {
                self.c.i_mut(e).shared = true;
            }
            if q.n() == "region" && q.args().len() > 1 && self.method(&q, n).is_none() {
                self.c.i_mut(b).device = Some(name(&q.arg(1).to_string()));
                q = q.arg(0).clone();
                continue;
            }
            let holder = matches!(
                q.n(),
                "own" | "lent" | "common" | "device" | "smooth" | "flat" | "secret"
            );
            if !holder || q.args().is_empty() {
                break;
            }
            if self.method(&q, n).is_some_and(|f| self.c.d(f.0).has("field")) {
                break;
            }
            q = q.arg(0).clone();
        }
        if let Some((f, st)) = self.method(&t, n) {
            let of = self.c.d(f);
            let far = self.c.facing || of.m != self.m;
            let hidden = if of.m != self.m {
                !self.c.visible_to(&of, self.m)
            } else if self.c.facing {
                !(of.public && !of.folder_pub)
            } else {
                false
            };
            if far && hidden && of.interface.is_none() && of.implements.is_none() && !self.c.m(of.m).is_language() {
                self.err(l, "access-private", format!("{}.{n}", of.owner.unwrap_or("")));
            }
            if of.has("field") {
                return self.result_for(f, &st);
            }
            return T::Method(f, b.clone(), Arc::new(st));
        }
        if matches!(q.n(), "link" | "pending" | "ray_pipeline" | "pipeline") {
            return T::Session(n, b.clone(), Arc::new(q));
        }
        if q.n() == "Module" && !q.args().is_empty() {
            let interface = T::Dyn(Arc::new(q.arg(0).clone()));
            if let Some((f, _)) = self.method(&interface, n) {
                if !self.called.contains(n) {
                    self.err(l, "borrow-stored", format!("{n} leads into a module"));
                    return T::Any;
                }
                return T::Method(f, b.clone(), Arc::new(interface));
            }
        }
        // A variable stands before a module of its name.
        let hidden = b.id().filter(|v| self.c.m(self.m).uses.iter().any(|u| u.0 == *v || u.1.last() == Some(v)));
        let hint = hidden.map_or(String::new(), |v| format!(": {v} is the variable here and hides the module {v}"));
        self.unknown(l, format!("{n} of {t}{hint}"))
    }
    /// The holder of the loan through which a place of memory is seen.
    pub fn loan_of(&self, e: &Ep) -> Option<Name> {
        let t = self.c.i(e).ty.deref();
        if t.n() == "lent" {
            return Some(name(&t.arg(1).to_string()));
        }
        match &e.k {
            K::Id(n) => self.seen_by.get(n).copied(),
            K::Fld(a, _) | K::Idx(a, _) | K::Un(_, a) => self.loan_of(a),
            _ => None,
        }
    }
    /// A field of a record or a place of a layout.
    fn declared_member(&mut self, e: &Ep, b: &Ep, n: Name, q: &T, place: Place) -> Option<T> {
        let i = q.decl()?;
        let d = self.c.d(i);
        if !matches!(d.kind, "record" | "layout") || d.has("opaque") || d.has("kind") {
            return None;
        }
        let ft = self.c.fields(i).iter().find(|f| f.0 == n)?.1.clone();
        let mut bound = self.c.bound_of(q);
        if d.kind == "record" && (d.m != self.m || self.c.facing) {
            let public = |x: &&Np| x.names().first() == Some(&n) && self.c.member_visible(x, d.m, self.m) && (!self.c.facing || x.pub_vis() == 1);
            if !d.node.all(&["member"]).any(|x| public(&x)) {
                self.err(e.l, "access-private", format!("{}.{n}", d.name));
            }
        }
        if let Some(p) = d.node.all(&["place"]).find(|x| x.names().first() == Some(&n)) {
            if p.one("place").is_some() {
                let bits = self.bit_fields_in(p, d.m, &d.gen_names(), &bound);
                self.c.i_mut(e).register = Some(bits);
            }
        }
        if d.kind == "layout" {
            let device = self.c.i(b).device.or_else(|| self.loan_of(b)).unwrap_or_else(|| Self::txt(b));
            bound.insert("self", T::Const(device));
        }
        let r = self.c.subst(&ft, &bound);
        if place == Place::Value {
            self.take(e, &r);
        }
        Some(r)
    }
}
