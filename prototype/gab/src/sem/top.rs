//! The whole program: every declaration checked, and what holds between declarations.
use super::fun::{Change, Fun, Var};
use super::typ::expr_of;
use super::stmt::{shown, unrepeatable};
use super::ty::*;
use super::{is_std, last_part, load, Known, Named, Sem, Sig, Use, Uses};
use crate::base::ast::{self, Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::{quote, rx};
use crate::base::tree::{Node, Np, Reader};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// The words that can stand after `uses`.
const USES: &str =
    " read write lock shared send ask device allocate wait start dispatch random clock switch join quiet of machine finish ";
/// Uses that a function states where others see it.
const STATED: &str = " machine wait allocate clock random switch finish join lock ask send device quiet of dispatch ";
/// Types whose values processes may share.
const SHARED: &str = " locked spin_locked rw_locked monitor atomic published per_cpu per_context durable ";
/// Kinds of entities that lead to another party.
const ADDRESSED: &str = " channel question signed_question session outside_call traffic_keys ";

fn among(list: &str, w: &str) -> bool {
    list.contains(&format!(" {w} "))
}

/// A use without its index.
fn bare(p: Name) -> &'static str {
    p.split('[').next().unwrap()
}

/// The parts of a place, without their indices: `t.rows[].hits` is
/// `t`, `rows`, `hits`.
fn place_parts(p: &str) -> Vec<String> {
    p.split('.').map(|c| c.trim_end_matches("[]").to_string()).collect()
}
/// Does the stated place cover the origin? The stated place is the origin
/// or a part that contains it, part for part: `write t.rows` covers
/// `t.rows[].hits`, and `write t.others` covers neither `t.rows[].hits`
/// nor an origin known only as `t`.
fn place_covers(stated: &str, origin: &str) -> bool {
    if origin == "?" {
        return stated == "?";
    }
    let (s, o) = (place_parts(stated), place_parts(origin));
    s.len() <= o.len() && s.iter().zip(&o).all(|(a, b)| a == b)
}
/// Do the places meet, one inside the other either way? For a `touch`,
/// which says only that a static is mentioned.
fn place_related(a: &str, b: &str) -> bool {
    place_covers(a, b) || place_covers(b, a)
}
/// The kinds of use that name a place a header must cover.
fn place_kind(w: Name) -> bool {
    matches!(w, "atomic" | "read" | "write" | "shared" | "touch" | "lock")
}
/// Places of `have` renamed from the parameters of `from` to those of `to`,
/// part by part in their places: a header written for one set of parameter
/// names speaks of the other's places by position.
fn rename_places(from: &Sig, to: &Sig, have: &[Use]) -> Vec<Use> {
    have.iter()
        .map(|(w, p)| {
            if place_kind(*w) || *w == "dispatch" {
                let head = p.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
                if let Some(pos) = from.params.iter().position(|x| &*x.0 == head) {
                    if let Some((tp, _)) = to.params.get(pos) {
                        return (*w, name(&format!("{}{}", tp, &p[head.len()..])));
                    }
                }
            }
            (*w, *p)
        })
        .collect()
}

/// The word that an `on` clause begins with.
fn on_kind(on: &Option<Ep>) -> Name {
    on.as_ref().and_then(|o| o.call()).and_then(|c| c.0.id()).unwrap_or("")
}

pub fn check(src: Vec<super::source::Src>, reader: &Arc<Reader>) -> Sem {
    let mut s = crate::check::timed("parse", || load::load(src, reader));
    let mut s = crate::check::timed("semwork", || {
        s.declaration_cycles();
        s.method_gens();
        s.implement();
        s.prepare_fields();
        s.prepare_writable();
        s.collect_work();
        s.type_cycles();
        s.common_cycles();
        for x in s.impls.clone().iter().filter(|x| x.interface == "stored") {
            let given = x.node.the("name_type").one("generic_args").and_then(|a| a.one("generic_arg")).cloned();
            if let Some(z) = given {
                let v = s.argument(&z, x.m, &[], None);
                let owner = s.impl_owner(x);
                s.stored.insert(owner, v);
            }
        }
        s.check_members();
        s.find_locks();
        s.check_all();
        s.finish_uses();
        s.check_interfaces();
        s.check_joins();
        s.check_drivers();
        s.check_carriers();
        s.check_library_names();
        s
    });
    s.drop_texts();
    s
}

impl Sem {
    fn programs(&self) -> Vec<Mi> {
        self.all_mods().filter(|m| !self.m(*m).is_std()).collect()
    }
    /// No constant and no type needs itself.
    fn declaration_cycles(&mut self) {
        for m in self.all_mods() {
            let mut needs: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
            let kind = |s: &Sem, n: &str| s.m(m).d.get(n).map_or("", |d| s.d(*d).kind);
            for i in self.m(m).all() {
                let d = self.d(i);
                if matches!(d.kind, "const" | "type") {
                    let mut names = BTreeSet::new();
                    let from = if d.kind == "const" { "expr" } else { "type" };
                    d.node.all(&[from]).for_each(|x| heads(x, &mut names));
                    names.retain(|n| matches!(kind(self, n), "const" | "type"));
                    needs.insert(d.name, names);
                }
            }
            for n in needs.keys().copied().collect::<Vec<_>>() {
                if let Some(way) = way_back(&needs, n) {
                    let i = self.m(m).d[n];
                    self.enter(i);
                    let l = self.d(i).node.l;
                    self.err(l, "declaration-cycle", way.join(" -> "));
                    needs.insert(n, BTreeSet::new());
                    self.mods[m.0 as usize].d.remove(n);
                }
            }
        }
    }
    /// No record holds itself without a pointer between.
    fn type_cycles(&mut self) {
        for m in self.all_mods() {
            for i in self.m(m).all() {
                if !self.d(i).is_data() {
                    continue;
                }
                let own = self.d(i).name;
                let gens = self.d(i).gens.iter().map(|g| T::Gen(g.0)).collect();
                let mut todo = vec![(n_of(own, gens, Some(i)), vec![own])];
                let mut seen = BTreeSet::new();
                while let Some((t, way)) = todo.pop() {
                    let inside: Vec<T> = self.members(&t).iter().flat_map(|f| self.held(&f.1)).collect();
                    if inside.iter().any(|z| z.decl() == Some(i)) {
                        self.enter(i);
                        let l = self.d(i).node.l;
                        self.err(l, "declaration-cycle", format!("{} -> {own}", way.join(" -> ")));
                        break;
                    }
                    for z in inside.into_iter().filter(|z| seen.insert(z.to_string())) {
                        let n = z.n();
                        todo.push((z, [&way[..], &[n]].concat()));
                    }
                }
            }
        }
    }
    /// No object with several owners can come to own itself: that takes a common owner and a cell written later.
    fn common_cycles(&mut self) {
        const CELLS: &str = " atomic locked spin_locked rw_locked published per_cpu per_context fifo appender ";
        for m in self.all_mods() {
            for i in self.m(m).all().into_iter().filter(|i| self.d(*i).is_data()).collect::<Vec<_>>() {
                let own = self.d(i).name;
                let gens = self.d(i).gens.iter().map(|g| T::Gen(g.0)).collect();
                let (mut todo, mut seen) = (vec![(n_of(own, gens, Some(i)), false, false, true)], BTreeSet::new());
                while let Some((t, common, cell, first)) = todo.pop() {
                    if t.decl() == Some(i) && !first {
                        if common && cell {
                            self.enter(i);
                            let l = self.d(i).node.l;
                            self.err(l, "declaration-cycle", format!("{own} can come to own itself, through a cell and a common owner"));
                            break;
                        }
                    }
                    if !first && !seen.insert((t.to_string(), common, cell)) {
                        continue;
                    }
                    let mut inside: Vec<T> = match &t {
                        T::Array(_, x) => vec![(**x).clone()],
                        T::Dyn(x) => {
                            let of = x.n();
                            let made = self.impls.iter().filter(|y| y.interface == of).map(|y| y.target);
                            made.collect::<Vec<_>>().into_iter().map(|n| n_of(n, vec![], self.find_d(m, n))).collect()
                        }
                        T::N("handle" | "item" | "started" | "loan" | "pages", ..) => vec![],
                        T::N(_, a, ..) => a.to_vec(),
                        _ => vec![],
                    };
                    if t.decl().is_some_and(|d| self.d(d).is_data()) {
                        inside.extend(self.members(&t).iter().map(|f| f.1.clone()));
                    }
                    let (common, cell) = (common || t.n() == "common", cell || among(CELLS, t.n()));
                    todo.extend(inside.into_iter().map(|z| (z, common, cell, false)));
                }
            }
        }
    }
    /// The records, layouts and unions that lie directly in a value.
    fn held(&self, t: &T) -> Vec<T> {
        const HOLDERS: &str = " optional atomic locked spin_locked rw_locked secret per_cpu per_context fifo pool \
inverted be le ";
        match t {
            T::Array(_, x) => self.held(x),
            T::N(n, a, ..) if among(HOLDERS, n) => a.iter().flat_map(|x| self.held(x)).collect(),
            T::N(_, _, Some(d), _) if self.d(*d).is_data() && !self.d(*d).has("opaque") => vec![t.clone()],
            _ => vec![],
        }
    }
    fn collect_work(&mut self) {
        for m in self.all_mods() {
            let module = self.m(m).clone();
            if let Some(first) = module.sources.first() {
                let src = &self.srcs[*first];
                self.at = (src.file, src.line);
            }
            for (_, p, l) in &module.uses {
                let (last, folder) = p.split_last().unwrap();
                let known = self.module_at(folder).is_some_and(|x| self.m(x).d.contains_key(last));
                let set = self.effect_sets.contains(&(name(&folder.join(".")), *last));
                if self.module_at(p).is_none() && !known && !set && crate::crates::current().is_some_and(|c| c.hidden(&p.join("."))) {
                    self.err(*l, "access-private", format!("{}: only the first module of a library is for its user", p.join(".")));
                } else if self.module_at(p).is_none() && !known && !set {
                    self.err(*l, "name-unknown", format!("use {}", p.join(".")));
                }
            }
            self.work.extend(module.all());
            let methods = self.method_order.iter().map(|k| self.methods[k]).filter(|i| self.d(*i).m == m);
            let methods: Vec<Di> = methods.collect();
            self.work.extend(methods);
        }
    }
    /// The type of a static, a constant or another declaration with one.
    pub fn own_type(&mut self, i: Di) -> T {
        let d = self.d(i);
        self.typ(d.node.the("type"), d.m, &d.gen_names(), None)
    }
    /// What must not lie in memory: values whose size only the machine knows, and borrows.
    fn check_members(&mut self) {
        for m in self.programs() {
            for i in self.m(m).all() {
                self.enter(i);
                let d = self.d(i);
                let ts: Vec<T> = match d.kind {
                    "static" => vec![self.own_type(i)],
                    _ if d.is_data() => self.fields(i).iter().map(|f| f.1.clone()).collect(),
                    _ => vec![],
                };
                for t in ts {
                    if d.kind != "record" && d.kind != "union" && self.borrows(&t) {
                        self.err(d.node.l, "borrow-stored", format!("{}: {t}", d.name));
                    }
                    if self.holds(&t, &Sem::is_native) {
                        self.err(d.node.l, "not-constant", format!("{}: {t}", d.name));
                    }

                }
            }
        }
    }
    /// The order of the locks and the levels of those that others spin on.
    fn find_locks(&mut self) {
        for i in self.all_mods().flat_map(|m| self.m(m).all()).collect::<Vec<_>>() {
            let d = self.d(i);
            self.enter(i);
            let holders = match d.kind {
                "static" => {
                    let after = d.node.all(&["path"]).map(|p| self.named_key(d.m, after_name(&p.text()))).collect();
                    self.locks.insert((d.m, d.name), after);
                    vec![(d.name, self.own_type(i))]
                }
                "record" => {
                    for m in d.node.all(&["member"]) {
                        let Some(n) = m.names().first().copied() else { continue };
                        let after = m.all(&["path"]).map(|p| self.named_key(d.m, after_name(&p.text()))).collect();
                        self.locks.insert((d.m, super::joined(d.name, n)), after);
                    }
                    self.fields(i).iter().map(|f| (super::joined(d.name, f.0), f.1.clone())).collect()
                }
                "layout" => {
                    for (n, t) in self.fields(i).iter() {
                        let bare = |c: &Sem, t: &T| t.decl().is_some_and(|d| c.d(d).kind == "union") && c.codes(t).is_none();
                        let mut t = t;
                        while let Some(x) = t.element() {
                            t = x;
                        }
                        let t = if matches!(t.n(), "register" | "be" | "atomic") { t.arg(0) } else { t };
                        if bare(self, t) && t.n() != "optional" {
                            self.err(d.node.l, "case-code", format!("{}.{n}: {t} has no codes", d.name));
                        }
                    }
                    if self.fields(i).iter().any(|f| f.1.n() == "secret") {
                        self.err(d.node.l, "outside-type", format!("{} has a labelled field", d.name));
                    }
                    vec![]
                }
                _ => vec![],
            };
            for (n, t) in holders {
                let mut t = &t;
                while let Some(x) = t.element() {
                    t = x;
                }
                if t.n() == "spin_locked" {
                    self.levels.insert((d.m, n), name(&t.arg(1).to_string()));
                } else if t.n() == "per_context" {
                    self.levels.insert((d.m, n), ".context");
                }
            }
        }
    }
    /// Install the declarations of one branch of a `when` in place of the other's,
    /// and give back what stood there. A branch is checked under its own names.
    fn swap_branch(&mut self, g: usize, els: bool) -> (Vec<(Mi, Name, Option<Di>)>, Vec<(((Mi, Name), Name), Option<Di>)>) {
        let (a, b) = self.branches[g].clone();
        let stands = self.when_parent[g].is_none_or(|p| self.stands(p));
        // In a branch that is not there, no branch of a `when` within it is there.
        let (chosen, other) = if !stands { (vec![], [a, b].concat()) } else if els { (b, a) } else { (a, b) };
        let mut saved: Vec<(Mi, Name, Option<Di>)> = vec![];
        for &i in other.iter().filter(|i| !chosen.contains(i)) {
            let (m, n) = (self.d(i).m, self.d(i).name);
            // Another declaration may have the name by now, that of the `when` around this one.
            if self.mods[m.0 as usize].d.get(n) == Some(&i) {
                saved.push((m, n, self.mods[m.0 as usize].d.remove(&n)));
            }
        }
        for &i in &chosen {
            let (m, n) = (self.d(i).m, self.d(i).name);
            saved.push((m, n, self.mods[m.0 as usize].d.insert(n, i)));
        }
        let mut saved_m: Vec<(((Mi, Name), Name), Option<Di>)> = vec![];
        let in_list = |list: &[Di], i: Di| list.contains(&i);
        for &i in other.iter().filter(|i| !chosen.contains(i)) {
            let keys: Vec<_> = self.methods.iter().filter(|(_, v)| **v == i).map(|(k, _)| *k).collect();
            for k in keys {
                saved_m.push((k, self.methods.remove(&k)));
            }
        }
        let chosen_keys: Vec<(((Mi, Name), Name), Di)> = self.branch_methods.iter().filter(|(i, _)| in_list(&chosen, *i)).map(|(i, k)| (*k, *i)).collect();
        for &i in &chosen {
            for (k, _) in chosen_keys.iter().filter(|(_, v)| *v == i) {
                saved_m.push((*k, self.methods.insert(*k, i)));
            }
        }
        (saved, saved_m)
    }
    fn restore_branch(&mut self, saved: (Vec<(Mi, Name, Option<Di>)>, Vec<(((Mi, Name), Name), Option<Di>)>)) {
        let (map, meth) = saved;
        for (m, n, old) in map.into_iter().rev() {
            match old {
                Some(d) => {
                    self.mods[m.0 as usize].d.insert(n, d);
                }
                None => {
                    self.mods[m.0 as usize].d.remove(&n);
                }
            }
        }
        for (k, old) in meth.into_iter().rev() {
            match old {
                Some(d) => {
                    self.methods.insert(k, d);
                }
                None => {
                    self.methods.remove(&k);
                }
            }
        }
    }
    /// Is the branch there, in the choice that is installed: its own `when` and all around it?
    fn stands(&self, (g, els): (usize, bool)) -> bool {
        self.when_now[g] == els && self.when_parent[g].is_none_or(|p| self.stands(p))
    }
    /// Gives each `when` its branch that is built. The condition is a constant of the texts, the flags and the target.
    pub(super) fn settle_when(&mut self) {
        let all = std::mem::take(&mut self.when_exprs);
        self.when_now = vec![true; self.branches.len()];
        // The same condition is one that names the same constants, whatever they are called where it stands.
        self.conds.clear();
        for (g, (e, m, at)) in all.iter().enumerate() {
            self.at = *at;
            let (key, neg) = super::load::canonical_cond(&self.cond_key(e, *m));
            let k = self.conds.iter().position(|c| *c == key).unwrap_or(self.conds.len());
            if k == self.conds.len() {
                self.conds.push(key);
            }
            self.branch_cond[g] = (k, !neg);
        }
        // A condition may use a name that another `when` gives, so once more until nothing changes.
        let mut undecided = vec![];
        for _ in 0..=all.len() {
            let before = self.when_now.clone();
            undecided.clear();
            for (g, (e, m, at)) in all.iter().enumerate() {
                self.at = *at;
                let v = self.cond(e, *m, 0);
                if v.is_none() {
                    undecided.push((g, *at, e.l));
                }
                self.when_now[g] = !v.unwrap_or(false);
                self.swap_branch(g, self.when_now[g]);
            }
            if self.when_now == before {
                break;
            }
        }
        for (g, at, l) in undecided {
            if self.when_parent[g].is_none_or(|p| self.stands(p)) {
                self.at = at;
                self.err(l, "not-constant", "the condition of this `when` is not decided by constants, flags and the target");
            }
        }
        let gone: BTreeSet<_> = self.method_order.iter().filter(|k| !self.methods.contains_key(k)).copied().collect();
        self.method_order.retain(|k| !gone.contains(k));
        let more: Vec<_> = self.branch_methods.iter().map(|x| x.1).filter(|k| self.methods.contains_key(k) && !self.method_order.contains(k)).collect();
        more.into_iter().for_each(|k| if !self.method_order.contains(&k) { self.method_order.push(k) });
        self.when_built = self.when_now.clone();
        self.show_branches();
        self.bump_prog();
    }
    /// What a module shows again by `pub use` is the declaration of the branch that is installed.
    fn show_branches(&mut self) {
        if self.branches.is_empty() || self.shown.is_empty() {
            return;
        }
        for (m, n, _, _) in self.shown.clone() {
            if self.m(m).d.get(n).is_some_and(|d| self.branch_of(*d).is_some() && self.d(*d).m != m) {
                self.mods[m.0 as usize].d.remove(n);
            }
        }
        self.show_again();
    }
    fn cond_key(&mut self, e: &Ep, m: Mi) -> String {
        match &e.k {
            K::Un("!", a) => format!("!{}", self.cond_key(a, m)),
            K::Bin(op, a, b) => format!("({}{op}{})", self.cond_key(a, m), self.cond_key(b, m)),
            K::Id(n) => self.find_kind(m, n, "const").map_or_else(|| n.to_string(), |d| format!("{n}#{}", d.0)),
            _ => {
                let t = super::fun::Fun::txt(e);
                let d = t.rsplit_once('.').and_then(|(h, n)| match self.find(m, h) {
                    Some(super::Named::M(x)) => self.find_kind(x, n, "const"),
                    _ => None,
                });
                d.map_or(format!("{t}@{}", self.m(m).name), |d| format!("{}#{}", self.d(d).name, d.0))
            }
        }
    }
    /// The value of a condition; `None` where it is no constant.
    fn cond(&mut self, e: &Ep, m: Mi, depth: u32) -> Option<bool> {
        if depth > 16 {
            return None;
        }
        let named = |s: &mut Sem, d: Di| {
            let d = s.d(d);
            let de = expr_of(&d)?;
            s.cond(&de, d.m, depth + 1)
        };
        match &e.k {
            K::Lit(_, "true") => Some(true),
            K::Lit(_, "false") => Some(false),
            K::Un("!", a) => self.cond(a, m, depth + 1).map(|v| !v),
            K::Bin("&&", a, b) => match (self.cond(a, m, depth + 1), self.cond(b, m, depth + 1)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (a, b) => Some(a? && b?),
            },
            K::Bin("||", a, b) => match (self.cond(a, m, depth + 1), self.cond(b, m, depth + 1)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (a, b) => Some(a? || b?),
            },
            K::Bin(op @ ("==" | "!=" | "<" | "<=" | ">" | ">="), a, b) => {
                if let (Some(x), Some(y)) = (self.cond(a, m, depth + 1), self.cond(b, m, depth + 1)) {
                    return match &**op {
                        "==" => Some(x == y),
                        "!=" => Some(x != y),
                        _ => None,
                    };
                }
                let (x, y) = (self.const_value(a, m, depth + 1)?, self.const_value(b, m, depth + 1)?);
                Some(match &**op {
                    "==" => x == y,
                    "!=" => x != y,
                    "<" => x < y,
                    "<=" => x <= y,
                    ">" => x > y,
                    _ => x >= y,
                })
            }
            K::Id(n) => self.find_kind(m, n, "const").and_then(|d| named(self, d)),
            K::Fld(h, n) => match self.find(m, &super::fun::Fun::txt(h)) {
                Some(super::Named::M(x)) => self.find_kind(x, n, "const").and_then(|d| named(self, d)),
                _ => None,
            },
            K::Call(f, a) => match &*super::fun::Fun::txt(f) {
                // The value of the flag stands where the text has its default (`Crates::with_flags`).
                "target.flag" => a.get(1).and_then(|x| self.cond(&x.1, m, depth + 1)),
                // The one target that is translated gives no ability beyond the least by itself.
                "target.has" => Some(false),
                _ => None,
            },
            _ => None,
        }
    }
    /// The sides a declaration stands in: that of its `when` first, then those around it.
    fn branches_of(&self, i: Di) -> Vec<(usize, bool)> {
        let mut all: Vec<(usize, bool)> = self.branch_of(i).into_iter().collect();
        while let Some(p) = all.last().and_then(|(g, _)| self.when_parent[*g]) {
            all.push(p);
        }
        all
    }
    fn branch_of(&self, i: Di) -> Option<(usize, bool)> {
        self.branches.iter().enumerate().find_map(|(g, (a, b))| {
            if a.contains(&i) {
                Some((g, false))
            } else if b.contains(&i) {
                Some((g, true))
            } else {
                None
            }
        })
    }
    /// The modules a module reaches through its `use`s, itself included.
    pub fn reachable_mods(&self, m: Mi) -> BTreeSet<Mi> {
        let mut seen = BTreeSet::from([m]);
        let mut todo = vec![m];
        while let Some(x) = todo.pop() {
            for (_, path, _) in &self.m(x).uses {
                for len in (1..=path.len()).rev() {
                    if let Some(mm) = self.module_at(&path[..len]) {
                        if seen.insert(mm) {
                            todo.push(mm);
                        }
                        break;
                    }
                }
            }
        }
        seen
    }
    /// The choices of the `when` conditions under which a declaration is checked:
    /// every choice of the conditions of groups it reaches, its own branch fixed.
    /// A declaration that reaches none is checked once, under no choice.
    pub fn configs_for(&self, i: Di) -> Vec<Vec<(usize, bool)>> {
        let dm = self.d(i).m;
        let mut keys: BTreeSet<usize> = if self.when_keys.len() == self.mods.len() {
            self.when_keys[dm.0 as usize].clone()
        } else {
            let reach = self.reachable_mods(dm);
            let mut k: BTreeSet<usize> = BTreeSet::new();
            for (g, (a, b)) in self.branches.iter().enumerate() {
                if a.iter().chain(b).any(|x| reach.contains(&self.d(*x).m)) {
                    k.insert(self.branch_cond[g].0);
                }
            }
            k
        };
        if keys.is_empty() {
            return vec![vec![]];
        }
        let fixed: Vec<(usize, bool)> = self.branches_of(i).into_iter().map(|(g, els)| {
            let (k, then_at) = self.branch_cond[g];
            (k, if els { !then_at } else { then_at })
        }).collect();
        // Two sides of one condition around each other: such a declaration is in no program.
        if fixed.iter().any(|(k, v)| fixed.iter().any(|(kk, vv)| kk == k && vv != v)) {
            return vec![];
        }
        let mut keys = keys;
        keys.extend(fixed.iter().map(|f| f.0));
        let build = |vals: &std::collections::HashMap<usize, bool>| -> Vec<(usize, bool)> {
            keys.iter().map(|k| (*k, vals.get(k).copied().expect("configs_for values every key"))).collect()
        };
        let at = |k: usize, v: bool| fixed.iter().find(|(fk, _)| *fk == k).map_or(v, |(_, fv)| *fv);
        let vars: Vec<usize> = keys.iter().copied().filter(|k| fixed.iter().all(|(fk, _)| fk != k)).collect();
        let mut out = vec![];
        if vars.len() <= 4 {
            for mask in 0..(1usize << vars.len()) {
                let mut vals = std::collections::HashMap::new();
                for (j, k) in vars.iter().enumerate() {
                    vals.insert(*k, (mask >> j) & 1 == 1);
                }
                vals.extend(fixed.iter().copied());
                out.push(build(&vals));
            }
        } else {
            // Too many conditions to vary together: the standing choice, then each
            // side of each condition with the rest standing.
            let one = |flip: Option<usize>| -> Vec<(usize, bool)> {
                let mut vals = std::collections::HashMap::new();
                for k in &keys {
                    let v = if Some(*k) == flip { false } else { true };
                    vals.insert(*k, at(*k, v));
                }
                build(&vals)
            };
            out.push(one(None));
            for k in &vars {
                out.push(one(Some(*k)));
            }
            // The choice that is built is always one of them.
            let mut vals = std::collections::HashMap::new();
            for (g, els) in self.when_built.iter().enumerate() {
                let (k, then_at) = self.branch_cond[g];
                vals.insert(k, at(k, *els != then_at));
            }
            out.push(build(&vals));
            let mut seen: Vec<Vec<(usize, bool)>> = vec![];
            out.retain(|c| if seen.contains(c) { false } else { seen.push(c.clone()); true });
        }
        out
    }
    /// Does a full choice of conditions satisfy one of a declaration's choices?
    pub fn active_in(&self, i: Di, w: &[(usize, bool)]) -> bool {
        self.configs_for(i).iter().any(|cfg| cfg.iter().all(|(k, v)| w.iter().any(|(kk, vv)| kk == k && vv == v)))
    }
    /// Every full choice some declaration is checked under, the standing choice first.
    pub fn when_worlds(&self) -> Vec<Vec<(usize, bool)>> {
        if self.conds.is_empty() {
            return vec![vec![]];
        }
        let standing: Vec<(usize, bool)> = (0..self.conds.len()).map(|k| (k, true)).collect();
        let mut worlds = vec![standing.clone()];
        for di in 0..self.decls.len() as u32 {
            for cfg in self.configs_for(Di(di)) {
                let mut w = standing.clone();
                for (k, v) in cfg {
                    let e = w.iter_mut().find(|(kk, _)| *kk == k).unwrap();
                    e.1 = v;
                }
                if !worlds.contains(&w) {
                    worlds.push(w);
                }
            }
        }
        worlds
    }
    /// Installs the choice in every `when`, the outer ones first.
    fn install(&mut self, cfg: &[(usize, bool)]) -> Vec<(Vec<(Mi, Name, Option<Di>)>, Vec<(((Mi, Name), Name), Option<Di>)>)> {
        let mut out = vec![];
        for g in 0..self.branches.len() {
            let (k, then_at) = self.branch_cond[g];
            let v = cfg.iter().find(|(kk, _)| *kk == k).map(|(_, v)| *v != then_at);
            self.when_now[g] = v.unwrap_or(self.when_built[g]);
        }
        for g in 0..self.branches.len() {
            out.push(self.swap_branch(g, self.when_now[g]));
        }
        self.show_branches();
        out
    }
    /// Give back the branches the installed choice put in place of the other's.
    pub fn restore_when(&mut self) {
        self.bump_prog();
        let saved = std::mem::take(&mut self.when_saved);
        for s in saved.into_iter().rev() {
            self.restore_branch(s);
        }
        self.when_applied.clear();
        self.when_now = self.when_built.clone();
        self.show_branches();
    }
    /// The declarations whose names a `when` can reach: those of a module that reaches
    /// a branch, and of the branch modules themselves.
    fn tainted_decls(&mut self) -> Vec<Di> {
        if self.when_tainted.is_none() {
            let mut branch_mods: BTreeSet<Mi> = BTreeSet::new();
            for (a, b) in self.branches.clone().iter() {
                for i in a.iter().chain(b) {
                    branch_mods.insert(self.d(*i).m);
                }
            }
            let tainted: BTreeSet<Mi> = if branch_mods.is_empty() {
                BTreeSet::new()
            } else {
                self.all_mods()
                    .filter(|m| self.reachable_mods(*m).iter().any(|x| branch_mods.contains(x)))
                    .collect()
            };
            self.when_tainted = Some(tainted);
        }
        if self.when_tainted_decls.is_none() {
            let tainted = self.when_tainted.as_ref().unwrap();
            let decls = (0..self.decls.len() as u32)
                .map(Di)
                .filter(|i| tainted.contains(&self.d(*i).m))
                .collect();
            self.when_tainted_decls = Some(decls);
        }
        self.when_tainted_decls.clone().unwrap()
    }
    fn clear_tainted(&mut self) {
        for di in self.tainted_decls() {
            *self.k(di) = Known::default();
        }
    }
    fn fixed_consistent(&self, i: Di, w: &[(usize, bool)]) -> bool {
        self.branches_of(i).into_iter().all(|(g, els)| {
            let (k, then_at) = self.branch_cond[g];
            let want = if els { !then_at } else { then_at };
            w.iter().find(|(kk, _)| *kk == k).map_or(true, |(_, v)| *v == want)
        })
    }
    /// Install one choice of the conditions, forget what was found under another,
    /// and check the declaration under this one.
    pub fn prepare(&mut self, i: Di, cfg: &[(usize, bool)]) {
        self.bump_prog();
        if self.when_applied.as_slice() != cfg {
            self.restore_when();
            self.clear_tainted();
            self.when_saved = self.install(cfg);
            self.when_applied = cfg.to_vec();
            self.when_checked.clear();
        }
        if !self.when_checked.contains(&i) {
            let (nv, nd) = (self.values.len(), self.deferred.len());
            self.check_one(i);
            let mut seen: Vec<(Di, Di, (Name, usize), usize, Mi)> = self.values[..nv].to_vec();
            let tail: Vec<_> = self.values.drain(nv..).collect();
            for v in tail {
                if !seen.contains(&v) {
                    seen.push(v);
                    self.values.push(v);
                }
            }
            let mut seen_d: Vec<(Di, Di, (Name, usize), usize, Mi)> = self.deferred[..nd].to_vec();
            let tail_d: Vec<_> = self.deferred.drain(nd..).collect();
            for v in tail_d {
                if !seen_d.contains(&v) {
                    seen_d.push(v);
                    self.deferred.push(v);
                }
            }
            self.when_checked.insert(i);
        }
    }
    /// Install a full choice of the conditions and check every declaration that
    /// stands under it and that a `when` can reach.
    pub fn prepare_world(&mut self, w: &[(usize, bool)]) {
        self.bump_prog();
        self.restore_when();
        self.clear_tainted();
        self.when_saved = self.install(w);
        self.when_applied = w.to_vec();
        self.when_checked.clear();
        for di in self.tainted_decls() {
            if self.fixed_consistent(di, w)
                && matches!(self.d(di).kind, "fn" | "record" | "layout" | "union" | "const" | "static" | "declare")
            {
                self.check_one(di);
                self.when_checked.insert(di);
            }
        }
        let mut seen: Vec<(Di, Di, (Name, usize), usize, Mi)> = vec![];
        self.values.retain(|v| {
            if seen.contains(v) {
                false
            } else {
                seen.push(*v);
                true
            }
        });
        let mut seen_d: Vec<(Di, Di, (Name, usize), usize, Mi)> = vec![];
        self.deferred.retain(|v| {
            if seen_d.contains(v) {
                false
            } else {
                seen_d.push(*v);
                true
            }
        });
    }
    /// The functions of the modules a `when` reaches.
    pub fn tainted_fns(&mut self) -> Vec<Di> {
        self.tainted_decls().into_iter().filter(|g| self.d(*g).kind == "fn").collect()
    }
    /// Check every reachable function under the installed choice, so a pass that
    /// follows calls and function values finds their bodies standing.
    pub fn refresh_tainted(&mut self) {
        let w = self.when_applied.clone();
        for g in self.tainted_fns() {
            if self.fixed_consistent(g, &w) {
                self.effects(g);
            }
        }
    }
    fn check_one(&mut self, i: Di) {
        self.enter(i);
        let d = self.d(i);
        match d.kind {
            "fn" => self.check_fn(i),
            "type" if self.is_function_type(i) => {
                let f = self.function_of(i);
                self.check_header_names(f);
                Fun::new(self, f).run();
            }
            "record" | "layout" | "union" => self.check_data(i),
            "const" | "static" => self.check_value(i),
            "declare" => self.check_entity(i),
            _ => {}
        }
    }
    fn check_all(&mut self) {
        let mut seen = BTreeSet::new();
        for i in std::mem::take(&mut self.work) {
            if !seen.insert(i) {
                continue;
            }
            // A declaration is checked under each choice of the conditions it reaches,
            // with that choice's names installed and what was found under another
            // choice forgotten. What a second look finds again – givings, counts –
            // is not kept twice; its refusals stand (each once, at the end).
            for (n, cfg) in self.configs_for(i).into_iter().enumerate() {
                let snap = (self.values.len(), self.deferred.len(), self.count.clone());
                self.prepare(i, &cfg);
                if n > 0 {
                    self.values.truncate(snap.0);
                    self.deferred.truncate(snap.1);
                    self.count = snap.2;
                }
            }
        }
        self.restore_when();
    }
    /// Does the function given use more than its function type admits?
    pub fn contract_uses(&mut self, ft: Di, f: Di, l: usize) {
        let g = self.function_of(ft);
        // The allowed uses as written in the function type's module, resolved
        // there, and renamed to this function's parameters by position.
        let allowed_raw: Vec<Use> = self.d(g).uses.iter().map(|u| self.canonical_use(self.d(g).m, *u)).collect();
        let (fsig, gsig) = (self.signature(f), self.signature(g));
        let allowed: Vec<Use> = rename_places(&gsig, &fsig, &allowed_raw);
        let fuses = self.uses_of(f);
        let mut more: Vec<String> = vec![];
        for (a, b) in &fuses {
            let over = if place_kind(*a) {
                self.external_place(f, *a, *b) && !self.use_covered(f, &allowed, *a, *b, fuses.contains(&("atomic", *b)))
            } else {
                !allowed.contains(&(*a, *b)) && !self.stated(self.d(f).m, &allowed, *a, *b)
            };
            if over {
                more.push(super::expr::show_use((*a, *b)));
            }
        }
        if !more.is_empty() {
            self.err(l, "contract-mismatch", format!("{} uses {}", self.d(f).name, more.join(", ")));
        }
    }
    /// Once every body stands: the uses of a caller take up the uses of its callees, also
    /// through a circle. A body that was checked while a caller of it was still being
    /// checked took up none of that caller's uses, so the functions in a circle of calls,
    /// and every caller of them, are checked again until their uses stand still; what such
    /// a check says beside the uses is put back, the first check having said it. Then the
    /// givings whose function was still being checked are asked again, as are the stated
    /// uses of every function. A refusal already given at the same place stands once
    /// (refusals() takes each once).
    fn finish_uses(&mut self) {
        // The circles of the call graph, and every caller of a function in one.
        let mut nodes: BTreeSet<Di> = BTreeSet::new();
        let mut out: BTreeMap<Di, Vec<Di>> = BTreeMap::new();
        let mut back: BTreeMap<Di, Vec<Di>> = BTreeMap::new();
        for (a, b) in &self.edges {
            nodes.insert(*a);
            nodes.insert(*b);
            out.entry(*a).or_default().push(*b);
            back.entry(*b).or_default().push(*a);
        }
        let mut seen: BTreeSet<Di> = BTreeSet::new();
        let mut order: Vec<Di> = vec![];
        for n in &nodes {
            if !seen.insert(*n) {
                continue;
            }
            let mut stack: Vec<(Di, bool)> = vec![(*n, false)];
            while let Some((x, done)) = stack.pop() {
                if done {
                    order.push(x);
                    continue;
                }
                stack.push((x, true));
                for y in out.get(&x).cloned().unwrap_or_default() {
                    if seen.insert(y) {
                        stack.push((y, false));
                    }
                }
            }
        }
        let mut cyclic: BTreeSet<Di> = BTreeSet::new();
        let mut assigned: BTreeSet<Di> = BTreeSet::new();
        for n in order.iter().rev() {
            if !assigned.insert(*n) {
                continue;
            }
            let (mut comp, mut stack) = (vec![*n], vec![*n]);
            while let Some(x) = stack.pop() {
                for y in back.get(&x).cloned().unwrap_or_default() {
                    if assigned.insert(y) {
                        comp.push(y);
                        stack.push(y);
                    }
                }
            }
            if comp.len() > 1 {
                cyclic.extend(comp);
            }
        }
        let mut affected: BTreeSet<Di> = cyclic.clone();
        let mut stack: Vec<Di> = cyclic.iter().copied().collect();
        while let Some(x) = stack.pop() {
            for y in back.get(&x).cloned().unwrap_or_default() {
                if affected.insert(y) {
                    stack.push(y);
                }
            }
        }
        loop {
            let mut changed = false;
            for i in affected.clone() {
                let d = self.d(i);
                if d.kind != "fn" || d.body.is_none() || !d.uses.is_empty() {
                    continue;
                }
                let Some(old) = self.known(i).uses.clone() else { continue };
                let (errs, values, deferred, count, clauses) =
                    (self.errs.len(), self.values.len(), self.deferred.len(), self.count.clone(), self.known(i).clauses.len());
                self.k(i).uses = None;
                self.effects(i);
                self.errs.truncate(errs);
                self.values.truncate(values);
                self.deferred.truncate(deferred);
                self.count = count;
                self.k(i).clauses.truncate(clauses);
                if self.known(i).uses.as_ref() != Some(&old) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (ft, f, at, l, _) in std::mem::take(&mut self.deferred) {
            self.at = at;
            self.contract_uses(ft, f, l);
        }
        // A type behind a `dyn` uses no more than its interface says beside `of Self`.
        for (iface, target, at, l) in std::mem::take(&mut self.dyns) {
            self.at = at;
            let face = self.d(iface);
            let parts = face.parts.clone();
            let all = self.impls.clone();
            let imps: Vec<&load::Impl> = all.iter().filter(|x| x.interface == face.name && x.target == target).collect();
            for imp in imps {
                for (pname, part) in &parts {
                    let pd = self.d(*part);
                    if pd.kind != "fn" {
                        continue;
                    }
                    let Some(&f) = self.methods.get(&((imp.m, target), *pname)) else { continue };
                    if self.d(f).implements != Some(iface) {
                        continue;
                    }
                    let allowed_raw: Vec<Use> = pd
                        .uses
                        .iter()
                        .filter(|u| **u != ("of", "Self"))
                        .map(|u| self.canonical_use(pd.m, *u))
                        .collect();
                    let (psig, fsig) = (self.signature(*part), self.signature(f));
                    let allowed: Vec<Use> = rename_places(&psig, &fsig, &allowed_raw);
                    let fuses = self.uses_of(f);
                    let mut more: Vec<String> = vec![];
                    for (a, b) in &fuses {
                        if (*a, *b) == ("of", "Self") {
                            continue;
                        }
                        let over = if place_kind(*a) {
                            self.external_place(f, *a, *b) && !self.use_covered(f, &allowed, *a, *b, fuses.contains(&("atomic", *b)))
                        } else {
                            !allowed.contains(&(*a, *b)) && !self.stated(pd.m, &allowed, *a, *b)
                        };
                        if over {
                            more.push(super::expr::show_use((*a, *b)));
                        }
                    }
                    if !more.is_empty() {
                        self.err(l, "contract-mismatch", format!("{target}.{pname} uses {}", more.join(", ")));
                    }
                }
            }
        }
        let fns: Vec<Di> = (0..self.decls.len() as u32).map(Di).filter(|i| self.d(*i).kind == "fn").collect();
        for i in fns {
            let d = self.d(i);
            if self.m(d.m).is_std() && d.body.is_none() {
                continue;
            }
            let Some(e) = self.known(i).uses.clone() else { continue };
            self.enter(i);
            let need: Uses = e.iter().filter(|u| among(STATED, u.0)).copied().collect();
            if let Some(of) = d.implements {
                self.check_against_interface(i, of, &need);
            } else if d.public || !d.uses.is_empty() {
                self.check_stated(i, &e, &need);
            }
        }
    }
    /// Is the function called from other modules by its own header?
    pub fn faces(&self, i: Di) -> bool {
        let d = self.d(i);
        d.public && d.implements.is_none() && d.interface.is_none_or(|x| self.d(x).public)
    }
    /// The types of a header name nothing private: a caller makes these values and keeps them. In a clause that the
    /// caller owes the names of values are looked up where it is typed; here, its types.
    fn check_header_names(&mut self, i: Di) {
        if !self.faces(i) {
            return;
        }
        let d = self.d(i);
        let types = d.params.iter().map(|p| &p.1).chain(&d.result).chain(&d.error).map(|x| (x, true));
        let owed = d.clauses.iter().filter(|c| matches!(c.0, "requires" | "range")).map(|c| (&c.1, false));
        for (x, values) in types.chain(owed) {
            let text = x.spaced();
            for p in text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.') {
                let bound = d.gen_names().contains(&p) || d.params.iter().any(|x| x.0 == p);
                let of = self.m(d.m).d.get(p).map(|x| self.d(*x)).filter(|x| !bound && !x.public);
                let kind = of.map_or("", |x| x.kind);
                if matches!(kind, "record" | "union" | "layout") || values && kind == "const" {
                    self.err(x.l, "access-private", format!("the header names {p}"));
                }
            }
        }
    }
    fn check_fn(&mut self, i: Di) {
        let d = self.d(i);
        let e = self.effects(i);
        // A module of signatures only is checked at its signatures; a body there is checked like any other.
        if self.m(d.m).is_std() && d.body.is_none() {
            self.signature(i);
            Fun::new(self, i).run();
            return;
        }
        if self.m(d.m).is_std() {
            self.signature(i);
        }
        self.check_domain(i, &e);
        let need: Uses = e.iter().filter(|u| among(STATED, u.0)).copied().collect();
        if let Some(of) = d.implements {
            self.check_against_interface(i, of, &need);
        } else if d.public || !d.uses.is_empty() {
            self.check_stated(i, &e, &need);
        }
        self.check_handler(i, &e);
        for (a, _) in d.uses.iter().filter(|u| !among(USES, u.0)) {
            self.err(d.node.l, "name-unknown", *a);
        }
        for (w, p) in &d.uses {
            if self.private_field(i, p, d.m) {
                self.err(d.node.l, "access-private", format!("uses {w} {p}"));
            }
        }
        self.check_header_names(i);
        // `uses dispatch x`: `x` is a borrow of this function (19.3).
        for (_, p) in d.uses.iter().filter(|u| u.0 == "dispatch") {
            let n = super::first_part(bare(p));
            if n != "self" && !d.params.iter().any(|x| x.0 == n) {
                self.err(d.node.l, "name-unknown", *p);
            }
        }
        for (_, p) in d.uses.iter().filter(|u| u.0 == "of" && u.1 != "Self") {
            let n = super::first_part(bare(p));
            let given = d.params.iter().any(|x| x.0 == n) || d.gen_names().contains(&n);
            // A set hides what is private as `of table`, also from one who reaches it through another module.
            // The module is the one `p` resolves to in this module (whole, or
            // already whole), never every module whose name ends in `n`.
            let parts: Vec<&str> = bare(p).split('.').collect();
            let full = self
                .module_named(bare(p))
                .map(|mi| self.m(mi).name.to_string())
                .or_else(|| self.m(d.m).uses.iter().find(|u| u.0 == parts[0]).and_then(|u| self.module_at(&u.1)).map(|mi| self.m(mi).name.to_string()))
                .or_else(|| self.module_at(&[name(parts[0])]).map(|mi| self.m(mi).name.to_string()));
            // `p` whole is the module itself (the marker a set leaves for what
            // only its module may name); `alias.Set` names one set of it.
            let whole = self.module_named(bare(p)).is_some() || parts.len() < 2;
            let from_set = full.is_some_and(|f| self.effect_sets.iter().any(|s| s.0.to_string() == f && (whole || s.1.to_string() == parts[1])));
            if !given && !from_set && self.find(d.m, n).is_none() && self.core_d(n).is_none() {
                self.err(d.node.l, "name-unknown", *p);
            }
        }
        if d.has("protected") {
            let mut error = self.signature(i).error.clone();
            if error.n() != "Fault" {
                error = self.members(&error).iter().find(|f| f.1.n() == "Fault").map_or(T::Nil, |f| f.1.clone());
            }
            if error.n() != "Fault" {
                self.err(d.node.l, "attribute-impossible", format!("{} has no error Fault", d.name));
            }
            if let Some(text) = unrepeatable(&e) {
                self.err(d.node.l, "attribute-impossible", format!("{} uses {text}", d.name));
            }
        }
    }
    /// A domain above the public one has no clock, the public one no labelled value.
    fn check_domain(&mut self, i: Di, e: &Uses) {
        let d = self.d(i);
        if d.on.is_none() {
            return;
        }
        let text = d.node.text();
        let Some(n) = rx(r"\bdomain\s*:\s*(\w+)").cap(&text[..text.len().min(400)]).map(|c| name(c.g(1))) else {
            return;
        };
        let Some(dd) = self.find_d(d.m, n) else { return };
        let ddcl = self.d(dd);
        let domain_level = self.own_level(&ddcl).unwrap_or_else(|| name(".public"));
        let public = domain_level == name(".public");
        if !public && e.contains(&("clock", "")) {
            self.err(d.node.l, "secret-timing", format!("{} in {n}", d.name));
        }
        if public && e.contains(&("label", "")) {
            self.err(d.node.l, "flow-forbidden", format!("{} holds a labelled value in {n}", d.name));
        }
        // A domain holds only levels at or below its own, in its entry's types and body alike.
        let mut levels: Vec<Name> = vec![];
        let sig = self.signature(i);
        let mut types: Vec<&T> = sig.params.iter().map(|p| &p.1).collect();
        types.push(&sig.result);
        types.push(&sig.error);
        for t in types {
            levels.extend(self.deep_levels(t));
        }
        if d.body.is_some() {
            let f = crate::pass::Func::of(self, i);
            let mut found: Vec<T> = vec![];
            f.each_expr(&mut |x| found.push(self.i(x).ty.clone()));
            for t in &found {
                levels.extend(self.deep_levels(t));
            }
        }
        for lv in levels {
            if !self.level_le(lv, domain_level) {
                self.err(d.node.l, "flow-forbidden", format!("{} touches level {lv} in {n}, which is of level {domain_level}", d.name));
                break;
            }
        }
    }
    /// A function of an implementation takes and gives the types that the interface names, for its own types.
    fn check_types_against(&mut self, i: Di, part: Di, face: Name) {
        let (d, p) = (self.d(i), self.d(part));
        let mut b = d.given.clone();
        let own = d.gens.len() - p.gens.len().min(d.gens.len());
        b.extend(p.gens.iter().zip(&d.gens[own..]).map(|(x, y)| (x.0, T::Gen(y.0))));
        let (have, want) = (self.signature(i), self.signature(part));
        let mine: Bound = [("Self", d.given["Self"].clone())].into();
        if d.name == "next" && matches!(face, "Walk" | "Sequence") && self.m(p.m).is_language() {
            let was = std::mem::take(&mut self.linear_gens);
            for (g, bounds) in &d.gens {
                if !bounds.is_empty() && bounds.iter().all(|b| self.leaves_open(b, d.m)) {
                    self.linear_gens.insert(g);
                }
            }
            if self.linear(&d.given["Self"]) {
                self.err(d.node.l, "value-leaked", format!("{} is linear, and a loop over a {face} ends nothing", d.given["Self"]));
            }
            self.linear_gens = was;
        }
        let mut pairs: Vec<(Name, T, T)> = vec![];
        for ((n, x), (_, y)) in have.params.iter().zip(want.params.iter()) {
            pairs.push((*n, x.clone(), y.clone()));
        }
        pairs.push(("result", have.result.clone(), want.result.clone()));
        pairs.push(("else", have.error.clone(), want.error.clone()));
        for (n, x, y) in pairs {
            let (x, y) = (self.subst(&x, &mine), self.subst(&y, &b));
            // A result that may be written serves whoever only reads it.
            let more = matches!((&x, &y), (T::Ref("mut", x), T::Ref("", y)) if n == "result" && x == y);
            if x != y && !more {
                let o = d.owner.unwrap_or("");
                self.err(d.node.l, "contract-mismatch", format!("{o}.{} {n}: {y} in {face}, here {x}", d.name));
            }
        }
    }
    /// Is a place of this function one its header must name? A place behind
    /// a `&` parameter, a static of its own module, and a place that is not
    /// known are; a `&mut`/`&out` parameter's places are its parameter's
    /// (a lock through it still counts), and an owned place is its own.
    fn external_place(&mut self, i: Di, a: Name, b: Name) -> bool {
        if b.is_empty() || b == "?" {
            return true;
        }
        let head = b.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
        let d = self.d(i);
        let sig = self.signature(i);
        if let Some((_, t)) = sig.params.iter().find(|x| &*x.0 == head) {
            return match t.mode() {
                Some("") => true,
                Some("mut") | Some("out") => matches!(a, "lock" | "dispatch"),
                _ => false,
            };
        }
        if let Some(decl) = self.m(d.m).d.get(head) {
            return self.d(*decl).kind == "static";
        }
        true
    }
    /// Do the stated uses cover this one place use? The stated place must
    /// be the origin or contain it, part for part; a lock also stands where
    /// the need itself is a key by type (a joined lock), whose key the
    /// stated lock's key matches.
    fn use_covered(&mut self, f: Di, have: &[Use], a: Name, b: Name, atomic_too: bool) -> bool {
        let covers = |w: &Use, kinds: &[&str]| kinds.contains(&&*w.0) && place_covers(&w.1, &b);
        // `of M` stands for the places only M may name: a static of M, and a
        // place behind a parameter whose type is declared in M (a private
        // field of its record, reached by a call of M's).
        let head0 = b.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
        for u in have.iter().filter(|u| u.0 == "of" && u.1 != "Self") {
            let Some(mm) = self.module_named(u.1) else { continue };
            let sig = self.signature(f);
            if let Some((_, t)) = sig.params.iter().find(|x| &*x.0 == head0) {
                let mut t = t.clone();
                while t.is_ref() {
                    t = t.deref().clone();
                }
                if t.decl().is_some_and(|x| self.d(x).m == mm) {
                    return true;
                }
            }
            if self.m(mm).d.get(head0).is_some_and(|x| self.d(*x).kind == "static") {
                return true;
            }
        }
        // Naming a `per_context` static to take this context's own place
        // (11.8) touches no place of another party, and no uses item
        // covers it: the touch needs no statement.
        if a == "touch" {
            let decl = self.m(self.d(f).m).d.get(head0).copied();
            let pc = decl.is_some_and(|x| self.d(x).kind == "static") && decl.is_some_and(|x| self.own_type(x).deref().n() == "per_context");
            if pc {
                return true;
            }
        }
        match a {
            "atomic" => have.iter().any(|u| covers(u, &["read", "write", "shared", "lock"])),
            "read" => have.iter().any(|u| covers(u, &["read", "write", "shared"]) || atomic_too && covers(u, &["lock"])),
            "write" => have.iter().any(|u| covers(u, &["write", "shared"]) || atomic_too && covers(u, &["lock"])),
            "shared" => have.iter().any(|u| covers(u, &["shared", "read", "write"])),
            "touch" => have.iter().any(|u| matches!(u.0, "read" | "write" | "shared" | "lock") && place_related(&u.1, &b)),
            "lock" => {
                if have.iter().any(|u| u.0 == "lock" && place_covers(&u.1, &b)) {
                    return true;
                }
                let head = b.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
                let sig = self.signature(f);
                let rooted = sig.params.iter().any(|x| &*x.0 == head)
                    || self.m(self.d(f).m).d.get(head).is_some();
                if rooted {
                    return false;
                }
                let kb = self.lock_place(f, b);
                for u in have.iter().filter(|u| u.0 == "lock") {
                    let kp = self.lock_place(f, u.1);
                    if kp == kb || place_covers(&kp, &kb) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }
    fn check_against_interface(&mut self, i: Di, of: Di, need: &Uses) {
        let (d, face) = (self.d(i), self.d(of));
        let Some(part) = face.part(d.name) else { return };
        self.check_types_against(i, part, face.name);
        let e = self.effects(i);
        // What the implementation states binds its body, as for a `pub`
        // function: a body that does more than its own header is refused.
        if !d.uses.is_empty() {
            self.check_stated(i, &e, need);
        }
        let have_raw = self.d(part).uses.clone();
        if have_raw.contains(&("of", "Self")) {
            return;
        }
        // The interface part's uses, resolved in the interface's module and
        // renamed to the implementation's parameters by position; the
        // implementation's needs arrive resolved from their own places.
        // Both what the body needs and what the implementation states must
        // stand in the interface's uses, every kind included: a `read`, a
        // `write`, a `shared`, an atomic place behind a borrow, a lock.
        let (isig, fsig) = (self.signature(part), self.signature(i));
        let have_raw: Vec<Use> = have_raw.iter().map(|u| self.canonical_use(face.m, *u)).collect();
        let have: Vec<Use> = rename_places(&isig, &fsig, &have_raw);
        let mut todo: Uses = Uses::new();
        for u in e.iter().filter(|u| place_kind(u.0)) {
            todo.insert(*u);
        }
        for u in need.iter().filter(|u| !place_kind(u.0)) {
            todo.insert(*u);
        }
        for u in d.uses.iter().map(|u| self.canonical_use(d.m, *u)) {
            todo.insert(u);
        }
        let (o, n) = (d.owner.unwrap_or(""), d.name);
        for (a, b) in todo {
            let covered = if place_kind(a) {
                // A place of the implementation's own (an owned local, a
                // `&mut` parameter's atomic) is no concern of the interface;
                // what the implementation states itself is checked as stated.
                let stated_it = d.uses.iter().map(|u| self.canonical_use(d.m, *u)).any(|u| u == (a, b));
                (stated_it || self.external_place(i, a, b)) && self.use_covered(i, &have, a, b, e.contains(&("atomic", b)))
            } else {
                self.stated(face.m, &have, a, b)
            };
            if !covered {
                self.err(d.node.l, "contract-mismatch", format!("{o}.{n} uses {a} {}, {}.{n} does not", b.replace('#', "."), face.name));
            }
        }
    }
    /// Do the stated uses contain this one? `wait` and `wait confirmation` are parts of `wait event`, and `ask p` stands for every question and
    /// call to the party `p`. Both sides are resolved names (module and
    /// declaration, from the place each was written): a needed `ask` or
    /// `send` stands only for the declaration it resolves to, or, for `ask`,
    /// for a question or call addressed to the party a stated `ask` names.
    /// No name is ever matched by its last part or by a shared prefix.
    pub fn stated(&self, m: Mi, have: &[Use], a: Name, b: Name) -> bool {
        let have: Vec<Use> = have.iter().map(|u| self.canonical_use(m, *u)).collect();
        let event = have.contains(&("wait", "event"));
        if a == "wait" && matches!(b, "" | "event" | "confirmation") {
            // `wait` and `wait confirmation` are parts of `wait event`
            // (line 1097): the whole covers each part, but one part does
            // not cover the other, nor the whole.
            return have.contains(&("wait", b)) || (b != "event" && event);
        }
        if matches!(a, "ask" | "send") {
            let need = self.canonical_use(m, (a, b));
            if have.contains(&need) {
                return true;
            }
            if a == "ask" {
                if let Some(key) = self.use_key(need.1) {
                    if let Some(party) = self.addressed.get(&key).copied() {
                        let p = name(&format!("{}#{}", self.m(party.0).name, party.1));
                        return have.iter().any(|u| u.0 == "ask" && u.1 == p);
                    }
                }
            }
            return false;
        }
        covers(&have, a, bare(b))
    }
    /// A public function states what it uses.
    fn check_stated(&mut self, i: Di, e: &Uses, need: &Uses) {
        let d = self.d(i);
        let l = d.node.l;
        let have: Vec<Use> = d.uses.iter().map(|u| self.canonical_use(d.m, *u)).collect();
        let missing = |s: &mut Sem, text: String| s.err(l, "contract-missing", format!("{} {text}", d.name));
        // Every place the body touches behind a borrow, a static, or a place
        // that is not known: each origin, one by one, must be covered by a
        // stated place that is that place or contains it. An origin that is
        // only known coarsely (a call result through its `from`) needs a
        // statement for all of it; an unknown origin is refused, never
        // skipped. The same for `touch`, `read`, `write`, `shared` and locks.
        let mut todo: Vec<Use> = e.iter().filter(|u| place_kind(u.0)).copied().collect();
        todo.sort();
        todo.dedup();
        for (a, b) in todo {
            if !self.external_place(i, a, b) {
                continue;
            }
            let atomic_too = e.contains(&("atomic", b));
            if !self.use_covered(i, &have, a, b, atomic_too) {
                let text = match a {
                    "touch" => format!("touches {b}"),
                    "atomic" => format!("uses atomic {b}"),
                    _ => format!("uses {a} {}", b.replace('#', ".")),
                };
                missing(self, text);
            }
        }
        for (a, b) in need {
            if place_kind(*a) {
                continue;
            }
            if !self.stated(d.m, &have, *a, *b) {
                missing(self, format!("uses {a} {}", b.replace('#', ".")));
            }
        }
    }
    /// The code that interrupts neither waits nor takes locks that the interrupted code may hold.
    fn check_handler(&mut self, i: Di, e: &Uses) {
        let d = self.d(i);
        let kind = on_kind(&d.on);
        let text = d.node.text();
        let head = &text[..text.len().min(300)];
        let fatal = self.known(i).fatal.clone();
        let waits = |u: &&Use| matches!(**u, ("wait", "" | "confirmation" | "event") | ("switch", ""));
        if matches!(kind, "interrupt" | "exception")
            && !head.contains(".fatal")
            && e.difference(&fatal).any(|u| waits(&u))
        {
            self.err(d.node.l, "wait-misplaced", format!("{} uses {}", d.name, shown(e.iter().copied())));
        }
        // An interrupt entry runs in the middle of a context and has no
        // place (11.8): taking a per-context place there is refused.
        if matches!(kind, "interrupt" | "exception") && !head.contains(".fatal") {
            for (_, b) in e.iter().filter(|u| u.0 == "touch") {
                let hd = b.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
                let mut pc = false;
                for m in self.all_mods() {
                    let x = self.m(m).d.get(hd).copied();
                    let is_static = x.is_some_and(|x| self.d(x).kind == "static");
                    if is_static && x.is_some_and(|x| self.own_type(x).deref().n() == "per_context") {
                        pc = true;
                        break;
                    }
                }
                if pc {
                    self.err(d.node.l, "interrupt-deadlock", format!("{} takes {b}", d.name));
                }
            }
        }
        if kind == "exception" || !kind.is_empty() && head.contains("unmaskable") {
            let locks: Vec<Name> = e.iter().filter(|u| u.0 == "lock").map(|u| self.lock_place(i, u.1)).collect();
            for b in locks {
                if self.levels.get(&self.named_key(d.m, name(b.trim_end_matches("[]")))) == Some(&".unmaskable") {
                    continue;
                }
                self.err(d.node.l, "interrupt-deadlock", format!("{} takes {b}", d.name));
            }
        }
    }
    fn check_data(&mut self, i: Di) {
        let (d, fields) = (self.d(i), self.fields(i));
        for (n, _) in fields.iter().filter(|_| d.kind == "record") {
            let own = self.methods.get(&((d.m, d.name), *n)).is_some_and(|q| self.d(*q).m == d.m);
            if own {
                self.err(d.node.l, "name-twice", format!("field and method {}.{n}", d.name));
            }
        }
        if d.kind == "union" {
            self.check_codes(i);
            return;
        }
        let mut f = Fun::new(self, i);
        f.vars.push(fields.iter().map(|(n, t)| (*n, Var { t: t.clone(), change: Change::No, l: 0 })).collect());
        for me in d.node.all(&["member", "place"]).filter(|m| m.c[0].is(&["invariant"])) {
            let x = ast::expr(me.c[1].node().unwrap());
            f.clause = true;
            let t = f.ex(&x, &boolean());
            f.expect(&boolean(), &t, x.l, "invariant ");
        }
        f.clause = false;
        f.vars.clear();
        f.vars.push(vec![]);
        for m in d.node.all(&["member"]).filter(|m| !m.has("invariant")) {
            let Some(x) = m.one("expr").map(ast::expr) else { continue };
            let Some((n, want)) = fields.iter().find(|q| q.0 == m.names()[0]) else { continue };
            let t = f.ex(&x, want);
            f.expect(want, &t, x.l, &format!("{n} "));
        }
    }
    fn check_value(&mut self, i: Di) {
        let d = self.d(i);
        let mut t = self.own_type(i);
        self.check_boundary(d.name, &t, d.node.l);
        if let Some(x) = super::typ::expr_of(&d) {
            let mut f = Fun::new(self, i);
            f.vars.push(vec![]);
            let r = f.ex(&x, &t);
            f.expect(&t, &r, x.l, &format!("{} ", d.name));
            let mut statics = vec![];
            x.visit(&mut |y| statics.extend(y.id().filter(|_| d.kind == "const")));
            for n in statics {
                if self.find_kind(d.m, n, "static").is_some() {
                    self.err(d.node.l, "not-constant", n);
                }
            }
        }
        if d.kind == "static" {
            while let Some(x) = t.element() {
                t = x.clone();
            }
            let record = t.decl().is_some_and(|d| self.d(d).kind == "record");
            if !among(SHARED, t.n()) && !record {
                self.err(d.node.l, "unshared-static", format!("{}: {t}", d.name));
            }
        }
    }
    /// What a channel, a question or the disk carries has a form outside the program;
    /// what comes in of it has every bit pattern a value (`any_bits`, 12.2): both ways
    /// for a channel, the answer for a question. Durable memory carries `wire` only;
    /// its invariant is kept at every store and `persist` instead (`crash-unsafe`, 10.6).
    fn check_boundary(&mut self, n: Name, t: &T, l: usize) {
        let carried = match t.n() {
            "channel" | "question" | "signed_question" => t.args(),
            "durable" => &t.args()[..1],
            _ => return,
        };
        for (i, x) in carried.iter().enumerate() {
            let incoming = t.n() == "channel" || i > 0;
            if !self.wire(x)
                || incoming && !self.any_bits(x)
                || t.n() != "durable" && self.atomic_inside(x)
            {
                self.err(l, "outside-type", format!("{n}: {x}"));
            }
        }
    }
    fn check_entity(&mut self, i: Di) {
        let d = self.d(i);
        let (l, n) = (d.node.l, d.name);
        let t = self.typ(d.node.the("name_type"), d.m, &d.gen_names(), None);
        self.check_boundary(n, &t, l);
        let text = d.node.text();
        let to = rx(r"\)to(\w+);?$").cap(&text).map(|c| name(c.g(1)));
        if let Some(p) = to.filter(|p| t.n() == "traffic_keys" && self.public_party(d.m, p)) {
            self.err(l, "flow-forbidden", format!("{n}: keys that {p} knows, whose level is public"));
        }
        let Some(k) = t.decl().filter(|k| self.d(*k).has("kind")) else {
            self.err(l, "declaration-argument", format!("{n}: {t} is no kind"));
            return;
        };
        let kind = self.d(k).name;
        self.check_entity_arguments(i, k);
        if kind == "outside_call" {
            self.check_outside_call(i, &t);
        }
        if among(ADDRESSED, kind) != d.node.has("to") {
            self.err(l, "declaration-argument", format!("{n}: to"));
        }
    }
    fn check_entity_arguments(&mut self, i: Di, k: Di) {
        let (d, kind) = (self.d(i), self.d(k).name);
        let (l, fields) = (d.node.l, self.fields(k));
        let given = d.node.one("arguments").map(ast::args);
        let optional = |t: &T| t.n() == "optional";
        let mut need: BTreeSet<Name> = fields.iter().filter(|f| !optional(&f.1)).map(|f| f.0).collect();
        if given.is_none() && matches!(kind, "platform" | "accelerator" | "device") {
            need.clear();
        }
        if kind == "workers" {
            need.insert("domain"); // `source.rs` writes it where the module has one domain
        }
        let mut f = Fun::new(self, i);
        f.vars.push(vec![]);
        f.free = kind != "driver";
        let want = if f.free { T::Any } else { T::Nil };
        let mut at = 0;
        for (n, x) in given.unwrap_or_default() {
            let n = n.unwrap_or_else(|| {
                at += 1;
                fields.get(at - 1).map_or("", |f| f.0)
            });
            if !fields.iter().any(|f| f.0 == n) {
                f.err(l, "declaration-argument", format!("{kind} has no {n}"));
                continue;
            }
            need.remove(n);
            if kind == "driver" && matches!(x.k, crate::base::ast::K::Id(_)) {
                // `driver[I](ready)` names the place that serves the role; it is not
                // copied out of it, so it stands by name, never by value.
                f.ex_place(&x);
            } else {
                f.ex(&x, &want);
            }
        }
        if !need.is_empty() {
            let need: Vec<Name> = need.into_iter().collect();
            self.err(l, "declaration-argument", format!("{}: {} missing", d.name, need.join(", ")));
        }
    }
    fn check_outside_call(&mut self, i: Di, t: &T) {
        let d = self.d(i);
        let Some(ft) = t.arg(0).decl().filter(|f| self.d(*f).kind == "type") else { return };
        let f = self.function_of(ft);
        let (s, text) = (self.signature(f), d.node.text());
        let call = self.system_call(i).filter(|_| !text.contains("size:") && !text.contains("stack:"));
        if let Some(call) = call {
            for b in self.system.clone().arguments(&call, &s.params).0 {
                self.err(d.node.l, "outside-type", format!("{}: {b}", d.name));
            }
        }
        if let Some(b) = self.system_call(i).and_then(|c| self.system.clone().result(&c, &s.result)) {
            self.err(d.node.l, "outside-type", format!("{}: {b}", d.name));
        }
        if [&s.result, &s.error].iter().any(|t| rx(r"\bown\[").is(&t.to_string())) {
            self.err(d.node.l, "outside-type", format!("{} promises {}", d.name, s.result));
        }
    }
    fn check_interfaces(&mut self) {
        for i in self.all_mods().flat_map(|m| self.m(m).all()).collect::<Vec<_>>() {
            let d = self.d(i);
            for (_, f) in d.parts.iter().filter(|_| d.kind == "interface") {
                if self.d(*f).kind == "fn" && self.known(*f).clauses.is_empty() {
                    self.enter(i);
                    self.signature(*f);
                    Fun::new(self, *f).run();
                }
            }
        }
    }
    /// No entry waits for itself through others.
    fn check_joins(&mut self) {
        let mut waits: BTreeMap<Name, (Di, Vec<Name>)> = BTreeMap::new();
        for i in self.all_mods().flat_map(|m| self.m(m).all()).collect::<Vec<_>>() {
            let d = self.d(i);
            if d.kind == "fn" && d.on.is_some() && d.body.is_some() {
                let e = self.effects(i);
                waits.insert(d.name, (i, e.iter().filter(|u| u.0 == "join").map(|u| u.1).collect()));
            }
        }
        for (n, (i, first)) in &waits {
            let (mut seen, mut todo) = (BTreeSet::new(), first.clone());
            while let Some(x) = todo.pop() {
                if x == *n {
                    self.enter(*i);
                    let l = self.d(*i).at.2;
                    self.err(l, "lock-order", format!("{n} joins itself through {}", first.join(", ")));
                    break;
                }
                if seen.insert(x) {
                    todo.extend(waits.get(x).into_iter().flat_map(|w| &w.1));
                }
            }
        }
    }
    /// The locks of a driver of the library are of the level of interrupts.
    fn check_drivers(&mut self) {
        let form = rx(r"^declare(\w+):driver\[(?:\w+\.)?(\w+)(?:\[[\w.]*\])?\]\((\w+)\)");
        for m in self.programs() {
            for i in self.m(m).all() {
                let d = self.d(i);
                let text = d.node.text();
                let Some(q) = form.cap(&text).filter(|_| d.kind == "declare") else { continue };
                let (face, state) = (name(q.g(2)), name(q.g(3)));
                let Some(v) = self.find_kind(m, state, "static") else { continue };
                let of = self.d(v).node.text();
                for k in self.method_order.clone() {
                    self.check_driver(self.methods[&k], face, &of, (i, state));
                }
            }
        }
    }
    fn check_driver(&mut self, f: Di, face: Name, state_text: &str, (i, state): (Di, Name)) {
        let d = self.d(f);
        let of = d.implements.map(|x| self.d(x));
        let fits = of.is_some_and(|x| x.name == face && self.m(x.m).is_language());
        if !fits || !state_text.contains(d.owner.unwrap_or("?")) || (face, d.name) == ("Carrier", "receive") {
            return;
        }
        let locks: Vec<Name> = self.uses_of(f).iter().filter(|u| u.0 == "lock").map(|u| self.lock_place(f, u.1)).collect();
        for b in locks {
            let level = self.levels.get(&self.named_key(d.m, name(b.trim_end_matches("[]"))));
            if !matches!(level, Some(&(".interrupt" | ".unmaskable"))) {
                self.enter(i);
                let l = self.d(i).node.l;
                self.err(l, "lock-order", format!("the driver {state} takes {b}, which is not of level .interrupt"));
            }
        }
    }
    /// The modules of the program that a module uses, itself included.
    fn below(&self, m: Mi, seen: &mut Vec<Mi>) {
        if seen.contains(&m) {
            return;
        }
        seen.push(m);
        for (_, p, _) in &self.m(m).uses {
            let found = [p.len(), p.len() - 1].iter().find_map(|k| self.module_named(&p[..*k].join(".")));
            if let Some(x) = found.filter(|x| !self.m(*x).is_std()) {
                self.below(x, seen);
            }
        }
    }
    /// Does a module stand below a hosted program, one whose entry is `on start`?
    /// A kernel program (entry `on arrival(.kernel)`) is no hosted program.
    pub(crate) fn hosted_below(&self, m: Mi) -> bool {
        let starts = rx(r"\bon ?start ?\(");
        for p in self.programs() {
            let module = self.m(p).clone();
            let hosted = module.all().into_iter().any(|i| {
                let d = self.d(i);
                d.kind == "fn" && on_kind(&d.on) == "start" && starts.is(&spaced(&d.node))
            });
            if !hosted {
                continue;
            }
            let mut seen = vec![];
            self.below(p, &mut seen);
            if seen.contains(&m) {
                return true;
            }
        }
        false
    }
    /// A program names a carrier for each party that something of it goes to, and the names of a party differ.
    fn check_carriers(&mut self) {
        let starts = rx(r"\bon ?(start ?\(|arrival ?\( ?\. ?kernel)");
        for m in self.programs() {
            let module = self.m(m).clone();
            let first = module.all().into_iter().any(|i| {
                let d = self.d(i);
                d.kind == "fn" && matches!(on_kind(&d.on), "start" | "arrival") && starts.is(&spaced(&d.node))
            });
            if !first || rx(r"^(?:block|p\d+_\d+$)").is(module.name) {
                continue;
            }
            let mut seen = vec![];
            self.below(m, &mut seen);
            let entities: Vec<Di> =
                seen.iter().flat_map(|q| self.m(*q).all()).filter(|i| self.d(*i).kind == "declare").collect();
            self.check_program(module.name, &entities);
        }
    }
    fn check_program(&mut self, program: Name, entities: &[Di]) {
        let texts: Vec<String> = entities.iter().map(|i| self.d(*i).node.text()).collect();
        let parties: BTreeSet<Name> = (entities.iter().zip(&texts))
            .filter(|(_, t)| rx(r"^(?:pub)?declare\w+:party").is(t))
            .map(|(i, _)| self.d(*i).name)
            .collect();
        let carrier = rx(r":driver\[(?:\w+\.)?Carrier\[([\w.]+)\]\]");
        let carried: BTreeSet<String> =
            texts.iter().filter_map(|t| carrier.cap(t)).map(|c| last_part(c.g(1)).to_string()).collect();
        let goes = rx(r"^(?:pub)?declare(\w+):(channel|question|signed_question|session)\[.*?to([\w.]+);?$");
        let mut hashes: HashMap<(String, u64), String> = HashMap::new();
        for (i, t) in entities.iter().zip(&texts) {
            let Some(z) = goes.cap(t) else { continue };
            let (n, to) = (z.g(1).to_string(), last_part(z.g(3)).to_string());
            if !parties.contains(to.as_str()) {
                continue;
            }
            let d = self.d(*i);
            self.enter(*i);
            if !carried.contains(&to) {
                self.err(d.node.l, "role-unfilled", format!("{n} goes to {to}, for which {program} names no carrier"));
            }
            let hash = crate::base::sha::first_word(&format!("{}.{n}", self.m(d.m).name));
            if let Some(o) = hashes.insert((to, hash), n.clone()) {
                self.err(d.node.l, "name-twice", format!("{n} and {o} have one hash"));
            }
        }
    }
    /// A module of the library is named by `use`.
    fn check_library_names(&mut self) {
        let library: BTreeSet<&str> =
            self.mods.iter().filter(|m| m.name.starts_with("std.")).map(|m| last_part(m.name)).collect();
        for q in self.srcs.clone().iter() {
            let (n, continued) = q.module();
            let Some(m) = self.module_named(n).filter(|_| !q.is_std() && !continued && !is_std(n)) else { continue };
            let blank = |c: &crate::base::rx::Cap| rx(r"[^\n]").replace(c.g(0), |_| " ".into());
            let t = rx(r"//[^\n]*|\buse [^;]*;").replace(&q.text, blank);
            let t = rx(r#""(?:[^"\\]|\\.)*""#).replace(&t, |c| " ".repeat(c.g(0).len()));
            for z in rx(r"(?<![\w.])([a-z_]+)\s*\.\s*[a-zA-Z_]").all(&t) {
                let n = z.g(1);
                let module = self.m(m);
                let of_item = |n: &str| module.uses.iter().any(|u| u.1.len() > 1 && u.1[u.1.len() - 2] == n);
                if !library.contains(n) || module.uses(name(n)).is_some() || of_item(n) || module.d.contains_key(n) {
                    continue;
                }
                let own = format!(
                    r"\b(let|mut|for|with|[(,])\s*(mut )?{n}\b\s*[:=,)]|\b{n}\s*:|for {n} in|[(,] ?{n}\)|{n} = "
                );
                if self.core_d(n).is_none() && !rx(&own).is(&t) && !self.bad_syntax.contains(&m) {
                    self.at = (q.file, q.line);
                    let l = t[..z.start()].matches('\n').count() + 1;
                    self.err(l, "name-unknown", format!("{n}: no use std.{n}"));
                }
            }
        }
    }
}

/// The names that the paths and the primaries below begin with.
fn heads(x: &Np, all: &mut BTreeSet<Name>) {
    x.visit(&mut |n: &Node| {
        if matches!(n.n, "path" | "primary") && n.c.first().is_some_and(|c| c.is(&["IDENT"])) {
            all.insert(n.c[0].s());
        }
    });
}

fn way_back(needs: &BTreeMap<Name, BTreeSet<Name>>, n: Name) -> Option<Vec<Name>> {
    let (mut todo, mut seen) = (vec![(n, vec![n])], BTreeSet::new());
    while let Some((a, way)) = todo.pop() {
        for b in needs.get(a).into_iter().flatten() {
            let next = [&way[..], &[*b]].concat();
            if *b == n {
                return Some(next);
            }
            if seen.insert(*b) {
                todo.push((*b, next));
            }
        }
    }
    None
}

/// Does a stated use cover this one?
/// The name of a lock behind `after`: a static, or `Type.field`.
fn after_name(p: &str) -> Name {
    let p: Vec<&str> = p.split('.').collect();
    let n = p.len();
    let field = n > 1 && p[n - 2].starts_with(|c: char| c.is_uppercase());
    name(&p[if field { n - 2 } else { n - 1 }..].join("."))
}

fn covers(have: &[Use], a: Name, b: &str) -> bool {
    // A declaration named by `ask` or `send` is covered only by itself: a
    // prefix of its resolved name names no declaration. Other uses name a
    // place, and a place's prefix is its part (`read x` covers `x.field`).
    if matches!(a, "ask" | "send") {
        return have.iter().any(|(x, y)| *x == a && *y == b);
    }
    have.iter().any(|(x, y)| *x == a && (*y == b || b.is_empty() || b.starts_with(y)))
}

/// The text with the word `on` apart from what follows.
fn spaced(x: &Np) -> String {
    x.text().replace("onstart", " on start").replace("onarrival", " on arrival")
}

impl Fun<'_> {
    pub fn run(&mut self) {
        let facing = std::mem::replace(&mut self.c.facing, false);
        self.parts();
        self.c.facing = facing;
    }
    fn parts(&mut self) {
        let (d, s) = (self.d.clone(), self.c.signature(self.i));
        self.c.count.functions += 1;
        let var = |(n, t): &(Name, T)| {
            let change = if d.mutable.contains(n) { Change::Yes } else { Change::No };
            (*n, Var { t: t.clone(), change, l: d.node.l })
        };
        self.vars = vec![s.params.iter().map(var).collect()];
        for (n, t) in &s.params {
            if matches!(t.deref().n(), "quiet" | "steady") {
                self.spinning.push(format!("{} {n}", t.deref().n()));
            }
        }
        if matches!(on_kind(&d.on), "interrupt" | "exception") {
            self.spinning.push("the interrupted code".into());
        }
        for (kind, c) in &d.clauses {
            let x = ast::expr(c);
            self.c.k(self.i).clauses.push((kind, x.clone()));
            let early = matches!(*kind, "requires" | "range" | "decreases");
            let late = |y: &Ep| matches!(y.k, K::Id("result" | "error" | "old" | "unchanged"));
            if early && x.any(&mut |y| late(y)) && self.get("result").or(self.get("error")).is_none() {
                self.err(x.l, "name-unknown", format!("{kind} is about the call before it runs"));
            }
            let before = std::mem::replace(&mut self.clause, true);
            // The caller has to establish it, so it names what a caller can name.
            self.c.facing = matches!(*kind, "requires" | "range") && self.c.faces(self.i);
            match *kind {
                "requires" | "range" | "ensures" | "ensures else" => {
                    let t = self.ex(&x, &boolean());
                    self.expect(&boolean(), &t, x.l, &format!("{kind} "));
                }
                "decreases" => {
                    self.ex(&x, &T::Nil);
                }
                _ => {}
            }
            self.clause = before;
            self.c.facing = false;
        }
        if let Some(on) = &d.on {
            self.check_on(on, &s.params);
        }
        let Some(body) = &d.body else { return };
        let body = Arc::new(ast::block(body));
        self.c.k(self.i).body = Some(body.clone());
        self.block(&body, None);
        if self.moved.is_some() {
            self.ends_check(d.node.l, &std::collections::BTreeSet::new());
            self.check_end(0, d.node.l, "the end of the function", false);
            if s.result.is_never() {
                self.err(d.node.l, "return-missing", format!("{} returns but its result is never", d.name));
            } else if !s.result.is_unit() {
                self.err(d.node.l, "return-missing", d.name);
            }
        }
    }
    /// The names in the clause `on`, and a group that has the subgroup it names.
    fn check_on(&mut self, o: &Ep, params: &Fields) {
        if o.id().or(o.call().and_then(|c| c.0.id())).is_some_and(|k| matches!(k, "start" | "worker" | "test"))
            && !o.call().is_some_and(|c| c.1.iter().any(|a| a.0 == Some("domain")))
        {
            // A test of a module without a domain gets one of its own.
            let test = o.id().or(o.call().and_then(|c| c.0.id())) == Some("test");
            if test && !rx(r"(?m)^(pub )?declare \w+: domain\(").is(&self.c.m(self.m).text) {
                return;
            }
            self.err(o.l, "declaration-argument", "domain: the module has not exactly one");
        }
        let Some((f, ar)) = o.call() else { return };
        let kind = f.id().unwrap_or("");
        let result = self.c.signature(self.i).result.clone();
        if kind == "test" && !(params.is_empty() && (result.is_unit() || result == boolean())) {
            self.err(o.l, "type-mismatch", "a test has no parameters and gives nothing or a bool");
        }
        let number = |z: &Ep| match z.k {
            K::Lit("INT", t) => super::typ::number_literal(t),
            _ => None,
        };
        let (mut group, mut subgroup) = (None, None);
        for (n, x) in ar {
            let n = n.unwrap_or("");
            if kind == "test" && !matches!(n, "domain" | "stack") || matches!(kind, "start" | "worker") && !matches!(n, "domain" | "stack" | "count" | "endless") {
                self.err(o.l, "argument-mismatch", format!("on {kind} has no {n}"));
            }
            let mut names = vec![];
            named_in(x, &mut names);
            for y in names {
                let known = params.iter().any(|p| p.0 == y);
                if !known && self.c.find(self.m, y).is_none() {
                    self.err(o.l, "name-unknown", format!("{y} in the clause on"));
                }
            }
            match (n, &x.k) {
                ("group", K::Arr(zs)) if kind == "grid" => group = zs.iter().map(number).product(),
                ("group", _) if kind == "grid" => group = number(x),
                ("subgroup", _) => subgroup = Some(x),
                ("domain", _) if !matches!(self.c.find(self.m, Self::txt(x)), Some(Named::D(_))) => {
                    self.err(x.l, "name-unknown", Self::txt(x));
                }
                _ => {}
            }
        }
        if let (Some(z), Some(g)) = (subgroup, group) {
            if g < 4 || number(z).is_some_and(|z| z == 0 || g % z != 0) {
                self.err(o.l, "kernel-form", format!("a group of {g} lanes has no such subgroup"));
            }
        }
    }
}

/// The names that stand for values, not the names of fields and called functions.
fn named_in(x: &Ep, all: &mut Vec<Name>) {
    match &x.k {
        K::Id(n) => all.push(n),
        K::Call(f, a) => {
            a.iter().for_each(|y| named_in(&y.1, all));
            if f.id().is_none() {
                named_in(f, all);
            }
        }
        _ => x.parts().into_iter().for_each(|y| named_in(y, all)),
    }
}
