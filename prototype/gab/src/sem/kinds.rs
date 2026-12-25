//! Properties of types: linear, unique, plain, sized, what goes over a wire.
use super::ty::*;
use super::{is_std, Decl, Sem};
use crate::base::name::{name, Name};
use std::sync::Arc;

type Seen<'a> = Option<&'a Chain<'a>>;
/// The types a question is already asked about.
struct Chain<'a> {
    t: &'a T,
    up: Seen<'a>,
}
/// Is the question about this type open already? `Some(false)`: this very type, which adds nothing.
/// `Some(true)`: a declaration that holds itself with ever larger arguments, for which the strict answer is taken.
fn again(mut s: Seen, t: &T) -> Option<bool> {
    let mut deep = 0;
    while let Some(c) = s {
        if c.t.n() == t.n() {
            if c.t == t {
                return Some(false);
            }
            deep += 1;
            if deep == 16 {
                return Some(true);
            }
        }
        s = c.up;
    }
    None
}

/// Kinds of an attribute `@opaque(.k)`: they say it themselves.
fn sealed(d: &Decl) -> bool {
    d.has("opaque")
}

impl Sem {
    /// A number of the policy that the module declares.
    pub fn policy_number(&self, m: Mi, word: &str) -> Option<usize> {
        let of = |d: &Decl| {
            let t = d.node.text();
            let after = t.split_once("policy(")?.1.split_once(&format!("{word}:"))?.1.to_string();
            after.replace('_', "").split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
        };
        self.m(m).d.values().map(|d| self.d(*d)).filter(|d| d.kind == "declare").find_map(|d| of(&d))
    }
    /// The declaration of a named type; one of `std.core` is found by its name too.
    fn decl_of(&self, t: &T) -> Option<(Di, Arc<Decl>)> {
        let i = t.decl().or_else(|| self.core_d(t.n()))?;
        Some((i, self.d(i)))
    }
    /// The members without changing anything: they are known once `prepare_fields` ran.
    pub fn members_of(&self, i: Di, t: &T) -> Vec<T> {
        let d = self.d(i);
        let b = d.gens.iter().map(|g| g.0).zip(t.args().iter().cloned()).collect();
        match &self.known(i).fields {
            Some(f) => f.iter().map(|x| self.subst(&x.1, &b)).collect(),
            None => vec![],
        }
    }
    /// Asks for the fields of every type once, so that questions about types change nothing.
    pub fn prepare_fields(&mut self) {
        for i in 0..self.decls.len() as u32 {
            if self.d(Di(i)).is_data() {
                self.enter(Di(i));
                self.fields(Di(i));
            }
        }
    }
    /// Must a value of the type be consumed?
    pub fn linear(&self, t: &T) -> bool {
        self.linear_in(t, None)
    }
    fn linear_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Gen(g) => self.linear_gens.contains(g),
            T::Array(_, t) => self.linear_in(t, seen),
            T::Tuple(p) => p.iter().any(|x| self.linear_in(&x.1, seen)),
            T::N(n, a, ..) => {
                if is_primitive(n) {
                    return false;
                }
                if *n == "link" {
                    return true;
                }
                if *n == "Self" {
                    return self.linear_gens.contains("Self");
                }
                if *n == "NotStarted" && a.iter().skip(1).any(|x| self.linear_in(x, seen)) {
                    return true;
                }
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let Some((i, d)) = self.decl_of(t) else { return false };
                if d.has("linear") || sealed(&d) {
                    return d.has("linear");
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().any(|x| self.linear_in(x, Some(&next)))
            }
            _ => false,
        }
    }
    /// A bound that says nothing of a copy: `type`, and an interface that asks for none. Values of such a parameter may
    /// have to be ended.
    pub fn leaves_open(&mut self, bound: &str, m: Mi) -> bool {
        if let Some(of) = bound.strip_prefix("fields[").and_then(|x| x.strip_suffix(']')) {
            return self.leaves_open(of, m);
        }
        let b = bound.split('[').next().unwrap().trim();
        if b == "type" {
            return true;
        }
        let Some(i) = self.find_kind(m, b, "interface") else { return false };
        // Those of the language without a function name a kind of thing, not what can be done with a value; and what a
        // loop walks over ends by itself, or it is a `Draining`.
        if self.m(self.d(i).m).is_language() && (self.d(i).parts.is_empty() || matches!(b, "Walk" | "Sequence")) {
            return false;
        }
        let mut all = vec![i];
        all.extend(self.parents(i));
        let copied = super::derived::implied("copied").unwrap();
        !all.into_iter().any(|q| {
            let d = self.d(q);
            copied.contains(&d.name) || d.node.all(&["name_type"]).any(|t| copied.contains(&t.text().as_str()))
        })
    }
    /// What `free_all` would lose: a linear value that is no owner, however deep below owners it lies.
    pub fn lost_by_free_all(&self, t: &T) -> bool {
        self.lost_in(t, None)
    }
    fn lost_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Array(_, t) | T::Slice(t) => self.lost_in(t, seen),
            T::Tuple(p) => p.iter().any(|x| self.lost_in(&x.1, seen)),
            T::Dyn(i) => self.ends_itself(i),
            T::N("own", a, ..) if a.get(1).is_none_or(|h| !h.to_string().ends_with("block")) => {
                self.lost_in(&a[0], seen)
            }
            T::N("published", a, ..) => a.iter().any(|x| self.lost_in(x, seen)),
            T::N(n, ..) if !is_primitive(n) && *n != "link" && *n != "NotStarted" => {
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let Some((i, d)) = self.decl_of(t) else { return false };
                if d.has("linear") || sealed(&d) {
                    return d.has("linear");
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().any(|x| self.lost_in(x, Some(&next)))
            }
            _ => self.linear(t),
        }
    }
    /// Does it hold a value of the kind unique, which has no copy?
    pub fn unique(&self, t: &T) -> bool {
        self.unique_in(t, None)
    }
    fn unique_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Array(_, t) if t.is_ref() => t.is_mut(),
            T::Array(_, t) => self.unique_in(t, seen),
            T::Tuple(p) => p.iter().any(|x| self.unique_in(&x.1, seen)),
            T::N(n, ..) if !is_primitive(n) => {
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let Some((i, d)) = self.decl_of(t) else { return false };
                if sealed(&d) || d.has("unique") {
                    return d.has("unique");
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().any(|x| x.is_mut() || self.unique_in(x, Some(&next)))
            }
            _ => false,
        }
    }
    pub fn movable_only(&self, t: &T) -> bool {
        self.linear(t) || self.unique(t)
    }
    /// Does the type contain one for which the property holds?
    pub fn holds(&self, t: &T, p: &dyn Fn(&T) -> bool) -> bool {
        self.holds_in(t, p, None)
    }
    fn holds_in(&self, t: &T, p: &dyn Fn(&T) -> bool, seen: Seen) -> bool {
        match t {
            T::Nil | T::Any | T::Int | T::Float | T::Const(_) | T::Gen(_) => false,
            _ if p(t) => true,
            T::Array(_, x) | T::Slice(x) | T::Dyn(x) => self.holds_in(x, p, seen),
            T::Tuple(f) => f.iter().any(|x| self.holds_in(&x.1, p, seen)),
            T::N(n, a, ..) => {
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                if a.iter().any(|x| self.holds_in(x, p, seen)) {
                    return true;
                }
                let Some((i, d)) = self.decl_of(t) else { return false };
                if sealed(&d) || !d.is_data() || is_std(self.mod_name(&d)) {
                    return false;
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().any(|x| self.holds_in(x, p, Some(&next)))
            }
            _ => false,
        }
    }
    pub fn is_native(t: &T) -> bool {
        t.n() == "vec" && matches!(t.arg(1), T::Const(".native"))
    }
    /// An opaque type that is a borrow itself.
    pub fn is_borrow(&self, t: &T) -> bool {
        t.decl().is_some_and(|d| self.d(d).has("opaque") && self.d(d).has("borrow"))
    }
    /// Is it a borrow, or has it one as a part? `hold` decides it, for every pass alike:
    /// a borrow is a part for reading or writing, a field or case of a record or union, or what
    /// a type parameter stands for, behind `own`, `unwritten`, a list, a map or an optional too.
    /// That a record is sealed hides its fields outside its module, never that it holds a borrow.
    pub fn borrows(&self, t: &T) -> bool {
        // Only whether one is held is asked, so the first one found decides.
        self.hold_in(t, &[], false) != Hold::Nothing
    }
    pub fn hold(&self, t: &T) -> Hold {
        self.hold_in(t, &[], true)
    }
    fn hold_in(&self, t: &T, seen: &[Di], full: bool) -> Hold {
        let r = match t {
            T::Ref(m, x) => {
                let mode = if m.is_empty() { Hold::Reads } else { Hold::Writes };
                if full { mode.max(self.hold_in(x, seen, full)) } else { mode }
            }
            T::Array(_, x) | T::Slice(x) => self.hold_in(x, seen, full),
            T::Tuple(f) => {
                if full {
                    f.iter().map(|x| self.hold_in(&x.1, seen, full)).fold(Hold::Nothing, Hold::max)
                } else {
                    f.iter().map(|x| self.hold_in(&x.1, seen, full)).find(|h| *h != Hold::Nothing).unwrap_or(Hold::Nothing)
                }
            }
            // A function written in a call that reads names around it holds what it reads.
            T::Const(n) if n.starts_with("literal_") => {
                if self.captured.iter().any(|(i, k)| self.d(*i).name == *n && !k.0.is_empty()) {
                    Hold::Reads
                } else {
                    Hold::Nothing
                }
            }
            T::N(n, a, ..) => {
                // What names a call or its arguments, not a value that holds them.
                // A ticket does hold what was lent to it (7.3), so it is not here.
                if matches!(*n, "item" | "handle" | "NotStarted" | "arguments") {
                    return Hold::Nothing;
                }
                let decl = self.decl_of(t);
                // Types of section 3.4 that are borrows themselves, and the rights that borrow in secret,
                // by module and name: a program may have a Counter of its own.
                let view = decl.as_ref().is_some_and(|(_, d)| {
                    d.has("borrow")
                        || matches!((self.mod_name(d), d.name), ("gabbro.core", "copying") | ("gabbro.guest", "Access" | "Exit") | ("gabbro.counters", "Counter") | ("gabbro.debug", "Watchpoint"))
                });
                let mut r = if view { Hold::Reads } else { Hold::Nothing };
                if r == Hold::Reads && !full {
                    return r;
                }
                for x in a.iter() {
                    r = r.max(self.hold_in(x, seen, full));
                    if r == Hold::Writes || r != Hold::Nothing && !full {
                        return r;
                    }
                }
                if let Some((i, d)) = decl {
                    if matches!(d.kind, "record" | "union") && !seen.contains(&i) {
                        let mut seen = seen.to_vec();
                        seen.push(i);
                        for x in self.members_of(i, t) {
                            r = r.max(self.hold_in(&x, &seen, full));
                            if r == Hold::Writes || r != Hold::Nothing && !full {
                                return r;
                            }
                        }
                    }
                }
                r
            }
            _ => Hold::Nothing,
        };
        r
    }
    /// Holds a place that types name: a pool, a device, a region. What stands in a union has no name outside its match.
    pub fn has_place(&self, t: &T) -> bool {
        match t {
            T::Array(_, x) | T::Slice(x) | T::Dyn(x) => self.has_place(x),
            T::Tuple(f) => f.iter().any(|x| self.has_place(&x.1)),
            T::N("optional", ..) => false,
            T::N("pool" | "device" | "region", ..) => true,
            T::N("own" | "locked" | "spin_locked", a, ..) if !a.is_empty() => self.has_place(&a[0]),
            T::N(..) => {
                let Some((i, d)) = self.decl_of(t) else { return false };
                let open = d.kind == "record" && !sealed(&d) && !is_std(self.mod_name(&d));
                open && self.members_of(i, t).iter().any(|x| self.has_place(x))
            }
            _ => false,
        }
    }
    /// Can processes or the outside change it at any time?
    pub fn atomic_inside(&self, t: &T) -> bool {
        self.atomic_in(t, None)
    }
    fn atomic_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Array(_, x) => self.atomic_in(x, seen),
            T::N("atomic", ..) => true,
            T::N(..) => t.decl().is_some_and(|i| {
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let next = Chain { t, up: seen };
                matches!(self.d(i).kind, "layout" | "record")
                    && self.members_of(i, t).iter().any(|x| self.atomic_in(x, Some(&next)))
            }),
            _ => false,
        }
    }
    /// Has the type a form outside the program?
    pub fn wire(&self, t: &T) -> bool {
        match t {
            T::Nil | T::Any => true,
            T::Array(_, x) => self.wire(x),
            T::N("u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "unit", ..) => true,
            T::N("le" | "be" | "device_address" | "device_part", ..) => true,
            T::N("secret", a, ..) => self.wire(&a[0]),
            T::N("vec", ..) => !Sem::is_native(t),
            T::N(n, ..) => is_float(n) || t.decl().is_some_and(|d| self.d(d).kind == "layout"),
            _ => false,
        }
    }
    /// A function value or a deadline inside: no `==`.
    pub fn incomparable(&self, t: &T) -> bool {
        self.incomparable_in(t, None)
    }
    fn incomparable_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Array(_, x) => self.incomparable_in(x, seen),
            T::N("deadline", ..) => true,
            T::N(n, a, d, _) => {
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let Some(i) = *d else {
                    return *n == "optional" && a.iter().any(|x| self.incomparable_in(x, seen));
                };
                let next = Chain { t, up: seen };
                match self.d(i).kind {
                    "type" => self.is_function_type(i),
                    "record" => self.members_of(i, t).iter().any(|x| self.incomparable_in(x, Some(&next))),
                    _ => false,
                }
            }
            _ => false,
        }
    }
    /// Does the type hold a labelled value anywhere: under `secret`, in an array or slice
    /// element, in a field of a record or a payload of a union.
    pub fn has_secret(&mut self, t: &T) -> bool {
        self.has_secret_in(t, &mut vec![])
    }
    fn has_secret_in(&mut self, t: &T, seen: &mut Vec<Name>) -> bool {
        if t.n() == "secret" {
            return true;
        }
        match t {
            T::Ref(_, x) | T::Slice(x) | T::Dyn(x) | T::Array(_, x) => self.has_secret_in(x, seen),
            T::Tuple(p) => p.iter().any(|x| self.has_secret_in(&x.1, seen)),
            T::N(n, a, ..) => {
                if a.iter().any(|x| self.has_secret_in(x, seen)) {
                    return true;
                }
                if seen.contains(n) || t.decl().is_none() {
                    return false;
                }
                seen.push(*n);
                let parts: Vec<T> = self.members(t).into_iter().map(|m| m.1).collect();
                let hit = parts.iter().any(|x| self.has_secret_in(x, seen));
                seen.pop();
                hit
            }
            _ => false,
        }
    }
    /// Is every part of the type labelled, so that a labelled call may write it?
    pub fn fully_labelled(&mut self, t: &T) -> bool {
        self.fully_labelled_in(t, &mut vec![])
    }
    fn fully_labelled_in(&mut self, t: &T, seen: &mut Vec<Name>) -> bool {
        if t.n() == "secret" {
            return true;
        }
        match t {
            T::Ref(_, x) | T::Slice(x) | T::Dyn(x) | T::Array(_, x) => self.fully_labelled_in(x, seen),
            T::Tuple(p) => p.iter().all(|x| self.fully_labelled_in(&x.1, seen)),
            T::N(n, a, ..) => {
                if *n == "optional" {
                    return a.iter().next().is_some_and(|x| self.fully_labelled_in(x, seen));
                }
                if seen.contains(n) {
                    return true;
                }
                if t.decl().is_none() {
                    return false;
                }
                seen.push(*n);
                let parts: Vec<T> = self.members(t).into_iter().map(|m| m.1).collect();
                let all = !parts.is_empty() && parts.iter().all(|x| self.fully_labelled_in(x, seen));
                seen.pop();
                all
            }
            _ => false,
        }
    }
    /// Which owners can be written through a method that mentions one of their parameters:
    /// a level in such an argument of theirs stands exactly, for it may be written there.
    pub fn prepare_writable(&mut self) {
        let methods: Vec<Di> = self.methods.values().copied().collect();
        for i in methods {
            let d = self.d(i);
            let Some(owner) = d.owner else { continue };
            let writes = {
                let sig = self.signature(i);
                sig.params.iter().any(|(_, p)| matches!(p.mode(), Some("mut" | "out")))
            };
            if !writes {
                continue;
            }
            let key = match &d.self_type {
                Some(t) => self.owner_key(t),
                None => self.named_owner(d.m, owner),
            };
            for (g, _) in &d.gens {
                self.writable.insert((key, *g));
            }
        }
        // Kinds that are written through by their nature, constructor or not.
        for n in [
            "atomic",
            "locked",
            "spin_locked",
            "rw_locked",
            "own",
            "lent",
            "common",
            "channel",
            "question",
            "signed_question",
            "session",
            "link",
            "unwritten",
            "exposed",
        ] {
            self.writable.insert(((self.core, name(n)), ""));
        }
    }
    /// The level of a `secret[...]` type where it is a named constant; `secret[T]` without
    /// one is of level `.secret`. A generic level argument has no name here.
    pub fn level_const(t: &T) -> Option<Name> {
        if t.n() != "secret" {
            return None;
        }
        match t.args().get(1) {
            None => Some(name(".secret")),
            Some(T::Const(c)) => Some(*c),
            Some(_) => None,
        }
    }
    /// Is level `a` at or below level `b` in the declared order?
    pub fn level_le(&self, a: Name, b: Name) -> bool {
        let (mut cur, mut seen) = (b, vec![]);
        loop {
            if cur == a {
                return true;
            }
            if seen.contains(&cur) {
                return false;
            }
            seen.push(cur);
            match self.level_above.get(&cur) {
                Some(&up) => cur = up,
                None => return false,
            }
        }
    }
    /// The least level at or above both, where one is declared; none for two levels of
    /// different branches, which no declared level stands above.
    pub fn level_join(&self, a: Name, b: Name) -> Option<Name> {
        if self.level_le(a, b) {
            Some(b)
        } else if self.level_le(b, a) {
            Some(a)
        } else {
            None
        }
    }
    /// Does the type hold a labelled value whose level is a parameter?
    pub fn has_param_level(&mut self, t: &T) -> bool {
        self.param_level_in(t, &mut vec![])
    }
    fn param_level_in(&mut self, t: &T, seen: &mut Vec<Name>) -> bool {
        if t.n() == "secret" && matches!(t.args().get(1), Some(T::Gen(_))) {
            return true;
        }
        match t {
            T::Ref(_, x) | T::Slice(x) | T::Dyn(x) | T::Array(_, x) => self.param_level_in(x, seen),
            T::Tuple(p) => p.iter().any(|x| self.param_level_in(&x.1, seen)),
            T::N(n, a, ..) => {
                if a.iter().any(|x| self.param_level_in(x, seen)) {
                    return true;
                }
                if seen.contains(n) || t.decl().is_none() {
                    return false;
                }
                seen.push(*n);
                let parts: Vec<T> = self.members(t).into_iter().map(|m| m.1).collect();
                let hit = parts.iter().any(|x| self.param_level_in(x, seen));
                seen.pop();
                hit
            }
            _ => false,
        }
    }
    /// Every level a value of the type can hold, in fields and elements included.
    pub fn deep_levels(&mut self, t: &T) -> Vec<Name> {
        let (mut seen, mut out) = (vec![], vec![]);
        self.deep_levels_in(t, &mut seen, &mut out);
        out
    }
    fn deep_levels_in(&mut self, t: &T, seen: &mut Vec<Name>, out: &mut Vec<Name>) {
        if let Some(l) = Self::level_const(t) {
            out.push(l);
        }
        match t {
            T::Ref(_, x) | T::Slice(x) | T::Dyn(x) | T::Array(_, x) => self.deep_levels_in(x, seen, out),
            T::Tuple(p) => p.iter().for_each(|x| self.deep_levels_in(&x.1, seen, out)),
            T::N(n, a, ..) => {
                a.iter().for_each(|x| self.deep_levels_in(x, seen, out));
                if seen.contains(n) || t.decl().is_none() {
                    return;
                }
                seen.push(*n);
                let parts: Vec<T> = self.members(t).into_iter().map(|m| m.1).collect();
                parts.iter().for_each(|x| self.deep_levels_in(x, seen, out));
                seen.pop();
            }
            _ => {}
        }
    }
    /// The text of the argument `arg:` of a declaration, read from its tree: a comment, a
    /// string, another argument or the spacing of the text cannot stand for it.
    pub fn decl_arg(&self, d: &Decl, arg: &str) -> Option<Name> {
        let args = d.node.one("arguments")?;
        let arg = crate::base::name::name(arg);
        crate::base::ast::args(args)
            .into_iter()
            .find(|(n, _)| *n == Some(arg))
            .map(|(_, e)| crate::sem::fun::Fun::txt(&e))
    }
    /// Is `bare` (without the dot) declared a level in module `m`?
    pub fn is_level_decl(&self, m: Mi, bare: &str) -> bool {
        self.m(m)
            .d
            .get(bare)
            .is_some_and(|i| {
                let d = self.d(*i);
                d.kind == "declare"
                    && d.node
                        .one("name_type")
                        .is_some_and(|t| t.c[0].text().rsplit('.').next() == Some("level"))
            })
    }
    /// A level as written in module `m`, as the constant it stands for in types: a level the
    /// module declares is its own, named with the module, so one of the same name elsewhere
    /// is another level; `.public` and `.secret` are the levels that stand everywhere.
    pub fn level_name_of(&self, m: Mi, w: &str) -> Name {
        let w = w.trim();
        if w == "level.public" {
            return name(".public");
        }
        if w == "level.secret" {
            return name(".secret");
        }
        if let Some(bare) = w.strip_prefix('.') {
            return if self.is_level_decl(m, bare) {
                name(&format!("{}.{}", self.m(m).name, bare))
            } else {
                name(w)
            };
        }
        match w.rsplit_once('.') {
            Some((head, bare)) => {
                let parts: Vec<Name> = head.split('.').map(name).collect();
                match self.module_at(&parts) {
                    Some(mm) if self.is_level_decl(mm, bare) => name(&format!("{}.{}", self.m(mm).name, bare)),
                    _ => name(w),
                }
            }
            None => {
                if self.is_level_decl(m, w) {
                    name(&format!("{}.{}", self.m(m).name, w))
                } else {
                    name(&format!(".{w}"))
                }
            }
        }
    }
    /// The level a declaration names for itself with `level:`, where it writes one.
    pub fn own_level(&mut self, d: &Decl) -> Option<Name> {
        self.decl_arg(d, "level").map(|w| self.level_name_of(d.m, &w))
    }
    /// The highest level a channel, question or party may learn: its own `level:` where
    /// the declaration writes one, else that of the party it goes to, else `.public`.
    pub fn entity_level(&mut self, d: &Decl) -> Name {
        if let Some(lv) = self.own_level(d) {
            return lv;
        }
        if let Some(p) = self.addressed.get(&(d.m, d.name)).copied() {
            let party = self
                .find_d(d.m, p)
                .filter(|i| self.d(*i).kind == "declare")
                .or_else(|| {
                    self.all_mods()
                        .flat_map(|m| self.m(m).all())
                        .find(|i| {
                            let x = self.d(*i);
                            x.name == p && x.kind == "declare"
                        })
                });
            if let Some(i) = party {
                let x = self.d(i);
                return self.own_level(&x).unwrap_or_else(|| name(".public"));
            }
        }
        name(".public")
    }
    /// Bytes of a plain value where they are constant.
    pub fn size(&self, t: &T) -> Option<u64> {
        self.size_in(t, None)
    }
    fn size_in(&self, t: &T, seen: Seen) -> Option<u64> {
        match t {
            T::Array(n, x) => {
                let (n, x) = (n.parse::<u64>().ok()?, self.size_in(x, seen)?);
                (x > 0).then(|| n.saturating_mul(x))
            }
            T::Ref(..) => Some(8),
            T::N("bool", ..) => Some(1),
            T::N(n, ..) if is_int(n) => Some((width(n) as u64 / 8).max(1)),
            T::N("bf16", ..) => Some(2),
            T::N("f8_wide", ..) => Some(1),
            T::N(n, ..) if is_float(n) && *n != "flushed" => Some(width(n) as u64 / 8),
            T::N(n, ..) => {
                let i = t.decl()?;
                let d = self.d(i);
                if !matches!(d.kind, "record" | "layout") || sealed(&d) || again(seen, t).is_some() {
                    return None;
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().map(|x| self.size_in(x, Some(&next))).sum()
            }
            _ => None,
        }
    }
}
