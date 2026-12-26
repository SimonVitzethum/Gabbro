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
    /// Has the type a form outside the program? A layout with the address of a loan has
    /// none: an address is built by a loan and by nothing else (10.5).
    pub fn wire(&self, t: &T) -> bool {
        match t {
            T::Nil | T::Any => true,
            T::Array(_, x) => self.wire(x),
            T::N("u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "unit", ..) => true,
            T::N("le" | "be", ..) => true,
            T::N("secret", a, ..) => self.wire(&a[0]),
            T::N("vec", ..) => !Sem::is_native(t),
            T::N(n, ..) => {
                (is_float(n) || t.decl().is_some_and(|d| self.d(d).kind == "layout"))
                    && !self.has_address_in(t, None)
            }
            _ => false,
        }
    }
    /// Does the type hold the address of a loan, at any depth?
    fn has_address_in(&self, t: &T, seen: Seen) -> bool {
        match t {
            T::Array(_, x) | T::Slice(x) | T::Dyn(x) => self.has_address_in(x, seen),
            T::Tuple(p) => p.iter().any(|x| self.has_address_in(&x.1, seen)),
            T::Ref(_, x) => self.has_address_in(x, seen),
            T::N("device_address" | "device_part", ..) => true,
            T::N(_, a, ..) => {
                if a.iter().any(|x| self.has_address_in(x, seen)) {
                    return true;
                }
                let Some(i) = t.decl().filter(|i| matches!(self.d(*i).kind, "layout" | "record")) else {
                    return false;
                };
                if let Some(strict) = again(seen, t) {
                    return strict;
                }
                let next = Chain { t, up: seen };
                self.members_of(i, t).iter().any(|x| self.has_address_in(x, Some(&next)))
            }
            _ => false,
        }
    }
    /// Is every bit pattern a value of the type (`any_bits`, 12.2): no range, no
    /// `invariant`, no union with gaps, and a `bool` only as one bit of a layout,
    /// which stands in a word field and is not asked about here.
    pub fn any_bits(&self, t: &T) -> bool {
        self.any_bits_in(t, &mut vec![])
    }
    fn any_bits_in(&self, t: &T, seen: &mut Vec<Name>) -> bool {
        match t {
            T::Nil | T::Any | T::Int | T::Float | T::Const(_) | T::Gen(_) => return true,
            T::Array(_, x) | T::Slice(x) => return self.any_bits_in(x, seen),
            T::Tuple(p) => return p.iter().all(|x| self.any_bits_in(&x.1, seen)),
            T::N(_, _, _, Some(x)) if x.range.is_some() => return false,
            T::N("bool" | "inverted" | "less_one" | "units" | "optional", ..) => return false,
            T::N("atomic" | "le" | "be" | "secret", a, ..) => {
                return !a.is_empty() && self.any_bits_in(&a[0], seen);
            }
            T::N("device_address" | "device_part", ..) => return true,
            T::N("vec", a, ..) => return !a.is_empty() && self.any_bits_in(&a[0], seen),
            _ => {}
        }
        let Some(i) = t.decl().or_else(|| self.core_d(t.n())) else { return true };
        let d = self.d(i);
        if d.kind == "union" {
            return self.codes(t).is_some_and(|c| c.1);
        }
        if seen.contains(&d.name) {
            return true;
        }
        seen.push(d.name);
        let ok = if matches!(d.kind, "layout" | "record") {
            !super::derived::has_invariant(&d)
                && self.members_of(i, t).iter().all(|x| self.any_bits_in(x, seen))
                && t.args().iter().all(|x| self.any_bits_in(x, seen))
        } else {
            t.args().iter().all(|x| self.any_bits_in(x, seen))
        };
        seen.pop();
        ok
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
    /// Bytes of a plain value where they are constant: the padded size of
    /// its layout (`layout`).
    pub fn size(&mut self, t: &T) -> Option<u64> {
        let m = t.decl().map(|i| self.d(i).m).unwrap_or(self.core);
        self.layout(t, m, &Bound::new()).map(|(s, _)| s)
    }

    /// Size and alignment of a type, when both are known (zero where a
    /// length does not resolve). This is the one layout: the stack rule
    /// and the emitter measure by it, padding included -- each field at
    /// its alignment, the whole at the largest, a union's tag before its
    /// largest case. `types` binds the generic parameters of the instance
    /// being measured; `m` is the module the type stands in, for its
    /// constants. A length that is a range (a constant the target fixes,
    /// whose declaration gives the range) is charged at its high end here:
    /// the size a frame must reserve.
    pub fn layout(&mut self, t: &T, m: Mi, types: &Bound) -> Option<(u64, u64)> {
        self.layout_in(t, m, types, 0, true)
    }

    /// The size of a type as an interval: low, high and alignment. Both
    /// ends are `layout_in` at the two ends of every ranged length in it,
    /// so an exact size is the interval with equal ends (`size_span`'s
    /// caller asks `len_value` for exactness where an offset needs it).
    pub fn layout_span(&mut self, t: &T, m: Mi, types: &Bound) -> Option<(u64, u64, u64)> {
        let (hi, al) = self.layout_in(t, m, types, 0, true)?;
        let (lo, _) = self.layout_in(t, m, types, 0, false)?;
        Some((lo, hi, al))
    }

    /// The arguments an implementation of interface `head` gives for the
    /// concrete type `v`, as `Fun::interface_arguments` computes them while
    /// checking: the implementation whose target meets `v` (its own first,
    /// then one for a type parameter), its interface arguments put in.
    /// Empty where no implementation meets `v` (or `v` is abstract).
    pub fn iface_args(&mut self, v: &T, head: &str) -> Vec<T> {
        if matches!(v, T::Gen(_)) {
            return vec![];
        }
        if v.n() == "passes" && head == "Walk" || v.n() == "drain" && head == "Sequence" {
            return vec![v.arg(0).clone()];
        }
        let impls = self.impls.clone();
        let (own, all): (Vec<_>, Vec<_>) =
            impls.iter().filter(|i| &*i.interface == head).partition(|i| i.target == v.n());
        for i in own.into_iter().chain(all) {
            let bounds = super::load::gens(&i.node);
            let gens: Vec<Name> = bounds.iter().map(|g| g.0).collect();
            let target = self.typ(i.node.the("type"), i.m, &gens, None);
            let mut b = Bound::new();
            let ok = self.unify(&target, v, &mut b);
            if !ok {
                continue;
            }
            for g in &gens {
                b.entry(*g).or_insert(T::Any);
            }
            let mut types: Vec<T> = vec![];
            if let Some(args) = i.node.the("name_type").one("generic_args") {
                let args: Vec<_> = args.all(&["generic_arg"]).map(|a| a.one("type").cloned()).collect();
                types = args.iter().flatten().map(|t| self.typ(t, i.m, &gens, None)).collect();
                types = types.iter().map(|t| self.subst(t, &b)).collect();
            }
            if let Some(face) = self.find_kind(i.m, head, "interface") {
                let face = self.d(face);
                for (j, g) in face.gen_names().into_iter().enumerate() {
                    if j >= types.len() {
                        let Some(t) = self.default_of(&face, g) else { break };
                        types.push(self.subst(&t, &b));
                    }
                }
            }
            return types;
        }
        vec![]
    }

    /// Put `G.P` for every interface parameter `P` of a bound of `G` into
    /// `b`, where `b` already binds `G` to a concrete type.
    pub fn add_assoc(&mut self, gens: &[(Name, Vec<Name>)], m: Mi, b: &mut Bound) {
        for (g, bounds) in gens.to_vec() {
            let Some(q) = b.get(&g).cloned() else { continue };
            if matches!(q, T::Gen(_)) {
                continue;
            }
            for x in bounds.iter().filter(|x| !x.contains('[')) {
                let Some(of) = self.find_kind(m, x, "interface") else { continue };
                let given = self.iface_args(&q, x);
                for (n, t) in self.d(of).gen_names().into_iter().zip(given) {
                    b.entry(super::joined(g, &n)).or_insert(t);
                }
            }
        }
    }

    /// The layout of an associated type or constant `tail` of the concrete
    /// type `hv`: a number of its owner, or the parameter `tail` of an
    /// interface `hv` implements, at every such interface (the largest,
    /// where the head names none). Unknown where one of them is.
    fn assoc_layout(&mut self, hv: &T, tail: &str, m: Mi, types: &Bound, depth: usize, hi: bool) -> Option<(u64, u64)> {
        if matches!(hv, T::Gen(_)) {
            return None;
        }
        let key = self.owner_key(hv);
        if let Some(txt) = self.constants.get(&(key, crate::base::name::name(tail))).cloned() {
            if let Ok(v) = txt.parse::<u64>() {
                return Some((v, 1));
            }
        }
        let mut best: Option<(u64, u64)> = None;
        for mm in self.all_mods() {
            for di in self.m(mm).all() {
                let dd = self.d(di);
                if dd.kind != "interface" {
                    continue;
                }
                let names = dd.gen_names();
                let Some(pos) = names.iter().position(|g| &**g == tail) else { continue };
                let im = dd.m;
                let cand = self.iface_args(hv, &dd.name.to_string()).into_iter().nth(pos);
                let Some(cand) = cand else { continue };
                match self.layout_in(&cand, im, types, depth + 1, hi) {
                    Some((s, al)) => {
                        best = Some(match best {
                            None => (s, al),
                            Some((bs, ba)) => (if hi { bs.max(s) } else { bs.min(s) }, ba.max(al)),
                        });
                    }
                    None => return None,
                }
            }
        }
        let _ = m;
        best
    }

    fn layout_in(&mut self, t: &T, m: Mi, types: &Bound, depth: usize, hi: bool) -> Option<(u64, u64)> {
        if depth > 40 {
            return None;
        }
        let align_up = |v: u64, a: u64| if a <= 1 { v } else { v.div_ceil(a).saturating_mul(a) };
        match t {
            T::Ref(_, x) => {
                let inner = x.deref();
                let fat = matches!(inner, T::Slice(_))
                    || inner.n() == "secret" && inner.arg(0).deref().n() == "pages"
                    || inner.n() == "secret" && matches!(inner.arg(0).deref(), T::Slice(_));
                Some(if fat { (16, 8) } else { (8, 8) })
            }
            T::Slice(_) | T::Dyn(_) => Some((16, 8)),
            T::Array(n, x) => {
                let span = self.len_interval(n, types, m)?;
                let len = if hi { span.1 } else { span.0 };
                let (s, al) = self.layout_in(x, m, types, depth + 1, hi)?;
                Some((len.saturating_mul(s), al))
            }
            T::Tuple(ps) => {
                let mut off: u64 = 0;
                let mut al: u64 = 1;
                for (_, f) in &**ps {
                    let (s, a2) = self.layout_in(f, m, types, depth + 1, hi)?;
                    al = al.max(a2);
                    off = align_up(off, a2).saturating_add(s);
                }
                Some((align_up(off, al.max(1)), al.max(1)))
            }
            T::Gen(n) => {
                if let Some(v) = types.get(n) {
                    if v != t {
                        return self.layout_in(v, m, types, depth + 1, hi);
                    }
                }
                // A concrete `Self` (or other type in the bound) carries the
                // instance's arguments under its own parameter names.
                let mut carriers: Vec<T> = vec![];
                if let Some(s) = types.get(&crate::base::name::name("Self")) {
                    carriers.push(s.clone());
                }
                carriers.extend(types.values().cloned());
                if let Some((head, tail)) = n.to_string().rsplit_once('.') {
                    let mut best: Option<(u64, u64)> = None;
                    let mut hvs: Vec<T> = vec![];
                    if let Some(hv) = types.get(&crate::base::name::name(head)) {
                        hvs.push(hv.clone());
                    }
                    for v in &carriers {
                        if let Some(d) = v.decl() {
                            let pos = self.d(d).gens.iter().position(|g| &*g.0 == head);
                            if let Some(p) = pos {
                                if let Some(a) = v.args().get(p) {
                                    hvs.push(a.clone());
                                }
                            }
                        }
                    }
                    for hv in &hvs {
                        if hv == t || matches!(hv, T::Gen(_)) && hv.to_string() == head {
                            continue;
                        }
                        if let Some((s, al)) = self.assoc_layout(hv, tail, m, types, depth, hi) {
                            best = Some(match best {
                                None => (s, al),
                                Some((bs, ba)) => (if hi { bs.max(s) } else { bs.min(s) }, ba.max(al)),
                            });
                        }
                    }
                    if best.is_some() {
                        return best;
                    }
                }
                let mut best: Option<(u64, u64)> = None;
                for v in &carriers {
                    if let Some(d) = v.decl() {
                        let pos = self.d(d).gens.iter().position(|g| g.0 == *n);
                        if let Some(p) = pos {
                            if let Some(a) = v.args().get(p) {
                                if a == t {
                                    continue;
                                }
                                if let Some((s, al)) = self.layout_in(a, m, types, depth + 1, hi) {
                                    best = Some(match best {
                                        None => (s, al),
                                        Some((bs, ba)) => (if hi { bs.max(s) } else { bs.min(s) }, ba.max(al)),
                                    });
                                }
                            }
                        }
                    }
                }
                best
            }
            T::Nil => Some((1, 1)),
            T::Any | T::Int | T::Float => Some((8, 8)),
            T::Const(_) | T::Fn(_) | T::Method(..) | T::Ctor(_) => Some((16, 8)),
            T::Word(_) | T::Mod(_) | T::Platform(_) | T::Param(_) | T::Entry(..) | T::Case(..) => Some((8, 8)),
            T::Session(_, _, x) | T::With(x, _) => self.layout_in(x, m, types, depth + 1, hi),
            T::Outcome(a, b) => {
                let (sa, aa) = self.layout_in(a, m, types, depth + 1, hi)?;
                let (sb, ab) = self.layout_in(b, m, types, depth + 1, hi)?;
                let al = aa.max(ab).max(4);
                Some((align_up(align_up(4, al).saturating_add(sa.max(sb)), al), al))
            }
            T::N(n, a, d, _) => {
                let w = width(n);
                if is_int(n) {
                    let s = (w.div_ceil(8) as u64).max(1);
                    return Some((s, s.min(16)));
                }
                if matches!(&**n, "bool" | "unit" | "never") {
                    return Some((1, 1));
                }
                if &**n == "f32" {
                    return Some((4, 4));
                }
                if &**n == "f64" {
                    return Some((8, 8));
                }
                if matches!(&**n, "f16" | "bf16") {
                    return Some((2, 2));
                }
                if &**n == "f8_wide" {
                    return Some((1, 1));
                }
                if matches!(&**n, "own" | "lent" | "common") {
                    let inner = a.first()?;
                    let it = inner.deref();
                    if it.n() == "unwritten" {
                        return Some((24, 8));
                    }
                    if matches!(it, T::Slice(_)) || it.n() == "pages" {
                        return Some((16, 8));
                    }
                    return Some((8, 8));
                }
                if &**n == "pages" {
                    return Some((16, 8));
                }
                if &**n == "optional" {
                    // The optional of a held value is the held value itself:
                    // an owner (or lent/common) of a sized type is one
                    // address and never null, so null stands for `.none`
                    // and no tag byte is stored. An owner of a slice keeps
                    // its length beside the address and is wider.
                    if let Some(inner) = a.first() {
                        if matches!(inner.deref().n(), "own" | "lent" | "common") {
                            return self.layout_in(inner, m, types, depth + 1, hi);
                        }
                    }
                }
                if &**n == "atomic" {
                    let (s, al) = self.layout_in(&a[0], m, types, depth + 1, hi)?;
                    return Some((align_up(s, al), al));
                }
                if matches!(&**n, "locked" | "spin_locked" | "rw_locked") {
                    let (s, al0) = self.layout_in(&a[0], m, types, depth + 1, hi)?;
                    let al = al0.max(4);
                    return Some((align_up(4, al).saturating_add(s), al));
                }
                if matches!(&**n, "started" | "task" | "job_scope" | "copying" | "queue" | "ticket" | "moving" | "session" | "link" | "channel" | "handle" | "slot" | "published" | "writer" | "retired" | "reader" | "cursor" | "per_context" | "per_cpu" | "chain" | "linked" | "window" | "space" | "memory" | "party" | "level" | "key" | "sealer" | "Sealer" | "Opener" | "session_secret" | "device" | "register_file" | "code" | "fiber" | "execution" | "cpu" | "interrupt" | "timer" | "power" | "counter" | "debug" | "trace" | "firmware" | "bus" | "attest" | "protected") {
                    return Some((8, 8));
                }
                if matches!(&**n, "deadline" | "Instant") {
                    return Some((8, 8));
                }
                if &**n == "group_memory" {
                    let text = a[1].to_string();
                    let span = self.len_interval(&text, types, m)?;
                    let len = if hi { span.1 } else { span.0 };
                    let (s, al) = self.layout_in(&a[0], m, types, depth + 1, hi)?;
                    return Some((len.saturating_mul(s), al));
                }
                if &**n == "vec" {
                    let text = a[1].to_string();
                    let span = self.len_interval(&text, types, m)?;
                    let len = if hi { span.1 } else { span.0 };
                    let (s, al) = self.layout_in(&a[0], m, types, depth + 1, hi)?;
                    return Some((len.saturating_mul(s), al.max(1)));
                }
                if &**n == "mask" {
                    let text = a[0].to_string();
                    let span = self.len_interval(&text, types, m)?;
                    let len = if hi { span.1 } else { span.0 };
                    return Some((len.max(1), 1));
                }
                if &**n == "result_of" {
                    let f = &a[0];
                    let di = match f.deref() {
                        T::Fn(di) | T::Method(di, ..) => Some(*di),
                        T::Const(c) => self.find_d(m, c),
                        T::N(nn, ..) => self.find_d(m, nn),
                        _ => None,
                    };
                    if let Some(di) = di {
                        let r = self.signature(di).result.clone();
                        return self.layout_in(&r, m, types, depth + 1, hi);
                    }
                    // The name alone does not say which module's function it
                    // is: the largest result over the functions of that
                    // name in the program bounds it (never undercounts).
                    if let T::Const(c) = f.deref() {
                        let mut best: Option<(u64, u64)> = None;
                        let mut seen: Vec<Di> = vec![];
                        for mm in self.all_mods() {
                            let Some(d) = self.find_d(mm, c).filter(|d| self.d(*d).m == mm && self.d(*d).kind == "fn" && self.d(*d).on.is_some()) else { continue };
                            if seen.contains(&d) {
                                continue;
                            }
                            seen.push(d);
                            let r = self.signature(d).result.clone();
                            if let Some((s, al)) = self.layout_in(&r, self.d(d).m, types, depth + 1, hi) {
                                best = Some(match best {
                                    None => (s, al),
                                    Some((bs, ba)) => (if hi { bs.max(s) } else { bs.min(s) }, ba.max(al)),
                                });
                            } else {
                                return None;
                            }
                        }
                        return best;
                    }
                    return None;
                }
                if &**n == "either" {
                    let mut best: u64 = 1;
                    let mut al: u64 = 1;
                    for p in a.iter() {
                        let (s, a2) = self.layout_in(p, m, types, depth + 1, hi)?;
                        let padded = if a2 <= 1 { s } else { s.div_ceil(a2).saturating_mul(a2) };
                        best = best.max(padded);
                        al = al.max(a2);
                    }
                    let al = al.max(4);
                    let total = (if al <= 1 { 4 } else { 4u64.div_ceil(al).saturating_mul(al) }).saturating_add(best);
                    return Some((if al <= 1 { total } else { total.div_ceil(al).saturating_mul(al) }, al));
                }
                if &**n == "appender" {
                    return Some((32, 8));
                }
                if matches!(&**n, "lane_id" | "group_id" | "grid_id" | "subgroup_id") {
                    return Some((64, 8));
                }
                if &**n == "rank" {
                    return Some((16, 8));
                }
                if &**n == "unwritten" {
                    return Some((24, 8));
                }
                if &**n == "view" {
                    let r = match a.get(1) {
                        Some(x) => {
                            let text = x.to_string();
                            self.len_interval(&text, types, m).map_or(0, |span| if hi { span.1 } else { span.0 })
                        }
                        None => 0,
                    };
                    return Some((8 + 8 * r, 8));
                }
                if &**n == "tile" {
                    if a.len() < 3 {
                        return None;
                    }
                    let rows_text = a[1].to_string();
                    let rows_span = self.len_interval(&rows_text, types, m)?;
                    let cols_text = a[2].to_string();
                    let cols_span = self.len_interval(&cols_text, types, m)?;
                    let rows = if hi { rows_span.1 } else { rows_span.0 };
                    let cols = if hi { cols_span.1 } else { cols_span.0 };
                    let (s, al) = self.layout_in(&a[0], m, types, depth + 1, hi)?;
                    return Some((rows.saturating_mul(cols).saturating_mul(s), al));
                }
                if &**n == "offsets" {
                    return Some((16, 8));
                }
                if &**n == "passes" {
                    return Some((32, 8));
                }
                if &**n == "item" {
                    return Some((8, 8));
                }
                if matches!(&**n, "matrix" | "texture") {
                    return None;
                }
                if matches!(&**n, "secret" | "be" | "le") {
                    return self.layout_in(&a[0], m, types, depth + 1, hi);
                }
                if let Some(v) = types.get(n).or_else(|| types.get(&crate::base::name::name(&t.to_string()))) {
                    if v != t {
                        return self.layout_in(v, m, types, depth + 1, hi);
                    }
                }
                if let Some((head, tail)) = t.to_string().rsplit_once('.') {
                    // An associated type or constant of a generic head
                    // (`K.N`): the head's value here, or the corresponding
                    // argument of a type in the instance, fixes it.
                    let hv = types.get(&crate::base::name::name(head)).cloned().or_else(|| {
                        types.values().find_map(|v| {
                            let d = v.decl()?;
                            let pos = self.d(d).gens.iter().position(|g| g.0 == crate::base::name::name(head))?;
                            v.args().get(pos).cloned()
                        })
                    });
                    if let Some(hv) = hv {
                        if let Some(r) = self.assoc_layout(&hv, tail, m, types, depth, hi) {
                            return Some(r);
                        }
                    }
                }

                let di = (*d)?;

                let decl = self.d(di).clone();
                if decl.kind == "type" {
                    if decl.node.one("fn_type").is_some() {
                        // A function type travels as a word pair.
                        return Some((16, 8));
                    }
                    if decl.result.is_none() {
                        // An associated type (`K.N`): every head value the
                        // instance or this type itself carries bounds it.
                        let mut cands: Vec<T> = t.extra().map(|x| x.bound.values().cloned().collect()).unwrap_or_default();
                        cands.extend(types.values().cloned());
                        let mut best: Option<(u64, u64)> = None;
                        for hv in &cands {
                            if let Some((s, al)) = self.assoc_layout(hv, &decl.name, decl.m, types, depth, hi) {
                                best = Some(match best {
                                    None => (s, al),
                                    Some((bs, ba)) => (if hi { bs.max(s) } else { bs.min(s) }, ba.max(al)),
                                });
                            }
                        }
                        return best;
                    }
                    let rn = decl.result.clone()?;
                    let mut b = types.clone();
                    for (g, arg) in decl.gens.iter().zip(t.args().iter()) {
                        b.insert(g.0, arg.clone());
                    }
                    let gens = decl.gens.clone();
                    self.add_assoc(&gens, decl.m, &mut b);
                    let rt = self.typ(&rn, decl.m, &decl.gen_names(), None);
                    return self.layout_in(&rt, decl.m, &b, depth + 1, hi);
                }
                if decl.kind == "union" {
                    let mut b2 = types.clone();
                    for (g, arg) in decl.gens.iter().zip(t.args().iter()) {
                        b2.insert(g.0, arg.clone());
                    }
                    let gens = decl.gens.clone();
                    self.add_assoc(&gens, decl.m, &mut b2);
                    let mut best: u64 = 1;
                    let mut al: u64 = 1;
                    for p in self.parts_of_layout(di, t) {
                        let (s, a2) = self.layout_in(&p, decl.m, &b2, depth + 1, hi)?;
                        let padded = align_up(s, a2);
                        best = best.max(padded);
                        al = al.max(a2);
                    }
                    let al = al.max(4);
                    let total = align_up(4, al).saturating_add(best);
                    return Some((align_up(total, al), al));
                }
                if matches!(decl.kind, "record" | "layout") {
                    let parts = self.parts_of_layout(di, t);
                    if parts.is_empty() {
                        return Some((1, 1));
                    }
                    let mut b2 = types.clone();
                    for (g, arg) in decl.gens.iter().zip(t.args().iter()) {
                        b2.insert(g.0, arg.clone());
                    }
                    let gens = decl.gens.clone();
                    self.add_assoc(&gens, decl.m, &mut b2);
                    let mut off: u64 = 0;
                    let mut al: u64 = 1;
                    for p in &parts {
                        let (s, a2) = self.layout_in(p, decl.m, &b2, depth + 1, hi)?;
                        al = al.max(a2);
                        off = align_up(off, a2).saturating_add(s);
                    }
                    return Some((align_up(off, al), al));
                }
                if decl.kind == "interface" {
                    return Some((16, 8));
                }
                None
            }
        }
    }

    /// The parts of a record, union or layout as laid out: the prepared
    /// fields where `members_of` has none, each substituted with the
    /// type's arguments. Counted whether a reader may name them or not.
    fn parts_of_layout(&mut self, i: Di, t: &T) -> Vec<T> {
        let parts = self.members_of(i, t);
        if !parts.is_empty() {
            return parts;
        }
        let d = self.d(i).clone();
        let fields = self.fields(i).clone();
        let b: Bound = d.gens.iter().map(|g| g.0).zip(t.args().iter().cloned()).collect();
        fields.iter().map(|(_, ft)| self.subst(ft, &b)).collect()
    }
}
