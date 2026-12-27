//! Steps of functions, counted with the step table of section 15 from the bodies and the stated costs of what they call.
//!
//! `cost`: what a function states with `costs` is enough for every length and vector width tried.
//! `hold`: no spinning lock is held for more than `hold_steps`.
use super::halves::Halving;
use super::{dotted, functions, Report};
use crate::base::ast::{Bind, Body, End, Ep, Loop, Sk, K, S};
use crate::base::name::Name;
use crate::sem::ty::{Bound, Di, T};
use crate::sem::typ::number_literal;
use crate::sem::{is_std, last_part, Decl, Sem};
use std::collections::HashMap;
use std::sync::Arc;

type Steps = i128;
const HOLD_STEPS: Steps = 100_000;
/// The number of passes of a loop that nothing bounds.
const ENDLESS: Steps = 1_000_000_000;
/// What stands for a length or a value that nothing bounds.
const LARGE: Steps = 1_000_000;
/// Halving a number of 64 bits, once more for the pass that finds the end.
const HALVINGS: Steps = 65;

/// Sizes for which the steps are counted.
struct Sizes<'a> {
    s: &'a Sem,
    /// What the type parameters stand for.
    types: Bound,
    named: HashMap<String, Steps>,
    /// The length of a slice, and the lanes of a native vector.
    len: Steps,
    lanes: Steps,
    /// What stands for a value that has no name here.
    other: Steps,
    /// The module of the function whose body these sizes are for.
    m: Option<crate::sem::ty::Mi>,
    /// What a function parameter was given at the call, by name.
    fns: HashMap<String, Di>,
}

/// Bytes of a plain value where they are constant, with the padding of
/// `Sem::layout` for the shapes that reach here (literal lengths only).
fn plain_size(s: &Sem, t: &T) -> Option<u64> {
    fn up(v: u64, a: u64) -> u64 {
        if a <= 1 { v } else { v.div_ceil(a).saturating_mul(a) }
    }
    match t {
        T::Ref(..) => Some(8),
        T::N("bool", ..) => Some(1),
        T::N(n, ..) if crate::sem::ty::is_int(n) => Some((crate::sem::ty::width(n).div_ceil(8) as u64).max(1)),
        T::N("bf16", ..) => Some(2),
        T::N("f8_wide", ..) => Some(1),
        T::N(n, ..) if crate::sem::ty::is_float(n) && *n != "flushed" => Some((crate::sem::ty::width(n) / 8) as u64),
        T::Tuple(ps) => {
            let mut off: u64 = 0;
            let mut al: u64 = 1;
            for (_, f) in &**ps {
                let (sz, a2) = (plain_size(s, f)?, {
                    let mut a = 1u64;
                    let mut cur = f;
                    while let crate::sem::ty::T::Ref(_, x) = cur.deref() { cur = x; let _ = cur; }
                    a
                });
                let _ = (sz, a2);
                off = off.saturating_add(plain_size(s, f)?);
                al = al.max(1);
            }
            Some(up(off, al))
        }
        T::N(..) => {
            let i = t.decl()?;
            let d = s.d(i);
            if !matches!(d.kind, "record" | "layout") {
                return None;
            }
            let mut off: u64 = 0;
            for x in s.members_of(i, t) {
                off = off.saturating_add(plain_size(s, &x)?);
            }
            Some(off)
        }
        _ => None,
    }
}

/// Bytes of a value, at most: what an opaque type of the library holds in place counts as 256.
fn bytes(s: &Sem, t: &T) -> Option<Steps> {
    match t {
        T::N("optional", a, ..) => Some(8 + bytes(s, a.first()?)?),
        T::Array(n, t) => Some(n.parse::<Steps>().ok()?.saturating_mul(bytes(s, t)?)),
        T::Slice(_) => Some(16),
        T::N(..) if plain_size(s, t).is_none() => {
            let i = t.decl()?;
            if s.d(i).has("opaque") {
                return Some(256);
            }
            s.members_of(i, t).iter().map(|x| bytes(s, x)).sum()
        }
        _ => plain_size(s, t).map(Steps::from),
    }
}

/// Lengths that a function limits itself: by `requires x.len <= n`, or by `if x.len > n { return; }` at its beginning.
fn limited(s: &mut Sem, i: Di) -> Vec<(String, Steps)> {
    let (module, known) = (s.d(i).m, s.known(i));
    let (clauses, body) = (known.clauses.clone(), known.body.clone().unwrap());
    let mut found = vec![];
    let mut at_most = |x: &Ep, n: &Ep| {
        if matches!(&x.k, K::Fld(a, "len") if a.id().is_some()) {
            let n = match &n.k {
                K::Id(n) => number_literal(s.value_of(Some(module), n)),
                K::Lit(_, t) => number_literal(t),
                _ => None,
            };
            found.extend(n.map(|n| (dotted(x), n)));
        }
    };
    for (_, c) in clauses.iter().filter(|c| c.0 == "requires") {
        if let K::Bin("<=" | "<", x, n) = &c.k {
            at_most(x, n);
        }
    }
    for x in body.iter() {
        let Sk::If { c, a, .. } = &x.k else { break };
        let leaves = a.last().is_some_and(|x| matches!(x.k, Sk::Return { .. }));
        if let (K::Bin(">" | ">=", x, n), true) = (&c.k, leaves) {
            at_most(x, n);
        }
    }
    found
}

impl<'a> Sizes<'a> {
    fn new(s: &'a Sem, len: Steps, lanes: Steps, other: Steps) -> Sizes<'a> {
        let base = [("len", len), ("n", len), ("N", lanes), ("while", 64)];
        let named = base.into_iter().map(|(n, v)| (n.to_string(), v)).collect();
        Sizes { s, types: Bound::new(), named, len, lanes, other, m: None, fns: HashMap::new() }
    }
    /// The sizes inside the function that the expression calls.
    fn called(&self, e: &Ep, g: Di, locals: &HashMap<String, Di>) -> Sizes<'a> {
        let (info, mut z) = (self.s.i(e), Sizes::new(self.s, self.len, self.lanes, self.other));
        for (n, t) in info.bound.iter().flat_map(|b| b.iter()) {
            let t = self.s.subst(t, &self.types);
            if let Some(v) = number_literal(&t.to_string()) {
                z.named.insert(n.to_string(), v);
            }
            z.types.insert(n, t);
        }
        let (Some((_, args)), Some(sig)) = (e.call(), &self.s.known(g).sig) else { return z };
        let on = info.receiver.iter().filter(|_| sig.params.first().is_some_and(|p| p.0 == "self"));
        let given: Vec<(Option<Name>, &Ep)> = on.map(|r| (Some("self"), r)).collect();
        let places = sig.params.iter().map(|p| p.0).filter(|n| *n != "self");
        let args = args.iter().zip(places.map(Some).chain(std::iter::repeat(None)));
        for (n, a) in given.into_iter().chain(args.map(|((n, a), p)| (n.or(p), a))) {
            let Some(n) = n else { continue };
            if let T::Array(l, _) = self.s.subst(self.s.i(a).ty.deref(), &self.types) {
                l.parse().ok().map(|l| z.named.insert(format!("{n}.len"), l));
            }
            if let Some(l) = self.named.get(&format!("{}.len", dotted(a))) {
                z.named.insert(format!("{n}.len"), *l);
            }
            if let Some(v) = self.named.get(&dotted(a)) {
                z.named.insert(n.to_string(), *v);
            }
            if a.is_lit() {
                z.named.insert(n.into(), self.value(a));
            }
            if let Some(g) = fn_value_at(self.s, self, a, locals, 0) {
                z.fns.insert(n.to_string(), g);
            }
        }
        z.m = Some(self.s.d(g).m);
        z
    }
    fn size_of(&self, e: &Ep) -> Option<Steps> {
        let (K::Gen(f, args), _) = e.call().map(|c| (&c.0.k, ()))? else { return None };
        let t = args.first().filter(|_| f.id() == Some("size_of"))?.text();
        bytes(self.s, self.types.get(t.as_str())?)
    }
    fn value(&self, e: &Ep) -> Steps {
        match &e.k {
            K::Lit(_, t) => number_literal(t).unwrap_or(0),
            K::Bin(o, a, b) => {
                let (a, b) = (self.value(a), self.value(b));
                match *o {
                    "+" => a.saturating_add(b),
                    "-" => a - b,
                    "*" => a.saturating_mul(b),
                    "/" => a.checked_div(b).unwrap_or(0),
                    "<<" => a.saturating_mul(1 << b.clamp(0, 64)),
                    _ => 0,
                }
            }
            K::Call(f, args) if matches!(f.k, K::Fld(_, "min")) && args.len() == 1 => {
                let K::Fld(a, _) = &f.k else { return self.other };
                self.value(a).min(self.value(&args[0].1))
            }
            _ => {
                let t = dotted(e);
                let known = || self.named.get(&t).or_else(|| self.named.get(last_part(&t))).copied();
                self.size_of(e).or_else(known).unwrap_or(self.other)
            }
        }
    }
    /// The largest value: what is subtracted may be nothing.
    fn most(&self, e: &Ep) -> Steps {
        match &e.k {
            K::Bin("-", a, _) => self.most(a),
            _ => self.value(e),
        }
    }
}

struct Count<'a> {
    s: &'a Sem,
    halving: &'a Halving,
    open: Vec<Di>,
    /// A call through a generic function parameter is counted as the function it was
    /// given at this call: under a spinning lock its steps are the bound that is owed.
    resolve_generic: bool,
    /// Named functions a record field of the counted function was built or set with,
    /// by (function, `base.field`): hold counting only.
    field_fns: &'a HashMap<(Di, String), Di>,
    /// Named functions a local of the counted function was bound or set with,
    /// by (function, name): hold counting only.
    local_fns: &'a HashMap<(Di, String), Di>,
}

/// A declaration that is a function, not the representative a function type gets.
fn is_real_fn(s: &Sem, g: Di) -> bool {
    s.d(g).kind == "fn" && s.d(g).node.n != "type_item" && !s.is_function_type(g)
}

/// The named function an argument stands for, where its type names one or the caller bound it.
fn named_fn_at(s: &Sem, z: &Sizes, a: &Ep) -> Option<Di> {
    if let K::Id(n) = &a.k {
        if let Some(g) = z.fns.get(&n.to_string()) {
            return Some(*g);
        }
    }
    match &s.i(a).ty {
        T::Fn(d) | T::Method(d, ..) => is_real_fn(s, *d).then_some(*d),
        T::Const(n) => {
            let m = z.m?;
            s.m(m).d.get(n).copied().filter(|i| is_real_fn(s, *i))
        }
        _ => None,
    }
}

/// The named function an expression of `i` stands for, with the locals of `i` bound to functions.
pub(crate) fn fn_value(s: &Sem, i: Di, a: &Ep, locals: &HashMap<String, Di>) -> Option<Di> {
    let z = Sizes { s, types: Bound::new(), named: HashMap::new(), len: 0, lanes: 0, other: 0, m: Some(s.d(i).m), fns: HashMap::new() };
    fn_value_at(s, &z, a, locals, 0)
}

/// The named function an expression stands for, also through a call that returns one:
/// every return of the callee must stand for the same function.
fn fn_value_at(s: &Sem, z: &Sizes, a: &Ep, locals: &HashMap<String, Di>, depth: usize) -> Option<Di> {
    if depth > 4 {
        return None;
    }
    if let Some(g) = named_fn_at(s, z, a) {
        return Some(g);
    }
    if let K::Id(n) = &a.k {
        if let Some(g) = locals.get(&n.to_string()) {
            return Some(*g);
        }
    }
    let (K::Call(f, _), Some(g)) = (&a.k, s.i(a).func.filter(|g| is_real_fn(s, *g))) else { return None };
    let _ = f;
    let body = s.known(g).body.clone()?;
    let mut site = Sizes::new(s, LARGE, 4, LARGE);
    site.m = Some(s.d(g).m);
    let mut found: Option<Di> = None;
    crate::base::ast::each(&body, &mut |st| {
        if let Sk::Return { v: Some(e), .. } = &st.k {
            match fn_value_at(s, &site, e, locals, depth + 1) {
                Some(h) if found.is_none() => found = Some(h),
                Some(h) if found == Some(h) => {}
                _ => found = Some(Di(u32::MAX)),
            }
        }
    });
    found.filter(|h| h.0 != u32::MAX)
}

/// Is the type of this expression a function type, under its alias name too?
fn indirect_ty(s: &Sem, t: &T) -> bool {
    match t {
        T::Fn(_) | T::Method(..) | T::Gen(_) | T::Const(_) => true,
        T::N(_, _, Some(d), _) => s.is_function_type(*d),
        _ => false,
    }
}

/// Every implementation of an interface method, for a call behind `dyn`.
fn impl_candidates(s: &Sem, g: Di) -> Vec<Di> {
    let (iface, name) = (s.d(g).interface, s.d(g).name);
    let Some(iface) = iface else { return vec![] };
    (0..s.decls.len() as u32)
        .map(Di)
        .filter(|h| s.d(*h).implements == Some(iface) && s.d(*h).name == name && s.d(*h).kind == "fn")
        .collect()
}

impl Count<'_> {
    /// The function a generic parameter stands for at this call, where the bound names it.
    fn generic_target(&self, f: &Ep, z: &Sizes) -> Option<Di> {
        if let K::Id(n) = &f.k {
            if let Some(g) = z.fns.get(&n.to_string()) {
                return Some(*g);
            }
            if let Some(top) = self.open.last() {
                if let Some(g) = self.local_fns.get(&(*top, n.to_string())) {
                    return Some(*g);
                }
            }
        }
        if let Some(&top) = self.open.last() {
            if let Some(path) = place_text(f) {
                if let Some(g) = self.field_fns.get(&(top, path)) {
                    return Some(*g);
                }
            }
        }
        match &self.s.i(f).ty {
            T::Fn(d) => {
                if is_real_fn(self.s, *d) {
                    return Some(*d);
                }
            }
            T::Method(d, ..) => {
                if is_real_fn(self.s, *d) {
                    return Some(*d);
                }
            }
            _ => {}
        }
        let name = match &self.s.i(f).ty {
            T::Const(n) => *n,
            T::Gen(g) => match z.types.get(g) {
                Some(T::Const(n)) => *n,
                _ => return None,
            },
            _ => return None,
        };
        let m = self.s.d(*self.open.last()?).m;
        let g = *self.s.m(m).d.get(name)?;
        (self.s.d(g).kind == "fn").then_some(g)
    }
}

fn sum(all: impl Iterator<Item = Steps>) -> Steps {
    all.fold(0, Steps::saturating_add)
}

impl Count<'_> {
    /// The function type a call through a value names by its type, for what may stand there.
    fn type_key(&self, f: &Ep) -> Option<(u32, String)> {
        match self.s.i(f).ty.deref() {
            T::N(_, _, Some(d), _) => Some((self.s.d(*d).m.0, self.s.d(*d).name.to_string())),
            T::Fn(d) => Some((self.s.d(*d).m.0, self.s.d(*d).name.to_string())),
            T::Gen(g) => {
                let top = *self.open.last()?;
                let dcl = self.s.d(top);
                for (gn, bounds) in &dcl.gens {
                    if gn == g {
                        for b in bounds {
                            let head = b.split('[').next().unwrap();
                            if let Some(q) = self.s.m(dcl.m).d.get(head).copied().filter(|q| self.s.is_function_type(*q)) {
                                return Some((self.s.d(q).m.0, self.s.d(q).name.to_string()));
                            }
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }
    /// The most steps a call through a value of this type may take: every function
    /// given for the type in the program, at this call.
    fn by_type_max(&mut self, e: &Ep, f: &Ep, z: &Sizes, locals: &HashMap<String, Di>) -> Steps {
        let Some(key) = self.type_key(f) else { return 0 };
        let mut best = 0;
        let mut seen = std::collections::BTreeSet::new();
        let cands: Vec<Di> = self
            .s
            .values
            .iter()
            .filter(|(ft, _, _, _, _)| {
                let d = self.s.d(*ft);
                (d.m.0, d.name.to_string()) == key
            })
            .map(|v| v.1)
            .collect();
        for g in cands {
            if !seen.insert(g) {
                continue;
            }
            let d = self.s.d(g);
            let hz = z.called(e, g, locals);
            let v = if d.body.is_some() && d.costs.is_none() { self.body(g, &hz) } else { self.stated(&d, &hz) };
            best = best.max(v);
        }
        best
    }
    fn stated(&self, d: &Decl, z: &Sizes) -> Steps {
        let module = self.s.mod_name(d);
        let library = (module.starts_with("gabbro.") || module.starts_with("std.")) && !d.has("field");
        if let Some(c) = &d.costs {
            return z.value(c) + if library { 32 } else { 0 };
        }
        if d.has("field") {
            return 1;
        }
        if d.uses.iter().any(|u| u.0 == "allocate") {
            return 800 + 16 * z.named.get("count").copied().unwrap_or(8);
        }
        if module == "gabbro.crypto" || matches!(d.owner, Some("signed_question")) {
            return 3_216_000 + 1200 * z.len;
        }
        if module == "gabbro.core" { 32 } else { 256 }
    }
    fn body(&mut self, f: Di, z: &Sizes) -> Steps {
        let Some(b) = self.s.known(f).body.clone() else { return 0 };
        if self.open.contains(&f) {
            return ENDLESS;
        }
        self.open.push(f);
        let n = self.block(&b, z);
        self.open.pop();
        n
    }
    fn expr(&mut self, e: &Ep, z: &Sizes) -> Steps {
        let parts = |c: &mut Self| sum(e.parts().into_iter().map(|x| c.expr(x, z)));
        match &e.k {
            K::Lit(..) | K::Id(_) | K::Dot(_) => 1,
            K::Rep(a, n) => {
                let count = if n.is_lit() { z.value(n) } else { 16 };
                self.expr(a, z).saturating_add(count)
            }
            K::Bin(o, a, _) if self.s.i(a).ty.deref().n().get(1..).and_then(|w| w.parse().ok()).is_some_and(|w: u32| w > 64) => {
                parts(self) + if matches!(*o, "/" | "%") { 200 } else { 8 }
            }
            K::Un(..) | K::Bin(..) | K::As(..) => 1 + parts(self),
            K::Fld(a, _) if matches!(self.s.i(a).ty, crate::sem::ty::T::Mod(_)) => 1,
            K::Fld(..) => 1 + parts(self),
            // The base, the index times the size, then the load.
            K::Idx(..) => 5 + parts(self),
            K::Try(_) | K::OrElse(..) => 3 + parts(self),
            K::Call(f, args) => {
                let info = self.s.i(e);
                let given = sum(args.iter().map(|a| 1 + self.expr(&a.1, z))) + 2;
                let on = match &f.k {
                    K::Fld(a, _) if info.receiver.is_some() => self.expr(a, z),
                    _ => 0,
                };
                let via = self.generic_target(f, z);
                let target = via.or(info.func.filter(|g| is_real_fn(self.s, *g)));
                let locals: HashMap<String, Di> = self
                    .open
                    .last()
                    .map(|t| {
                        self.local_fns
                            .iter()
                            .filter(|((f, _), _)| f == t)
                            .map(|((_, n), g)| (n.clone(), *g))
                            .collect()
                    })
                    .unwrap_or_default();
                let called = match target {
                    None => {
                        // Behind a spinning lock an indirect call that no name decides (a
                        // function value in a place, a `dyn` without implementations) has no
                        // bound that can be stated: it counts as endless. A constructor call
                        // (its type is the thing built, no function type) counts its arguments.
                        // Where the value is not known, what may stand for its type counts:
                        // every function given for that type in the program.
                        let indirect = indirect_ty(self.s, &self.s.i(f).ty);
                        let by_type = if indirect { self.by_type_max(e, f, z, &locals) } else { 0 };
                        if by_type > 0 {
                            by_type
                        } else if self.resolve_generic && indirect {
                            ENDLESS
                        } else {
                            args.len() as Steps
                        }
                    }
                    Some(g) => {
                        let (d, z) = (self.s.d(g), z.called(e, g, &locals));
                        if d.interface.is_some() {
                            // Behind `dyn` every implementation may stand there: count the most.
                            let mut best = if d.body.is_some() && d.costs.is_none() {
                                self.body(g, &z)
                            } else {
                                self.stated(&d, &z)
                            };
                            for h in impl_candidates(self.s, g) {
                                let (hd, hz) = (self.s.d(h), z.called(e, h, &locals));
                                let v = if hd.body.is_some() && hd.costs.is_none() {
                                    self.body(h, &hz)
                                } else {
                                    self.stated(&hd, &hz)
                                };
                                best = best.max(v);
                            }
                            best
                        } else if d.body.is_some() && d.costs.is_none() {
                            self.body(g, &z)
                        } else {
                            self.stated(&d, &z)
                        }
                    }
                };
                sum([given, on, called].into_iter())
            }
            _ => parts(self),
        }
    }
    fn block(&mut self, b: &Body, z: &Sizes) -> Steps {
        sum(b.iter().map(|s| self.statement(s, z)))
    }
    fn other(&mut self, b: &Option<Body>, z: &Sizes) -> Steps {
        b.as_ref().map_or(0, |b| self.block(b, z))
    }
    fn statement(&mut self, s: &S, z: &Sizes) -> Steps {
        let own = |c: &mut Self| sum(s.exprs().into_iter().map(|e| c.expr(e, z)));
        match &s.k {
            Sk::If { a, e, .. } => own(self) + 3 + self.block(a, z).max(self.other(e, z)),
            Sk::Match { arms, .. } => {
                let most = arms.iter().map(|a| self.block(&a.b, z)).max().unwrap_or(0);
                own(self) + 4 * arms.len() as Steps + most
            }
            Sk::With { b, e, .. } => own(self).saturating_add(self.block(b, z)).saturating_add(1 + self.other(e, z)),
            Sk::Block(b) | Sk::Defer { b, .. } => self.block(b, z),
            // Three runs at most where one fault is corrected, and the comparisons.
            Sk::Repeated { b, e, .. } => {
                let other = e.as_ref().map_or(0, |e| self.block(&e.1, z));
                self.block(b, z).saturating_mul(4).saturating_add(other)
            }
            Sk::Loop(x) => self.looped(s, x, z),
            Sk::Let { end, .. } | Sk::Assign { end, .. } | Sk::Expr { end, .. } | Sk::Return { end, .. } => {
                let end = if let End::Block(_, b) | End::Arm(_, b) = end { 3 + self.block(b, z) } else { 0 };
                own(self).saturating_add(1 + end)
            }
            Sk::Assert(_) => 0,
            Sk::Jump { .. } => 1,
        }
    }
    fn looped(&mut self, s: &S, x: &Loop, z: &Sizes) -> Steps {
        let (before, passes, each) = match x.src.as_ref().map(|e| &e.k) {
            Some(K::Rng(_, a, b)) => (0, (z.value(b) - z.value(a)).max(0), 6),
            // Chunks: they are built, then each has its start, length and address.
            Some(_) => (300, (z.len + z.lanes - 1) / z.lanes, 64),
            None => (0, self.passes(s, x, z), x.c.as_ref().map_or(0, |c| self.expr(c, z)) + 2),
        };
        let pass = self.block(&x.b, z).saturating_add(each + 1);
        let after = self.other(&x.e, z);
        sum([before, passes.saturating_mul(pass), each, after].into_iter())
    }
    fn passes(&mut self, s: &S, x: &Loop, z: &Sizes) -> Steps {
        let clause = |k: &str| x.clauses.iter().find(|c| c.0 == k).map(|c| &c.1);
        if let Some(b) = clause("bounded") {
            return z.value(b);
        }
        if self.halving.halved.contains(&s.id) {
            return HALVINGS;
        }
        let large = Sizes { named: z.named.clone(), types: z.types.clone(), other: LARGE, fns: z.fns.clone(), ..*z };
        // Of a number below 0 more than `b` lies between it and `b`.
        let more = if self.halving.below.contains(&s.id) { ENDLESS } else { 0 };
        if let Some(m) = clause("decreases") {
            return large.most(m) + 1 + more;
        }
        match x.c.as_ref().map(|c| &c.k) {
            Some(K::Bin("<" | "<=", _, b)) => large.most(b) + 1 + more,
            _ => ENDLESS,
        }
    }
}

const LANES: [Steps; 3] = [4, 32, 256];
/// The 32 steps beside `costs` hold for an empty slice too.
const LENGTHS: [Steps; 5] = [0, 1, 31, 1000, 1_000_000];

pub fn cost(s: &mut Sem) -> Report {
    let halving = super::halves::find(s, false);
    let mut r = Report::new("cost");
    let mut n = 0;
    // What fields and locals stand for, for every function (and again for the
    // functions a `when` reaches under each choice), as in `hold`.
    let (mut field_fns, mut local_fns) = (HashMap::new(), HashMap::new());
    let tainted0 = s.tainted_fns();
    for g in with_body(s) {
        if tainted0.contains(&g) {
            continue;
        }
        if let Some(b) = s.known(g).body.clone() {
            field_fns.extend(field_bindings(s, g, &b));
            local_fns.extend(local_bindings(s, g, &b));
        }
    }
    let (mut bound_cfg, mut bound_done) = (vec![], false);
    for i in with_body(s) {
        let d0 = s.d(i);
        let Some(stated) = d0.costs.clone() else { continue };
        for (k, cfg) in s.configs_for(i).into_iter().enumerate() {
            s.prepare(i, &cfg);
            if !bound_done || bound_cfg != cfg {
                s.refresh_tainted();
                let tainted = s.tainted_fns();
                field_fns.retain(|(g, _), _| !tainted.contains(g));
                local_fns.retain(|(g, _), _| !tainted.contains(g));
                for g in &tainted {
                    if let Some(b) = s.known(*g).body.clone() {
                        field_fns.extend(field_bindings(s, *g, &b));
                        local_fns.extend(local_bindings(s, *g, &b));
                    }
                }
                bound_cfg = cfg.clone();
                bound_done = true;
            }
            let d = s.d(i);
            if k == 0 {
                n += 1;
            }
        let mut worst: Option<(f64, Steps, Steps, Steps, Steps)> = None;
        for lanes in LANES {
            for len in LENGTHS {
                let z = Sizes::new(s, len, lanes, 8);
                let (counted, said) = (Count { s, halving: &halving, open: vec![], resolve_generic: false, field_fns: &field_fns, local_fns: &local_fns }.body(i, &z), z.value(&stated));
                let ratio = counted as f64 / said.max(1) as f64;
                if worst.is_none_or(|w| ratio >= w.0) {
                    worst = Some((ratio, counted, said, len, lanes));
                }
            }
        }
        let (ratio, counted, said, len, lanes) = worst.unwrap();
        let text = format!("counted {counted}, stated {said} at length {len} with {lanes} lanes");
        if ratio > 1.0 {
            r.refuse_whole(&d, "costs-too-low", &text);
        }
        r.notes.push(format!("{} {text}", d.name));
        }
    }
    r.summary = format!("{n} functions with costs, {} loops that halve or double", halving.halved.len());
    r
}

fn with_body(s: &Sem) -> Vec<Di> {
    functions(s).into_iter().filter(|i| s.d(*i).body.is_some()).collect()
}

/// The call that gives the guard, without the `?` behind it.
fn guard_call(g: &Ep) -> &Ep {
    if let K::Try(a) = &g.k { a } else { g }
}

/// The spinning lock that a guard holds.
fn spinning(s: &Sem, g: &Ep) -> Option<String> {
    let (on, ..) = super::method_call(guard_call(g))?;
    (s.i(on).ty.deref().n() == "spin_locked").then(|| dotted(on))
}


/// A place as text with its indices: `o.rs[0].f`, `b.peek`.
fn place_text(e: &Ep) -> Option<String> {
    fn index_text(e: &Ep) -> String {
        match &e.k {
            K::Lit(_, t) => t.to_string(),
            K::Id(n) => n.to_string(),
            _ => dotted(e),
        }
    }
    match &e.k {
        K::Id(n) => Some(n.to_string()),
        K::Fld(a, n) => Some(format!("{}.{n}", place_text(a)?)),
        K::Idx(a, i) => Some(format!("{}[{}]", place_text(a)?, index_text(i))),
        K::Idxn(a, is) => {
            let parts: Vec<String> = is.iter().map(index_text).collect();
            Some(format!("{}[{}]", place_text(a)?, parts.join(",")))
        }
        K::Un("*", a) | K::Gen(a, _) | K::Try(a) => place_text(a),
        _ => None,
    }
}

/// The named functions record fields of this function were built or set with (`Runner(f: f)`),
/// by the place from the local: a call through that place is counted as that function
/// under a spinning lock, also through an array of records.
pub(crate) fn field_bindings(s: &mut Sem, i: Di, body: &Body) -> HashMap<(Di, String), Di> {
    let mut out: HashMap<(Di, String), Di> = HashMap::new();
    let mut pairs: Vec<(String, Ep)> = vec![];
    crate::base::ast::each(body, &mut |st| match &st.k {
        Sk::Let { b: Bind::Name { n, .. }, v: Some(val), .. } => pairs.push((n.to_string(), val.clone())),
        Sk::Assign { p, v, .. } => {
            if let Some(base) = place_text(p) {
                pairs.push((base, v.clone()));
            }
        }
        _ => {}
    });
    fn register(s: &mut Sem, i: Di, out: &mut HashMap<(Di, String), Di>, base: String, v: &Ep) {
        let site = Sizes { s: &*s, types: Bound::new(), named: HashMap::new(), len: 0, lanes: 0, other: 0, m: Some(s.d(i).m), fns: HashMap::new() };
        if let Some(g) = fn_value_at(s, &site, v, &HashMap::new(), 0) {
            out.insert((i, base.clone()), g);
        }
        match &v.k {
            K::Call(_, args) => {
                let vty = s.i(v).ty.clone();
                let fields: Vec<Name> = s.members(&vty).iter().map(|f| f.0).collect();
                for (idx, (an, a)) in args.iter().enumerate() {
                    let field = (*an).or_else(|| fields.get(idx).copied());
                    if let Some(field) = field {
                        register(s, i, out, format!("{base}.{field}"), a);
                    }
                }
            }
            K::Arr(elems) => {
                for (idx, a) in elems.iter().enumerate() {
                    register(s, i, out, format!("{base}[{idx}]"), a);
                }
            }
            K::Un(_, a) | K::Try(a) | K::Gen(a, _) | K::As(a, _) => register(s, i, out, base, a),
            _ => {}
        }
    }
    for (base, v) in &pairs {
        register(s, i, &mut out, base.clone(), v);
    }
    out
}

/// The named functions a local of the function was bound or set with, by name, in scope:
/// a binding of an inner block does not stand behind it, and a setting that no name
/// decides ends the binding it overwrites.
pub(crate) fn local_bindings(s: &Sem, i: Di, body: &Body) -> HashMap<(Di, String), Di> {
    let site = Sizes { s, types: Bound::new(), named: HashMap::new(), len: 0, lanes: 0, other: 0, m: Some(s.d(i).m), fns: HashMap::new() };
    fn flatten(scopes: &[HashMap<String, Option<Di>>]) -> HashMap<String, Di> {
        let mut out = HashMap::new();
        for sc in scopes.iter().rev() {
            for (n, g) in sc {
                out.entry(n.clone()).or_insert_with(|| g.unwrap_or(Di(u32::MAX)));
            }
        }
        out.retain(|_, g| g.0 != u32::MAX);
        out
    }
    fn put(out: &mut HashMap<(Di, String), Di>, undo: &mut Vec<((Di, String), Option<Di>)>, key: (Di, String), g: Option<Di>) {
        undo.push((key.clone(), out.get(&key).copied()));
        match g {
            Some(g) => {
                out.insert(key, g);
            }
            None => {
                out.remove(&key);
            }
        }
    }
    fn walk(
        s: &Sem,
        site: &Sizes,
        i: Di,
        b: &Body,
        scopes: &mut Vec<HashMap<String, Option<Di>>>,
        out: &mut HashMap<(Di, String), Di>,
        undo: &mut Vec<((Di, String), Option<Di>)>,
    ) {
        fn scoped(
            s: &Sem,
            site: &Sizes,
            i: Di,
            b: &Body,
            scopes: &mut Vec<HashMap<String, Option<Di>>>,
            out: &mut HashMap<(Di, String), Di>,
            undo: &mut Vec<((Di, String), Option<Di>)>,
        ) {
            // What a block binds stands inside it only: undo its writes on leaving,
            // instead of copying the whole map for every block.
            let mark = undo.len();
            scopes.push(HashMap::new());
            walk(s, site, i, b, scopes, out, undo);
            scopes.pop();
            for (key, old) in undo.drain(mark..).collect::<Vec<_>>().into_iter().rev() {
                match old {
                    Some(g) => {
                        out.insert(key, g);
                    }
                    None => {
                        out.remove(&key);
                    }
                }
            }
        }
        fn end(
            s: &Sem,
            site: &Sizes,
            i: Di,
            e: &End,
            scopes: &mut Vec<HashMap<String, Option<Di>>>,
            out: &mut HashMap<(Di, String), Di>,
            undo: &mut Vec<((Di, String), Option<Di>)>,
        ) {
            match e {
                End::Block(_, b) | End::Arm(_, b) => scoped(s, site, i, b, scopes, out, undo),
                _ => {}
            }
        }
        for st in b {
            match &st.k {
                Sk::Let { b: bind, v: Some(v), end: e, .. } => {
                    if let Bind::Name { n, .. } = bind {
                        let g = fn_value_at(s, site, v, &flatten(scopes), 0);
                        scopes.last_mut().unwrap().insert(n.to_string(), g);
                        put(out, undo, (i, n.to_string()), g);
                    }
                    end(s, site, i, e, scopes, out, undo);
                }
                Sk::Let { end: e, .. } => end(s, site, i, e, scopes, out, undo),
                Sk::Assign { p, v, end: e, .. } => {
                    if let K::Id(n) = &p.k {
                        let g = fn_value_at(s, site, v, &flatten(scopes), 0);
                        let key = n.to_string();
                        if let Some(sc) = scopes.iter_mut().rev().find(|sc| sc.contains_key(&key)) {
                            sc.insert(key.clone(), g);
                        } else {
                            scopes.last_mut().unwrap().insert(key.clone(), g);
                        }
                        put(out, undo, (i, key), g);
                    }
                    end(s, site, i, e, scopes, out, undo);
                }
                Sk::Block(b) => scoped(s, site, i, b, scopes, out, undo),
                Sk::If { a, e, .. } => {
                    scoped(s, site, i, a, scopes, out, undo);
                    if let Some(e) = e {
                        scoped(s, site, i, e, scopes, out, undo);
                    }
                }
                Sk::With { b, e, .. } => {
                    scoped(s, site, i, b, scopes, out, undo);
                    if let Some(e) = e {
                        scoped(s, site, i, e, scopes, out, undo);
                    }
                }
                Sk::Loop(x) => {
                    scoped(s, site, i, &x.b, scopes, out, undo);
                    if let Some(e) = &x.e {
                        scoped(s, site, i, e, scopes, out, undo);
                    }
                }
                Sk::Match { arms, .. } => {
                    for a in arms {
                        scoped(s, site, i, &a.b, scopes, out, undo);
                    }
                }
                Sk::Defer { b, .. } => scoped(s, site, i, b, scopes, out, undo),
                Sk::Repeated { b, e, .. } => {
                    scoped(s, site, i, b, scopes, out, undo);
                    if let Some((_, e)) = e {
                        scoped(s, site, i, e, scopes, out, undo);
                    }
                }
                Sk::Expr { end: e, .. } | Sk::Return { end: e, .. } => end(s, site, i, e, scopes, out, undo),
                _ => {}
            }
        }
    }
    let mut out = HashMap::new();
    walk(s, &site, i, body, &mut vec![HashMap::new()], &mut out, &mut vec![]);
    out
}

pub fn hold(s: &mut Sem) -> Report {
    let r = hold_world(s);
    s.restore_when();
    r
}

fn hold_world(s: &mut Sem) -> Report {
    let dbg = std::env::var_os("GAB_HOLD_DEBUG").is_some();
    let t0 = std::time::Instant::now();
    let mut r = Report::new("hold");
    let (mut n, mut longest) = (0, (0, ""));
    // What a field or a local of a called function stands for: computed for every
    // function, and again for the functions a `when` reaches under each choice.
    let (mut field_fns, mut local_fns) = (HashMap::new(), HashMap::new());
    let tainted0 = s.tainted_fns();
    for g in with_body(s) {
        if tainted0.contains(&g) {
            continue;
        }
        if let Some(b) = s.known(g).body.clone() {
            field_fns.extend(field_bindings(s, g, &b));
            local_fns.extend(local_bindings(s, g, &b));
        }
    }
    // The sections are found under each choice, with the bindings of that choice
    // kept beside them; counting them is the work, and it is per section, so it
    // runs on several threads over copies of `s` prepared to the same choice.
    struct Job {
        i: Di,
        cfg: Vec<(usize, bool)>,
        group: usize,
        d: Arc<Decl>,
        line: usize,
        lock: String,
        b: Body,
        limits: Vec<(String, Steps)>,
        most: Steps,
        count: bool,
    }
    let mut jobs: Vec<Job> = vec![];
    let mut groups: Vec<(HashMap<(Di, String), Di>, HashMap<(Di, String), Di>)> = vec![];
    let mut bound_cfg: Vec<(usize, bool)> = vec![];
    let mut bound_done = false;
    for i in with_body(s) {
      for (k, cfg) in s.configs_for(i).into_iter().enumerate() {
        s.prepare(i, &cfg);
        if !bound_done || bound_cfg != cfg {
            s.refresh_tainted();
            let tainted = s.tainted_fns();
            field_fns.retain(|(g, _), _| !tainted.contains(g));
            local_fns.retain(|(g, _), _| !tainted.contains(g));
            for g in &tainted {
                if let Some(b) = s.known(*g).body.clone() {
                    field_fns.extend(field_bindings(s, *g, &b));
                    local_fns.extend(local_bindings(s, *g, &b));
                }
            }
            bound_cfg = cfg.clone();
            bound_done = true;
            groups.push((field_fns.clone(), local_fns.clone()));
        }
        let d = s.d(i);
        let Some(body) = s.known(i).body.clone() else { continue };
        let limits = limited(s, i);
        let most = s.policy_number(d.m, "hold_steps").map_or(HOLD_STEPS, |n| n as Steps);
        crate::base::ast::each(&body, &mut |x| {
            let Sk::With { guards, b, .. } = &x.k else { return };
            for lock in guards.iter().filter_map(|g| spinning(s, &g.1)) {
                jobs.push(Job {
                    i,
                    cfg: cfg.clone(),
                    group: groups.len() - 1,
                    d: d.clone(),
                    line: x.l,
                    lock,
                    b: b.clone(),
                    limits: limits.clone(),
                    most,
                    count: k == 0,
                });
            }
        });
      }
    }
    if dbg {
        eprintln!(
            "hold-debug jobs {} groups {} fns {} prepares-done {:.3}s",
            jobs.len(),
            groups.len(),
            with_body(s).len(),
            t0.elapsed().as_secs_f32()
        );
    }
    // The halving questions are proved by vc over the whole program; they
    // are owed only where a section is counted. A program with no section
    // under a spinning lock pays nothing for them.
    if jobs.is_empty() {
        r.summary = format!("{n} sections under a spinning lock, the longest {} steps in {}", longest.0, longest.1);
        return r;
    }
    let halving = super::halves::find(s, true);
    if dbg {
        eprintln!("hold-debug halving {:.3}s", t0.elapsed().as_secs_f32());
    }
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).clamp(1, 8);
    let counted: Vec<(usize, Steps)> = if threads == 1 || jobs.len() < 8 {
        let mut s = s.clone();
        jobs.iter()
            .enumerate()
            .map(|(seq, j)| {
                s.prepare(j.i, &j.cfg);
                let (ff, lf) = &groups[j.group];
                let mut z = Sizes::new(&s, LARGE, 4, LARGE);
                z.m = Some(j.d.m);
                z.named.extend(j.limits.iter().cloned());
                let steps = Count { s: &s, halving: &halving, open: vec![j.i], resolve_generic: true, field_fns: ff, local_fns: lf }.block(&j.b, &z);
                (seq, steps)
            })
            .collect()
    } else {
        let chunk = jobs.len().div_ceil(threads);
        let parts: Vec<&[Job]> = jobs.chunks(chunk).collect();
        let s = &*s;
        let halving = &halving;
        let groups = &groups;
        std::thread::scope(|scope| {
            let mut handles = vec![];
            for part in parts {
                let halving = halving;
                let groups = groups;
                let work = std::thread::Builder::new().stack_size(256 << 20);
                handles.push(
                    work.spawn_scoped(scope, move || {
                        let mut s = s.clone();
                        part.iter()
                            .enumerate()
                            .map(|(_seq, j)| {
                                s.prepare(j.i, &j.cfg);
                                let (ff, lf) = &groups[j.group];
                                let mut z = Sizes::new(&s, LARGE, 4, LARGE);
                                z.m = Some(j.d.m);
                                z.named.extend(j.limits.iter().cloned());
                                let steps = Count { s: &s, halving, open: vec![j.i], resolve_generic: true, field_fns: ff, local_fns: lf }.block(&j.b, &z);
                                steps
                            })
                            .collect::<Vec<_>>()
                    })
                    .expect("a thread"),
                );
            }
            let mut out: Vec<(usize, Steps)> = vec![];
            let mut at = 0usize;
            for h in handles {
                for steps in h.join().expect("a run") {
                    out.push((at, steps));
                    at += 1;
                }
            }
            out
        })
    };
    if dbg {
        eprintln!("hold-debug counted {:.3}s", t0.elapsed().as_secs_f32());
    }
    for (seq, steps) in counted {
        let j = &jobs[seq];
        if j.count {
            n += 1;
        }
        longest = longest.max((steps, j.d.name));
        if steps > j.most {
            r.refuse(&j.d, j.line, "hold-too-long", format!("{steps} steps under {}", j.lock));
        }
    }
    r.summary = format!("{n} sections under a spinning lock, the longest {} steps in {}", longest.0, longest.1);
    r
}

/// Handlers, sections under spinning locks and limited sections have a bound of their steps (section 7.7).
pub fn bounds(s: &mut Sem) -> Report {
    let r = bounds_world(s);
    s.restore_when();
    r
}

fn bounds_world(s: &mut Sem) -> Report {
    let mut r = Report::new("bnd");
    let (mut n, mut known) = (0, HashMap::new());
    let mut refreshed: Vec<(usize, bool)> = vec![];
    let mut refreshed_done = false;
    for i in with_body(s) {
      for (k, cfg) in s.configs_for(i).into_iter().enumerate() {
        s.prepare(i, &cfg);
        if !refreshed_done || refreshed != cfg {
            s.refresh_tainted();
            refreshed = cfg.clone();
            refreshed_done = true;
        }
        let d = s.d(i);
        let Some(body) = s.known(i).body.clone() else { continue };
        let mut owed: Vec<(&str, String, &Body, usize)> = vec![];
        let on = d.on.as_ref().and_then(|e| e.call()).and_then(|c| c.0.id());
        if matches!(on, Some("interrupt" | "exception")) {
            owed.push(("time-unproven", "the handler".into(), &body, 0));
        }
        crate::base::ast::each(&body, &mut |x| {
            let Sk::With { guards, b, .. } = &x.k else { return };
            for g in guards.iter().filter_map(|g| s.i(guard_call(&g.1)).func).map(|g| s.d(g)) {
                let of = g.owner.unwrap_or(last_part(s.mod_name(&g)));
                if matches!((of, g.name), ("spin_locked", "lock" | "try_lock") | ("time", "limit")) {
                    let name = if of == "time" { "time-unproven" } else { "hold-too-long" };
                    owed.push((name, format!("the section with {of}.{}", g.name), b, x.l));
                }
            }
        });
        for (name, what, b, l) in owed {
            if k == 0 {
                n += 1;
            }
            if let Some(why) = unbounded(s, b, &d, &mut known) {
                let text = format!("{what}: {why}");
                if l == 0 {
                    r.refuse_whole(&d, name, text);
                } else {
                    r.refuse(&d, l, name, text);
                }
            }
        }
      }
    }
    r.summary = format!("{n} bounds owed");
    r
}

type Known = HashMap<Di, Option<String>>;

/// Why the steps of the statements have no bound for the module of `d`.
fn unbounded(s: &Sem, b: &Body, d: &Decl, known: &mut Known) -> Option<String> {
    let mut why = None;
    crate::base::ast::each(b, &mut |x| {
        if let Sk::Loop(l) = &x.k {
            if l.kind == "loop" && !l.clauses.iter().any(|c| matches!(c.0, "bounded" | "decreases")) {
                why.get_or_insert("an endless loop".to_string());
            }
        }
    });
    crate::base::ast::each_expr(b, &mut |e| {
        if why.is_none() && e.call().is_some() {
            why = s.i(e).func.and_then(|g| function_unbounded(s, g, d, known));
        }
    });
    why
}

fn function_unbounded(s: &Sem, i: Di, from: &Decl, known: &mut Known) -> Option<String> {
    let d = s.d(i);
    let gives_back = matches!(d.owner, Some("lent" | "batch_of"))
        && matches!(d.name, "take_back" | "free" | "allow" | "finish");
    let told = d.body.is_none() || s.mod_name(&d).starts_with("gabbro.");
    if d.kind != "fn" || d.costs.is_some() || d.has("field") || gives_back || told {
        return None;
    }
    if d.public && d.m != from.m {
        let std = if is_std(s.mod_name(&d)) { "the library's " } else { "" };
        return Some(format!("{std}{}.{} states no costs", s.mod_name(&d), d.name));
    }
    if let Some(k) = known.get(&i) {
        return k.clone();
    }
    known.insert(i, Some("recursion".into()));
    let body = s.known(i).body.clone()?;
    let why = unbounded(s, &body, &d, known);
    known.insert(i, why.clone());
    why
}
