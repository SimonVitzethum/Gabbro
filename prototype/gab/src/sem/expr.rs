//! The types of expressions, and what each form of them asks for.
use super::fun::{Fail, Fun, Place};
use super::ty::*;
use super::typ::literal_value;
use super::Named;
use crate::base::ast::{Ep, E, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::base::tree::Np;

/// Types whose values carry the label `secret`.
const LABELLED: [&str; 5] = ["secret", "key", "Sealer", "Opener", "session_secret"];
/// Bounds that keep a value small enough to copy.
const SMALL: [&str; 11] =
    ["copied", "scalar", "number", "integer", "floating", "word", "unsigned", "signed", "function", "later", "device_name"];
/// The values a borrowed copy may have at most, in bytes.
const COPY: u64 = 64;

/// Exact digits and largest exponent of the float types: what a conversion keeps.
fn float_form(n: Name) -> Option<(u32, u32)> {
    Some(match n {
        "f8" => (4, 7),
        "f8_wide" => (3, 15),
        "f16" => (11, 15),
        "bf16" => (8, 127),
        "f32" => (24, 127),
        "f64" => (53, 1023),
        _ => return None,
    })
}

/// The lane of a vector, the number of a flushed one.
fn lane(t: &T) -> &T {
    if matches!(t.n(), "vec" | "flushed") && !t.args().is_empty() { t.arg(0) } else { t }
}

fn in_range(v: i128, n: Name) -> bool {
    let w = width(n);
    match n.starts_with('u') {
        true => v >= 0 && (w >= 127 || v < 1 << w),
        false => w == 128 || (-(1 << (w - 1))..1 << (w - 1)).contains(&v),
    }
}

/// An expression as a text without blanks and parentheses.
fn as_written(e: &Ep) -> String {
    let all = |v: Vec<&Ep>| v.into_iter().map(as_written).collect::<Vec<_>>().join(",");
    match &e.k {
        K::Id(n) | K::Lit(_, n) => n.to_string(),
        K::Dot(n) => format!(".{n}"),
        K::Fld(a, n) => format!("{}.{n}", as_written(a)),
        K::Un(o, a) => format!("{o}{}", as_written(a)),
        K::Bin(o, a, b) | K::Rng(o, a, b) => format!("{}{o}{}", as_written(a), as_written(b)),
        K::Try(a) => format!("{}?", as_written(a)),
        K::As(a, t) => format!("{}as{}", as_written(a), t.text()),
        K::Idx(a, b) => format!("{}[{}]", as_written(a), as_written(b)),
        K::Idxn(a, b) => format!("{}[{}]", as_written(a), all(b.iter().collect())),
        K::Arr(b) => format!("[{}]", all(b.iter().collect())),
        K::Rep(a, b) => format!("[{};{}]", as_written(a), as_written(b)),
        K::Call(f, a) => {
            let one = |x: &(Option<Name>, Ep)| x.0.map_or(String::new(), |n| format!("{n}:")) + &as_written(&x.1);
            if a.is_empty() {
                return format!("{}()", as_written(f));
            }
            format!("{}{}", as_written(f), a.iter().map(one).collect::<Vec<_>>().join(","))
        }
        _ => "other".into(),
    }
}

/// Where every expression goes with its type, if `GAB_TYPES` names a file: what other readers of the language compare with.
fn types_out() -> Option<&'static std::sync::Mutex<std::io::BufWriter<std::fs::File>>> {
    static OUT: std::sync::OnceLock<Option<std::sync::Mutex<std::io::BufWriter<std::fs::File>>>> = std::sync::OnceLock::new();
    OUT.get_or_init(|| {
        let path = std::env::var_os("GAB_TYPES")?;
        std::fs::File::options().append(true).create(true).open(path).ok().map(|f| std::sync::Mutex::new(std::io::BufWriter::with_capacity(1, f)))
    }).as_ref()
}

impl Fun<'_> {
    pub fn ex(&mut self, e: &Ep, want: &T) -> T {
        self.ex_as(e, want, Place::Value, Fail::Nobody)
    }
    pub fn ex_place(&mut self, e: &Ep) -> T {
        self.ex_as(e, &T::Nil, Place::Named, Fail::Nobody)
    }
    pub fn ex_as(&mut self, e: &Ep, want: &T, place: Place, fail: Fail) -> T {
        let folds = matches!(e.k, K::Lit(..) | K::Bin(..) | K::Un(..)) && !self.clause && !self.folding;
        let value = if folds { literal_value(e) } else { None };
        self.folding |= value.is_some();
        let t = self.form(e, want, place, fail);
        self.c.i_mut(e).ty = t.clone();
        self.c.count.expressions += 1;
        if let Some(out) = types_out() {
            use std::io::Write;
            let _ = writeln!(out.lock().unwrap(), "{}\t{}\t{t}", self.d.name, as_written(e));
        }
        if !matches!(t, T::Method(..)) && self.c.holds(&t, &|x| LABELLED.contains(&x.n())) {
            self.uses.insert(("label", ""));
        }
        if let Some(v) = value {
            self.folding = false;
            let n = self.lift(&t).n();
            if is_int(n) && !in_range(v, n) {
                self.err(e.l, "overflow-possible", format!("{v} as {n}"));
            }
        }
        if place == Place::Value && !self.clause && !matches!(t, T::Method(..)) {
            self.check_copy(e, &t);
        }
        t
    }
    /// What is read out of a place must be small, and memory that others change is read by operations.
    fn check_copy(&mut self, e: &Ep, t: &T) {
        if !matches!(e.k, K::Fld(..) | K::Idx(..) | K::Un("*", _)) {
            return;
        }
        if let T::Gen(g) = t {
            let bounds = self.bounds(g);
            if bounds.contains(&"plain") && !bounds.iter().any(|b| SMALL.contains(b)) {
                let text = format!("{g}: {}", bounds.join(" & "));
                self.err(e.l, "large-copy", text);
            }
        } else if let Some(z) = self.c.size(t).filter(|z| *z > COPY && !self.c.linear(t)) {
            self.err(e.l, "large-copy", format!("{t}, {z} bytes: borrow it with &, or write .copy()"));
        }
        if matches!(&e.k, K::Idx(_, i) if i.is_range()) {
            self.err(e.l, "type-mismatch", "a part stands behind a borrow");
        }
        if self.c.i(e).shared && !matches!(e.k, K::Un(..)) && !t.is_any() {
            self.err(e.l, "shared-access", Self::txt(e));
        }
    }
    /// Does the value behind a borrow implement the wanted interface?
    pub fn check_dyn(&mut self, want: &T, t: &T, l: usize) {
        let owned = want.n() == "own" && t.n() == "own" && matches!(want.args().first(), Some(T::Dyn(_)));
        let (w, v) = match (want, t) {
            (T::Ref(_, w), T::Ref(_, v)) => (&**w, &**v),
            _ if owned => (want.arg(0), t),
            _ => return,
        };
        let T::Dyn(i) = w else { return };
        let v = if v.n() == "own" && !v.args().is_empty() { v.arg(0) } else { v };
        if matches!(v, T::Dyn(_) | T::Any | T::Gen(_)) {
            return;
        }
        if v.decl().map(|d| self.c.d(d)).is_some_and(|d| d.has("opaque") || !d.is_data()) {
            return;
        }
        let n = match v {
            T::N(n, ..) => n,
            _ => "",
        };
        if !self.c.impls.iter().any(|x| x.interface == i.n() && x.target == n) {
            self.err(l, "type-mismatch", format!("{v} does not implement {}", i.n()));
        } else if let Some(iface) = i.decl() {
            // Behind the `dyn` nobody sees the implementation: whether the type behind
            // it uses more than the interface says is asked once every body stands.
            self.c.dyns.push((iface, name(n), self.c.at, l));
        }
        if self.c.impls.iter().any(|x| x.interface == i.n() && x.target == n) && owned && self.c.linear(v) && !self.c.ends_itself(i) {
            self.err(l, "value-leaked", format!("{v} holds linear values, and nothing of {} ends it", i.n()));
        }
    }
    /// The value of type `t` stands where `want` is expected.
    pub fn expect(&mut self, want: &T, t: &T, l: usize, what: &str) {
        if want.is_nil() {
            return;
        }
        if let T::Fn(f) = t {
            let mut w = want;
            while let Some(x) = w.element() {
                w = x;
            }
            if let Some(ft) = self.c.function_type(w) {
                self.expect_function(ft, &w.clone(), *f, l);
            } else if is_number(w.n()) || *w == boolean() {
                self.err(l, mismatch(want, t), format!("{what}expected {want} got the function {}", self.c.d(*f).name));
            }
            return;
        }
        self.check_dyn(want, t, l);
        if want.is_mut() && inner_range(want.deref()) != inner_range(t.deref()) && !want.has_gen() && t.is_mut() {
            self.err(l, "type-mismatch", format!("{what}expected {want}, but the elements have another range"));
        }
        // A function type stands against another the other way round in its parameters:
        // what is given must take every value the expected type may be called with, and
        // give one of the expected result.
        if let (Some(fw), Some(fh)) = (self.c.function_type(want), self.c.function_type(t)) {
            if fw != fh {
                let (gw, gh) = (self.c.function_of(fw), self.c.function_of(fh));
                let (a, b) = (self.c.signature(gw), self.c.signature(gh));
                let (ba, bb) = (self.c.bound_of(want), self.c.bound_of(t));
                let mut ok = a.params.len() == b.params.len();
                for ((_, x), (_, y)) in a.params.iter().zip(&b.params) {
                    let (x, y) = (self.c.subst(x, &ba), self.c.subst(y, &bb));
                    ok = ok && self.c.unify(&y, &x, &mut Bound::new());
                }
                let (ra, rb) = (self.c.subst(&a.result, &ba), self.c.subst(&b.result, &bb));
                ok = ok && self.c.unify(&rb, &ra, &mut Bound::new());
                if !ok {
                    self.err(l, mismatch(want, t), format!("{what}expected {want} got {t}"));
                }
            }
            return;
        }
        if !self.c.fits(want, t) {
            self.err(l, mismatch(want, t), format!("{what}expected {want} got {t}"));
        }
    }
    /// A function given as a value has the type and at most the uses that the function type states.
    fn expect_function(&mut self, ft: Di, w: &T, f: Di, l: usize) {
        let g = self.c.function_of(ft);
        let (a, b, bound) = (self.c.signature(g), self.c.signature(f), self.c.bound_of(w));
        self.c.values.push((g, f, self.c.at, l, self.m));
        let mut open = Bound::new();
        let captured = self.c.captured.get(&f).map_or(0, |x| x.0.len());
        let mut fits = a.params.len() + captured == b.params.len();
        for (x, y) in a.params.iter().zip(&b.params) {
            let x = self.c.subst(&x.1, &bound);
            fits = fits && self.c.unify(&y.1, &x, &mut open);
        }
        let result = self.c.subst(&a.result, &bound);
        fits = fits && self.c.unify(&b.result, &result, &mut open);
        let (name, kind) = (self.c.d(f).name, self.c.d(ft).name);
        if !fits {
            self.err(l, "contract-mismatch", format!("{name} is no {kind}"));
            return;
        }
        // The failure the function type states is the whole of what the
        // given function may fail with: a failure of its own that the type
        // does not name would run through whoever took the parameter.
        let ea = self.c.subst(&a.error, &bound);
        if !b.error.is_nil() && !b.error.has_gen() && ea != b.error {
            let es = if ea.is_nil() { "no failure".to_string() } else { ea.to_string() };
            self.err(l, "contract-mismatch", format!("{name} fails with {}, but {kind} states {es}", b.error));
        }
        if self.c.in_progress.contains(&f) {
            // The uses of a function that is still being checked are not known yet; asking
            // now would give it none, wherever the giving stands in the check. The same
            // question is put again once every body stands (finish_uses in top.rs).
            self.c.deferred.push((ft, f, self.c.at, l, self.m));
            return;
        }
        self.c.contract_uses(ft, f, l);
    }
    fn form(&mut self, e: &Ep, want: &T, place: Place, fail: Fail) -> T {
        let l = e.l;
        match &e.k {
            K::Lit(kind, text) => {
                let t = self.literal(kind, want);
                if !float_holds(&t, kind, text) {
                    self.err(e.l, "overflow-possible", format!("{text} is no {t}"));
                }
                t
            }
            K::Id(n) => self.identifier(e, n, place),
            K::Dot(n) => self.case_name(n, want, place, l),
            K::Uninit => {
                if want.is_nil() {
                    self.err(l, "type-needed", "uninit");
                    return T::Any;
                }
                // A type that holds something linear is never `uninit` (10.1).
                if self.c.linear(&want.deref()) {
                    self.err(l, "value-leaked", format!("{want} holds linear values: no `uninit` of it"));
                }
                want.clone()
            }
            K::OrElse(a, b) => {
                let t = self.ex_as(a, want, Place::Value, Fail::Default);
                self.need_failure(a, l);
                let bt = self.ex(b, &t);
                self.expect(&t, &bt, l, "else ");
                t
            }
            K::Arr(xs) if want.n() == "vec" => self.lanes(xs, xs.len().to_string(), want, l),
            K::Rep(x, n) if want.n() == "vec" => self.lanes(std::slice::from_ref(x), Self::txt(n).into(), want, l),
            K::Arr(xs) => {
                let mut et = wanted_element(want);
                let begun = self.waiting.len();
                for x in xs {
                    let t = self.ex(x, &et);
                    self.waits_for_call(x);
                    if et.is_nil() && t != T::Int {
                        et = t;
                    } else if !et.is_nil() {
                        self.expect(&et, &t, l, "");
                    }
                }
                self.waiting.truncate(begun);
                array(name(&xs.len().to_string()), if et.is_nil() { T::Any } else { et })
            }
            K::Rep(x, n) => {
                let et = wanted_element(want);
                let t = self.ex(x, &et);
                self.expect(&et, &t, l, "");
                let count = self.ex(n, &usize_());
                self.expect(&usize_(), &count, l, "");
                let n = match self.c.const_value(n, self.m, 0) {
                    Some(v) => name(&v.to_string()),
                    None => self.c.value_of(Some(self.m), &super::typ::len_text(n)),
                };
                let et = if et.is_nil() { t } else { et };
                // A value that is copied is evaluated once; one that is not is built in each place, from constants.
                let copied = matches!(&et, T::Ref(m, _) if !matches!(*m, "mut" | "out")) || self.meets(&et, "copied", self.m) || self.meets(&et, "plain", self.m);
                if !copied {
                    let mut local = None;
                    x.visit(&mut |y| local = local.or(y.id().filter(|n| self.get(n).is_some())));
                    if let Some(n) = local {
                        self.err(l, "not-constant", n);
                    }
                }
                array(n, et)
            }
            K::Quant(_, ns, src, body) => {
                self.over(ns, src, body, l);
                self.index_rule(ns, src, body);
                boolean()
            }
            K::Sum(n, src, body) => self.over(&[*n], src, body, l),
            K::Un(op, x) => self.unary(op, x, want, place, l),
            K::As(x, t) => self.conversion(x, t, l),
            K::Bin(op, a, b) => {
                let t = self.binary(e, (op, a, b), want);
                if matches!(*op, "+?" | "-?" | "*?") && fail == Fail::Nobody && !self.clause {
                    self.err(l, "failure-unhandled", format!("{op} can fail with Overflow"));
                }
                t
            }
            K::Lend(x, y, r) => self.lend(e, x, y, r, fail),
            K::Try(x) => self.question(x, want, l),
            K::Rng(_, a, b) => {
                let (t, t2) = (self.ex(a, &T::Nil), self.ex(b, &T::Nil));
                if t == T::Int { t2 } else { t }
            }
            K::Gen(f, args) => T::With(self.ex_place(f).into(), args.clone().into()),
            K::Idx(a, i) => self.index(e, a, i, place),
            K::Idxn(a, xs) => self.indices(a, xs, place, l),
            K::Fld(..) => self.field(e, place),
            K::Call(f, args) => self.call(e, f, args, want, fail),
            K::Fun(z) => {
                // A function written where it is used, of a declared function type:
                // the type says its parameters, result and contract.
                let ft = self
                    .c
                    .function_type(want)
                    .or(match want {
                        T::Fn(d) => Some(*d),
                        _ => None,
                    });
                let Some(ft) = ft else {
                    self.err(l, "type-needed", "a function stands where a parameter takes one");
                    return T::Any;
                };
                let T::Const(n) = self.c.literal(z) else {
                    self.err(l, "type-needed", "a function stands where a parameter takes one");
                    return T::Any;
                };
                if !self.c.m(self.m).d.contains_key(&n) {
                    let g = self.c.function_of(ft);
                    let (s, b) = (self.c.signature(g), self.c.bound_of(want));
                    let sig = crate::sem::Sig {
                        params: s.params.iter().map(|p| (p.0, self.c.subst(&p.1, &b))).collect(),
                        result: self.c.subst(&s.result, &b),
                        error: self.c.subst(&s.error, &b),
                    };
                    self.make_literal(n, z, Some(sig), (false, false), l);
                }
                let Some(&di) = self.c.m(self.m).d.get(&n) else { return T::Any };
                self.expect_function(ft, want, di, l);
                want.clone()
            }
        }
    }
    fn literal(&self, kind: Name, want: &T) -> T {
        match kind {
            "INT" => {
                let w = if want.is_ref() { want } else { self.lift(want.deref()) };
                if w.is_number() { w.clone() } else { T::Int }
            }
            "FLOAT" if want.is_float() => want.clone(),
            "FLOAT" => T::Float,
            "STRING" => borrow("", slice(u("u8"))),
            "CHAR" => u("u8"),
            _ => boolean(),
        }
    }
    fn identifier(&mut self, e: &Ep, n: Name, place: Place) -> T {
        let l = e.l;
        if let Some(v) = self.get(n) {
            let t = v.t.clone();
            if self.has_moved(n) && !self.clause {
                self.err(l, "used-after-move", n);
            }
            if place == Place::Value {
                self.take(e, &t);
            }
            return t;
        }
        if self.gs.contains(&n) {
            return self.parameter(n);
        }
        let mut d = self.c.find(self.m, n);
        if let Some(Named::D(i)) = d {
            let (decl, in_kernel) = (self.c.d(i), matches!(n, "lane" | "group" | "subgroup" | "cluster" | "grid"));
            let core = decl.m == self.c.core;
            if in_kernel && core && self.d.on.is_none() && self.d.kind == "fn" && !self.free {
                self.err(l, "name-unknown", format!("{n} outside a kernel"));
                return T::Any;
            }
            if core && decl.kind == "record" && self.c.m(self.m).is_language() {
                if let Some(m) = self.c.module_named(&format!("gabbro.{n}")) {
                    d = Some(Named::M(m));
                }
            }
        }
        if let Some(Named::D(i)) = d {
            let own = self.c.d(i);
            if self.c.facing && own.m == self.m && !(own.public && !own.folder_pub) && own.kind != "role" {
                self.err(l, "access-private", format!("{n}, which a caller cannot name"));
            }
        }
        match d {
            Some(Named::M(m)) => T::Mod(m),
            Some(Named::D(i)) => {
                let t = self.entity(i);
                // A static is a place for the whole run: given by value, anything in it that
                // is not plain would be copied into a second place that shares nothing but
                // its bits — a second lock cell, a second counter, a second owner. From a
                // static only plain values are copied out; every other value stays there,
                // used by borrow (`&core`, `core.lock()`), unless something is put in its
                // place (`replace`, `take`, which name the place and never copy it).
                if place == Place::Value && !self.clause && matches!(self.c.d(i).kind, "static" | "const") && self.c.movable_only(&t) {
                    self.err(l, "used-after-move", format!("{n}: a static {t} is borrowed, never given by value"));
                }
                t
            }
            None if matches!(n, "result" | "error") && self.clause => {
                let s = self.c.signature(self.i);
                let t = if n == "result" { &s.result } else { &s.error };
                if t.is_nil() { T::Any } else { t.clone() }
            }
            None if matches!(n, "grid" | "area" | "rights" | "raster" | "depth" | "target" | "mesh" | "launch") => {
                T::Word(n)
            }
            None => {
                if !self.free {
                    self.err(l, "name-unknown", n);
                }
                T::Any
            }
        }
    }
    /// A parameter in brackets that stands for a value or a type.
    pub fn parameter(&mut self, n: Name) -> T {
        let first = self.bounds(n).first().copied().unwrap_or("type");
        let kind = first.split('[').next().unwrap();
        if let Some(q) = self.c.find_kind(self.d.m, kind, "type").filter(|q| self.c.is_function_type(*q)) {
            let words = rx(r"[\w.]+").all(first);
            let args = words[1..].iter().map(|z| {
                let z = name(z.g(0));
                if self.gs.contains(&z) || z.contains('.') { T::Gen(z) } else { u(z) }
            });
            return n_of(self.c.d(q).name, args.collect(), Some(q));
        }
        if is_int(first) { u(first) } else { T::Param(n) }
    }
    fn case_name(&mut self, n: Name, want: &T, place: Place, l: usize) -> T {
        // A dotted name names a case, and only a union has cases: against any
        // other named type (a record such as `Failed`, whose written form is
        // `Failed()`) it is unknown, not a function value to call. Against a
        // type parameter or `Any` the decision waits for the type that stands
        // there; against a concrete type without a declaration there is
        // nothing a dot could name.
        if let Some(i) = want.deref().decl() {
            if self.c.d(i).kind == "union" {
                match self.c.case(i, n) {
                    None => {
                        let text = format!("case .{n} of {}", self.c.d(i).name);
                        self.err(l, "name-unknown", text);
                    }
                    Some(f) if !f.is_empty() && place != Place::Called => {
                        self.err(l, "argument-mismatch", format!("case .{n} has fields"));
                    }
                    _ => {}
                }
            } else {
                let text = format!("case .{n} of {}", self.c.d(i).name);
                self.err(l, "name-unknown", text);
            }
            return want.clone();
        }
        if want.is_nil() {
            if !self.free {
                self.err(l, "type-needed", format!(".{n}"));
            }
            return T::Any;
        }
        match want.deref() {
            T::Any | T::Gen(_) | T::Param(_) => want.clone(),
            _ => {
                self.err(l, "name-unknown", format!("case .{n} of {want}"));
                want.clone()
            }
        }
    }
    fn lanes(&mut self, xs: &[Ep], n: String, want: &T, l: usize) -> T {
        for x in xs {
            let t = self.ex(x, want.arg(0));
            self.expect(want.arg(0), &t, l, "");
        }
        if differ(&n, &want.arg(1).to_string()) {
            self.err(l, "type-mismatch", format!("{n} lanes for {want}"));
        }
        want.clone()
    }
    /// The body of a quantifier or a sum over its source.
    fn over(&mut self, ns: &[Name], src: &Ep, body: &Ep, l: usize) -> T {
        let before = std::mem::replace(&mut self.clause, true);
        let it = self.source(src);
        let var = |n: &Name| (*n, super::fun::Var { t: it.clone(), change: super::fun::Change::No, l });
        self.vars.push(ns.iter().map(var).collect());
        let t = self.ex(body, &T::Nil);
        self.vars.pop();
        self.clause = before;
        t
    }
    fn unary(&mut self, op: Name, x: &Ep, want: &T, place: Place, l: usize) -> T {
        match op {
            "!" => {
                let t = self.ex(x, &boolean());
                if t.n() == "secret" && t.arg(0).n() == "bool" {
                    return t;
                }
                self.expect(&boolean(), &t, l, "! ");
                boolean()
            }
            "-" | "~" => {
                let t = self.ex(x, want);
                let q = self.lift(&t);
                let q = match q.n() {
                    "vec" | "secret" | "flushed" if !q.args().is_empty() => q.arg(0),
                    _ => q,
                };
                let bad = q.is_unsigned() && op == "-" && !self.clause
                    || op == "~" && (q.is_float() || *q == T::Float)
                    || *q == boolean();
                if bad {
                    self.err(l, "type-mismatch", format!("{op} of {t}"));
                }
                t
            }
            "*" => {
                let t = self.ex_place(x);
                if t.is_any() {
                    return T::Any;
                }
                if t.n() == "own" {
                    return t.arg(0).clone();
                }
                let T::Ref(_, inner) = &t else {
                    self.err(l, "type-mismatch", format!("* of {t}"));
                    return T::Any;
                };
                if place == Place::Value && !self.clause && self.c.movable_only(inner) {
                    self.err(l, "value-leaked", format!("{inner} moved out of a borrow"));
                }
                (**inner).clone()
            }
            _ => self.borrowed(name(&op[1..]), x, want, l),
        }
    }
    fn borrowed(&mut self, mode: Name, x: &Ep, want: &T, l: usize) -> T {
        let w = match want {
            T::Ref(_, w) => (**w).clone(),
            _ => T::Nil,
        };
        let mut t = self.ex_as(x, &w, Place::Named, Fail::Nobody);
        if t.is_literal() && !w.is_nil() {
            t = w;
        }
        if !mode.is_empty() && !matches!(x.k, K::Rep(..)) && !self.mutable(x) {
            self.err(l, "assign-immutable", format!("&{mode} of {}", Self::txt(x)));
        }
        let shared = self.c.i(x).shared && t.n() != "lent";
        let b = borrow(mode, t);
        if shared { self.expose(b) } else { b }
    }
    /// The borrow as one of memory that others may change.
    pub fn expose(&self, t: T) -> T {
        match &t {
            T::Ref(m, x) if !matches!(x.n(), "atomic" | "exposed" | "register") => {
                borrow(m, self.c.mod_t("gabbro.shared", "exposed", vec![(**x).clone()]))
            }
            _ => t,
        }
    }
    fn conversion(&mut self, x: &Ep, to: &Np, l: usize) -> T {
        let t = self.ex(x, &T::Nil);
        let t = self.lift(&t).clone();
        let (gs, own) = (self.gs.clone(), self.own.clone());
        let w = self.c.typ(to, self.m, &gs, (!own.is_nil()).then_some(&own));
        if t.n() == "secret" && t.arg(0).is_number() && w.is_number() {
            let args = [&[w], &t.args()[1..]].concat();
            return t.with_args(args);
        }
        let bad = |f: &mut Self, more: &str| f.err(l, "type-mismatch", format!("{t} as {w}{more}"));
        if matches!(t, T::Array(..)) && w.n() == "vec" || t.n() == "vec" && matches!(w, T::Array(..)) {
            let parts = |q: &T| match q {
                T::Array(n, x) => ((**x).clone(), n.to_string()),
                q => (q.arg(0).clone(), q.arg(1).to_string()),
            };
            let ((x, n), (y, o)) = (parts(&t), parts(&w));
            if !self.c.fits(&y, &x) || differ(&n, &o) {
                bad(self, "");
            }
            return w;
        }
        if t.n() == "vec" && w.n() != "vec" {
            bad(self, "");
        }
        if w.is_int() && self.c.only_names(&t) {
            return w;
        }
        let number = t.is_number() || matches!(t.n(), "bool" | "vec");
        if !number && !t.is_any() && !t.is_literal() && !matches!(t, T::Gen(_)) {
            bad(self, "");
        }
        if t.n() == "bool" {
            self.err(l, "type-mismatch", "bool as number");
        }
        let (q, z) = (lane(&t), lane(&w));
        if (q.is_float() || *q == T::Float) && z.is_int() && !self.clause {
            bad(self, ": a float becomes an integer by an operation with a name");
        }
        if let (Some(a), Some(b), false) = (float_form(q.n()), float_form(z.n()), self.clause) {
            if a.0 > b.0 || a.1 > b.1 {
                bad(self, ": float.round_to rounds");
            }
        }
        w
    }
    fn lend(&mut self, e: &Ep, x: &Ep, y: &Ep, right: &Ep, fail: Fail) -> T {
        let l = e.l;
        let t = self.ex(x, &T::Nil);
        let to = self.ex_place(y);
        if t.n() != "own" {
            self.err(l, "type-mismatch", format!("lend of {t}"));
            return T::Any;
        }
        let r = Self::txt(right);
        let inner = t.arg(0).clone();
        self.c.i_mut(e).error = self.c.core_t("Rejected", vec![t.clone()]);
        if fail == Fail::Nobody {
            self.err(l, "failure-unhandled", "lend");
        }
        if inner.n() == "unwritten" && inner.arg(0).n() == "pages" {
            if r != ".write" {
                self.err(l, "read-before-write", "pages without contents are lent only for .write");
            }
            let args = vec![inner.arg(0).clone(), T::Const(Self::txt(y)), T::Const(".write")];
            return self.c.core_t("lent", args);
        }
        let (common, device) = (inner.n() == "common", inner.n() == "device");
        let holder = matches!(to.n(), "space" | "Machine");
        let paged = t.arg(1).to_string() == "pages" || common && inner.arg(0).n() == "pages";
        if inner.n() != "pages" && !(device && holder) && !paged {
            self.err(l, "memory-kind", t.to_string());
        }
        let kept = holder && inner.arg(0).n() == "pages";
        if common && !matches!(r, ".read" | ".execute") && !kept && r.starts_with('.') {
            self.err(l, "type-mismatch", format!("common memory lent for {r}"));
        }
        let to = match to.n() {
            "space" => to,
            "Machine" => u("guest"),
            _ => T::Const(Self::txt(y)),
        };
        if r == ".execute" {
            self.confirm(l, "lend for .execute");
        }
        let right = if r.starts_with('.') || self.gs.contains(&r) { r } else { ".some" };
        self.c.core_t("lent", vec![inner, to, T::Const(right)])
    }
    /// `e?`
    fn question(&mut self, x: &Ep, want: &T, l: usize) -> T {
        let t = self.ex_as(x, want, Place::Value, Fail::Up);
        if self.hole {
            self.err(l, "exit-impossible", "? inside a text");
        }
        let info = self.c.i(x).clone();
        if info.error.is_nil() {
            self.err(l, "value-unused", "? after a call that cannot fail");
            return t;
        }
        let mine = self.c.signature(self.i).error.clone();
        let failed = mine.n() == "Failed";
        let back = if self.c.linear(&info.error) || info.holds {
            if failed { self.handed_back(x, &info.error) } else { None }
        } else {
            None
        };
        let before = self.moved.clone();
        match &back {
            Some(b) => {
                if let Some(m) = &mut self.moved {
                    m.retain(|x| !b.contains(x));
                }
            }
            None => {
                self.propagate(&info.error, l);
                if info.holds && failed {
                    self.err(l, "value-leaked", "? drops the arguments that were moved");
                }
            }
        }
        if !self.clause {
            // A failing `?` leaves by way of the function and joins its scopes.
            self.implicit_scope_waits(l, 0, false);
            let given: std::collections::BTreeSet<Name> = back.clone().unwrap_or_default();
            self.ends_check(l, &given);
            self.check_end(0, l, "this `?`", true);
        }
        self.moved = before;
        t
    }
    fn propagate(&mut self, error: &T, l: usize) {
        if self.loops.iter().any(|x| x.linear) {
            self.err(l, "value-leaked", "? leaves a loop that takes its source apart");
        }
        let mine = self.c.signature(self.i).error.clone();
        if mine.is_nil() {
            self.err(l, "failure-unhandled", "? in a function that cannot fail");
            return;
        }
        if self.c.fits(&mine, error) {
            return;
        }
        if let Some(i) = mine.decl() {
            if self.caused(&mine, error) {
                return;
            }
            let d = self.c.d(i);
            if d.name == "Failed" && d.m == self.c.core {
                if self.c.linear(error) {
                    self.err(l, "value-leaked", format!("? drops {error}"));
                }
                return;
            }
            if d.kind == "union" {
                let same = |t: &T| t.n() == error.n() && t.decl() == error.decl() && t.args() == error.args();
                let fit = self.c.cases(i).iter().filter(|(_, f)| f.len() == 1 && same(&f[0].1)).count();
                if fit == 1 {
                    return;
                }
            }
        }
        self.err(l, "type-mismatch", format!("? of {error} in a function that fails with {mine}"));
    }
    /// Has `mine` a function that makes it of this error, by the interface `caused_by`?
    fn caused(&mut self, mine: &T, error: &T) -> bool {
        let from = self.interface_arguments(mine, "caused_by");
        from.first().is_some_and(|t| self.c.fits(t, error))
    }
    /// May the type stand in brackets?
    fn is_index(&self, t: &T) -> bool {
        t.is_any() || *t == T::Int || self.lift(t).is_unsigned()
    }
    fn index(&mut self, e: &Ep, a: &Ep, i: &Ep, place: Place) -> T {
        let l = e.l;
        let b = self.ex_place(a);
        let mut t = b.deref().clone();
        let it = if t.n() == "pool" { self.ex_place(i) } else { self.ex(i, &T::Nil) };
        let mut shared = self.c.i(a).shared;
        if t.n() == "exposed" {
            shared = true;
            t = t.arg(0).clone();
        }
        for _ in 0..3 {
            shared |= t.n() == "lent" && t.lent_for() == ".shared";
            if matches!(t.n(), "own" | "lent" | "common") && t.arg(0).n() != "pages" {
                t = t.arg(0).deref().clone();
            }
        }
        if shared {
            self.c.i_mut(e).shared = true;
        }
        match t.n() {
            _ if t.is_any() => return T::Any,
            "space" | "Machine" => return t,
            "pool" => {
                let pool = self.behind_guard(a);
                let slot = it.deref();
                if slot.n() != "slot" || slot.arg(0).to_string() != pool {
                    self.err(l, "type-mismatch", format!("{it} in {pool}"));
                }
                return t.arg(0).clone();
            }
            "secret" if t.arg(0).n() == "vec" => {
                let args = [&[t.arg(0).arg(0).clone()], &t.args()[1..]].concat();
                return t.with_args(args);
            }
            "vec" if self.lift(&it).n() == "secret" => {
                self.err(l, "secret-timing", format!("lane {it}"));
                return t.arg(0).clone();
            }
            "group_memory" if i.is_range() => return slice(t.arg(0).clone()),
            "vec" | "group_memory" => {
                if i.is_range() || !self.is_index(&it) {
                    self.err(l, "type-mismatch", format!("lane of {t}"));
                }
                return t.arg(0).clone();
            }
            _ => {}
        }
        let Some(r) = t.element().cloned() else {
            self.err(l, "type-mismatch", format!("index of {t}"));
            return T::Any;
        };
        if !self.is_index(&it) {
            self.err(l, "type-mismatch", format!("index of type {it}"));
        }
        if i.is_range() {
            return slice(r);
        }
        if place == Place::Value {
            self.take(e, &r);
        }
        r
    }
    fn indices(&mut self, a: &Ep, xs: &[Ep], place: Place, l: usize) -> T {
        let mut t = self.ex_place(a).deref().clone();
        for x in xs {
            let it = self.ex(x, &T::Nil);
            if !self.is_index(&it) {
                self.err(l, "type-mismatch", format!("index of type {it}"));
            }
        }
        if t.is_any() {
            return T::Any;
        }
        for _ in 0..3 {
            if matches!(t.n(), "own" | "lent" | "common") {
                t = t.arg(0).deref().clone();
            }
        }
        if t.n() == "tile" {
            return t.arg(0).clone();
        }
        if t.n() != "view" {
            self.err(l, "type-mismatch", format!("several indices of {t}"));
            return T::Any;
        }
        if differ(&t.arg(1).to_string(), &xs.len().to_string()) {
            self.err(l, "type-mismatch", format!("{} indices of {t}", xs.len()));
        }
        if xs.iter().any(|x| x.is_range()) {
            if place == Place::Value {
                self.err(l, "type-mismatch", "a part of a view stands behind a borrow");
            }
            return t;
        }
        t.arg(0).clone()
    }
    /// What the name of a declaration stands for in an expression.
    pub fn entity(&mut self, i: Di) -> T {
        let d = self.c.d(i);
        if d.kind == "fn" {
            return T::Fn(i);
        }
        if d.is_data() || d.kind == "type" {
            return T::Ctor(i);
        }
        if d.kind == "static" && !self.clause {
            self.uses.insert(("touch", d.name));
        }
        let t = match d.kind {
            "const" | "static" => self.c.typ(d.node.the("type"), d.m, &[], None),
            "declare" | "role" => self.c.typ(d.node.the("name_type"), d.m, &[], None),
            _ => return T::Any,
        };
        match t.arg(0).decl() {
            Some(p) if d.kind == "declare" && t.n() == "platform" => T::Platform(p),
            _ => t,
        }
    }
    fn binary(&mut self, e: &Ep, (op, a, b): (Name, &Ep, &Ep), want: &T) -> T {
        let l = e.l;
        if matches!(op, "&&" | "||" | "==>") {
            if op == "==>" && !self.clause {
                self.err(l, "type-mismatch", "==> stands in clauses only");
            }
            for x in [a, b] {
                let t = self.ex(x, &boolean());
                self.expect(&boolean(), &t, l, &format!("{op} "));
            }
            return boolean();
        }
        let compares = matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=");
        let w = if compares || !matches!(want, T::N(..)) { T::Nil } else { want.clone() };
        if matches!(op, "<<" | ">>" | "<<%") {
            let t = self.ex(a, &w);
            if lane(self.lift(&t)).is_float() {
                self.err(l, "type-mismatch", format!("{t} {op}"));
            }
            let tb = self.ex(b, &T::Nil);
            let r = self.lift(&t).clone();
            if !self.clause && (r.n() == "secret" || self.c.has_secret(&tb)) {
                // The result stands at the higher of the levels the operands hold. A level
                // that is a parameter meets no named level: it stands for no level here.
                let (la, lb) = (super::Sem::level_const(&t), super::Sem::level_const(&tb));
                let (pa, pb) = (param_level(&t), param_level(&tb));
                if (pa.is_some() && lb.is_some()) || (pb.is_some() && la.is_some()) || pa.is_some() && pb.is_some() && pa != pb {
                    self.err(l, "flow-forbidden", format!("{t} {op} {tb}: a level by a parameter meets a named level"));
                }
                let joined = match (la, lb) {
                    (Some(x), Some(y)) => self.c.level_join(x, y),
                    (Some(x), _) => Some(x),
                    (_, Some(y)) => Some(y),
                    (None, None) => None,
                };
                if r.n() != "secret" || joined.is_some() {
                    let base = if r.n() == "secret" { r.arg(0).clone() } else { r.clone() };
                    let args = match joined {
                        Some(lv) => vec![base, constant(lv)],
                        None => match [t.clone(), tb.clone()].into_iter().find(|x| x.n() == "secret") {
                            Some(s) => [&[base], &s.args()[1..]].concat(),
                            None => vec![base],
                        },
                    };
                    return self.c.core_t("secret", args);
                }
            }
            return r;
        }
        let (mut ta, mut tb);
        if matches!(a.k, K::Dot(_) | K::Arr(_) | K::Rep(..)) {
            tb = self.ex(b, &w);
            tb = self.lift(&tb).clone();
            ta = self.ex(a, &tb);
        } else {
            ta = self.ex(a, &w);
            ta = self.lift(&ta).clone();
            tb = self.ex(b, if ta.is_literal() || ta.is_any() { &w } else { &ta });
            tb = self.lift(&tb).clone();
            // Literals to the left get the type of the right side, all of them.
            if ta.is_literal() && !tb.is_literal() && !tb.is_any() && matches!(a.k, K::Bin(..)) {
                self.ex(a, &tb);
            }
        }
        let named = |x: &Ep| x.any(&mut |y| matches!(y.k, K::Id(_) | K::Call(..)));
        if compares && !self.clause && ta.is_literal() && tb.is_literal() && !named(a) && !named(b) {
            self.err(l, "type-needed", "a comparison of literals");
        }
        if ta.n() == "secret" && tb.n() != "secret" && self.c.fits(ta.arg(0), &tb) {
            tb = ta.clone();
        } else if tb.n() == "secret" && ta.n() != "secret" && self.c.fits(tb.arg(0), &ta) {
            ta = tb.clone();
        }
        if ta.n() == "secret" && tb.n() == "secret" {
            // The result stands at the higher of the two levels, where a common
            // level above both is declared; two branches have none. A level that is a
            // parameter meets no named level, and two different ones meet nowhere.
            let (la, lb) = (super::Sem::level_const(&ta), super::Sem::level_const(&tb));
            let (pa, pb) = (param_level(&ta), param_level(&tb));
            let mixed = (pa.is_some() && lb.is_some()) || (pb.is_some() && la.is_some()) || pa.is_some() && pb.is_some() && pa != pb;
            if mixed {
                if !self.clause {
                    self.err(l, "flow-forbidden", format!("{ta} {op} {tb}: a level by a parameter meets a named level"));
                }
                if let Some(lv) = la.or(lb) {
                    let joined = self.c.core_t("secret", vec![ta.arg(0).clone(), constant(lv)]);
                    ta = joined.clone();
                    tb = joined;
                }
            } else if let (Some(x), Some(y)) = (la, lb) {
                match self.c.level_join(x, y) {
                    Some(lv) => {
                        let joined = self.c.core_t("secret", vec![ta.arg(0).clone(), constant(lv)]);
                        ta = joined.clone();
                        tb = joined;
                    }
                    None => self.err(l, "type-mismatch", format!("{ta} {op} {tb}: no level stands above both")),
                }
            }
        }
        self.check_operands(l, op, compares, &ta, &tb);
        if compares {
            if self.clause {
                return boolean();
            }
            let mut levels: Vec<Name> = vec![];
            for t in [&ta, &tb] {
                if let Some(lv) = super::Sem::level_const(t) {
                    levels.push(lv);
                }
                levels.extend(self.c.deep_levels(t));
            }
            let (mut joined, mut failed) = (None::<Name>, false);
            for lv in levels {
                joined = match joined {
                    None => Some(lv),
                    Some(c) => self.c.level_join(c, lv),
                };
                if joined.is_none() {
                    failed = true;
                    break;
                }
            }
            let (pa, pb) = (param_level(&ta), param_level(&tb));
            if (pa.is_some() && super::Sem::level_const(&tb).is_some())
                || (pb.is_some() && super::Sem::level_const(&ta).is_some())
                || pa.is_some() && pb.is_some() && pa != pb
            {
                if !self.clause {
                    self.err(l, "flow-forbidden", format!("{ta} {op} {tb}: a level by a parameter meets a named level"));
                }
                let lv = super::Sem::level_const(&ta).or_else(|| super::Sem::level_const(&tb)).unwrap_or(name(".secret"));
                return self.c.core_t("secret", vec![boolean(), constant(lv)]);
            }
            if failed {
                self.err(l, "type-mismatch", format!("{ta} {op} {tb}: no level stands above both"));
                return self.c.core_t("secret", vec![boolean()]);
            }
            if let Some(lv) = joined {
                return self.c.core_t("secret", vec![boolean(), constant(lv)]);
            }
            if let Some(g) = pa.or(pb) {
                return self.c.core_t("secret", vec![boolean(), T::Gen(g)]);
            }
            if self.c.has_secret(&ta) || self.c.has_secret(&tb) {
                return self.c.core_t("secret", vec![boolean()]);
            }
            return boolean();
        }
        if matches!(op, "+?" | "-?" | "*?") {
            self.c.i_mut(e).error = u("Overflow");
        }
        if ta.is_literal() { tb } else { ta }
    }
    /// The clauses of the library hold for each lane (14.2).
    fn of_library(&self) -> bool {
        self.clause && self.c.m(self.m).is_std()
    }
    /// Does the header give `g` as the type of the lanes of a vector?
    fn is_lane(&self, g: &str) -> bool {
        let text = self.d.node.text();
        ["vec", "chunk", "tile"].iter().any(|v| rx(&format!(r"\b{v}\[{g}\b")).is(&text))
    }
    fn check_operands(&mut self, l: usize, op: Name, compares: bool, ta: &T, tb: &T) {
        let compound = matches!(ta, T::Ref(..) | T::Slice(_) | T::Array(..) | T::Tuple(_));
        let mut ok = self.c.fits(ta, tb) || self.c.fits(tb, ta) || self.clause && ta.is_int() && tb.is_int();
        let truth = |t: &T| t.n() == "bool" || t.n() == "secret" && t.arg(0).n() == "bool";
        ok &= !(!compares && (truth(ta) && !matches!(op, "&" | "|" | "^") || compound));
        ok &= !(ta.n() == "mask" && !matches!(op, "&" | "|" | "^" | "==" | "!="));
        ok &= !(ta.n() == "mask" && compares != matches!(op, "==" | "!="));
        if (!compares || self.clause) && ta.is_literal() && ta == tb {
            ok = true;
        }
        if !compares && !matches!(op, "+" | "-" | "*" | "/") {
            let float = |t: &T| {
                let z = if matches!(t.n(), "secret" | "tile") { t.arg(0) } else { t };
                *t == T::Float || lane(z).is_float()
            };
            let open = |t: &T| matches!(t, T::Gen(g) if self.bounds(g).contains(&"floating"));
            ok &= !(float(ta) || open(ta));
        }
        let shown = format!("{ta} {op} {tb}");
        if !ok {
            self.err(l, "type-mismatch", shown.clone());
        }
        let inner = ta.deref().element().unwrap_or(ta).clone();
        if !self.clause && inner.n() == "secret" {
            let z = inner.arg(0);
            if lane(z).is_float() || z.n() == "flushed" {
                self.err(l, "secret-timing", format!("{ta} {op}"));
            }
        }
        if matches!(op, "<" | "<=" | ">" | ">=") {
            let open = ta.decl().map(|d| self.c.d(d)).is_some_and(|d| d.is_data() && !d.has("opaque"));
            if *ta == boolean() || compound || open {
                self.err(l, "type-mismatch", shown.clone());
            }
            if matches!(ta.n(), "vec" | "tile" | "mask") && !self.of_library() {
                self.err(l, "type-mismatch", format!("{ta} {op}: simd.less compares the lanes"));
            }
            if let T::Gen(g) = ta {
                let has = |n: &str| self.bounds(g).contains(&n);
                let numbers = ["number", "integer", "floating"].iter().any(|n| has(n));
                if numbers && !has("scalar") && !self.of_library() && !self.is_lane(g) {
                    self.err(l, "type-mismatch", format!("{g} {op}: a vector is a number too; `+ scalar` excludes it"));
                }
            }
            if ta.n() == "deadline" {
                self.err(l, "type-mismatch", format!("{ta} {op}: a deadline has no order"));
            }
        }
        if self.clause {
            if let (T::Gen(_), true) = (&inner, matches!(op, "==" | "!=")) {
                self.equal_parameter(l, op, &inner);
            }
            return;
        }
        if matches!(op, "==" | "!=") {
            self.check_equality(l, op, ta, &inner, &shown);
        }
        if let (T::Gen(g), false) = (ta, compares) {
            let has = |n: &str| self.bounds(g).contains(&n);
            let computes = ["integer", "floating", "word", "unsigned", "signed"].iter().any(|n| has(n));
            if (has("number") || has("scalar")) && !computes {
                self.err(l, "type-mismatch", format!("{g}: number has no {op}"));
            }
        }
    }
    /// A parameter has `==` by its bounds; in a clause `same_bits` serves all others.
    fn equal_parameter(&mut self, l: usize, op: Name, inner: &T) {
        const EQUAL: [&str; 9] =
            ["readable", "scalar", "number", "integer", "floating", "word", "register_word", "atomic_word", "wire"];
        if let T::Gen(g) = inner {
            let bounds = self.bounds(g);
            if !bounds.is_empty() && !bounds.iter().any(|b| EQUAL.contains(&b.split('[').next().unwrap())) {
                let text = format!("{g}: {} has no {op}", bounds.join(" & "));
                self.err(l, "type-mismatch", text);
            }
        }
    }
    fn check_equality(&mut self, l: usize, op: Name, ta: &T, inner: &T, shown: &str) {
        self.equal_parameter(l, op, inner);
        if self.c.incomparable(inner) {
            self.err(l, "type-mismatch", format!("{shown}: not readable"));
        }
        if self.c.movable_only(ta) {
            self.err(l, "type-mismatch", format!("{shown}, no plain type"));
        }
    }
    /// The index of a quantifier stands as a whole subscript, or in a form that orders neighbours.
    fn index_rule(&mut self, ns: &[Name], src: &Ep, body: &Ep) {
        let K::Rng(_, from, to) = &src.k else { return };
        let hi = self.c.value_of(Some(self.m), Self::txt(to));
        if self.gs.contains(&hi) && self.bounds(hi).first().is_some_and(|b| is_int(b)) {
            return;
        }
        if from.is_lit() && hi.parse::<u64>().is_ok_and(|n| n <= 64) {
            return;
        }
        let rule = IndexRule { ns };
        let mut body = match &body.k {
            K::Bin("==>", a, b) if rule.guard(a) => b,
            _ => body,
        };
        // A property inside: what the outer index does there counts.
        while let K::Quant(_, _, _, inner) = &body.k {
            body = match &inner.k {
                K::Bin("==>", _, b) => b,
                _ => inner,
            };
        }
        if !rule.whole(body) && !rule.heap(body) && !rule.beside(body) {
            self.err(body.l, "clause-form", "index used outside a whole subscript");
        }
    }
}

struct IndexRule<'n> {
    ns: &'n [Name],
}

impl IndexRule<'_> {
    fn is_index(&self, x: &E) -> bool {
        matches!(x.k, K::Id(n) if self.ns.contains(&n))
    }
    fn has(&self, x: &Ep) -> bool {
        x.any(&mut |y| self.is_index(y))
    }
    /// A comparison of the index with a bound, or several.
    fn guard(&self, x: &Ep) -> bool {
        let K::Bin(o, p, q) = &x.k else { return false };
        if matches!(*o, "&&" | "||") {
            return self.guard(p) && self.guard(q);
        }
        let (ip, iq) = (self.is_index(p) || self.above(p), self.is_index(q) || self.above(q));
        if ip && iq {
            return matches!(*o, "<=" | "==");
        }
        (ip || iq) && !self.has(if ip { q } else { p })
    }
    /// `(i - 1) / 2`
    fn above(&self, x: &Ep) -> bool {
        let is = |x: &Ep, n: &str| matches!(x.k, K::Lit("INT", t) if t == n);
        let K::Bin("/", a, two) = &x.k else { return false };
        matches!(&a.k, K::Bin("-", i, one) if is(two, "2") && self.is_index(i) && is(one, "1"))
    }
    fn heap(&self, x: &Ep) -> bool {
        let K::Bin("<=" | ">=", a, b) = &x.k else { return false };
        let (K::Idx(_, i), K::Idx(_, j)) = (&a.k, &b.k) else { return false };
        self.above(i) && j.id().is_some() || self.above(j) && i.id().is_some()
    }
    /// Only comparisons, each of an element with the index plus a number.
    fn beside(&self, x: &Ep) -> bool {
        let K::Bin(o, a, b) = &x.k else { return false };
        if matches!(*o, "&&" | "||" | "==>") {
            return self.beside(a) && self.beside(b);
        }
        if !matches!(*o, "<" | "<=" | "==" | ">=" | ">") {
            return false;
        }
        let bare = |y: &Ep| self.has(y) && !self.whole(y);
        if bare(a) && bare(b) || bare(a) && !self.has(b) || bare(b) && !self.has(a) {
            return false;
        }
        self.side(a) && self.side(b)
    }
    fn side(&self, y: &Ep) -> bool {
        if let K::Bin(o @ ("+" | "-"), a, b) = &y.k {
            if !self.has(b) {
                return self.side(a);
            }
            return *o == "+" && self.side(b) && !self.has(a);
        }
        matches!(y.k, K::Id(_) | K::Lit(..)) || matches!(y.k, K::Idx(..) | K::Fld(..)) && self.whole(y) || !self.has(y)
    }
    /// An element that the index names, which names another one: `a[b[i]]`.
    fn read(&self, x: &Ep) -> bool {
        match &x.k {
            K::Idx(..) => self.whole(x),
            K::Fld(a, _) | K::As(a, _) => self.read(a),
            _ => false,
        }
    }
    /// The index stands only as a whole subscript.
    fn whole(&self, x: &Ep) -> bool {
        match &x.k {
            K::Quant(..) => false,
            K::Id(n) => !self.ns.contains(n),
            K::Idx(a, i) => self.whole(a) && (i.id().is_some() || !self.has(i) || self.read(i)),
            _ => x.parts().into_iter().all(|y| self.whole(y)),
        }
    }
}

pub fn show_use(u: super::Use) -> String {
    // A resolved name reads as the dotted name it resolves: module, then declaration.
    format!("{} {}", u.0, u.1.replace('#', ".")).trim_end().to_string()
}

/// The parameter that a level of `t` stands by, where `secret[T, l]` names none.
fn param_level(t: &T) -> Option<Name> {
    if t.n() != "secret" {
        return None;
    }
    match t.args().get(1) {
        Some(T::Gen(g)) => Some(*g),
        _ => None,
    }
}

/// Two counts that are both numbers and not the same.
fn differ(a: &str, b: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
    digits(a) && digits(b) && a != b
}

/// The range of the elements of an array or slice.
pub fn inner_range(t: &T) -> Option<String> {
    let mut e = t.element()?;
    while let Some(x) = e.element() {
        e = x;
    }
    e.extra().and_then(|x| x.range.as_ref()).map(|r| r.0.text())
}
fn wanted_element(want: &T) -> T {
    match want {
        T::Array(_, t) | T::Slice(t) => (**t).clone(),
        _ => T::Nil,
    }
}

/// Whether a literal is a value of the float type `t`: a whole number exactly, a fraction after rounding a finite one.
fn float_holds(t: &T, kind: Name, text: &str) -> bool {
    let t = if t.n() == "flushed" { t.arg(0).clone() } else { t.clone() };
    let (digits, most) = match t.n() {
        "f64" => (53, f64::MAX),
        "f32" => (24, f32::MAX as f64),
        "f16" => (11, 65504.0),
        "bf16" => (8, 255.0 * 2f64.powi(120)),
        _ => return true,
    };
    let half = most / (2f64.powi(digits) - 1.0) / 2.0;
    match kind {
        "INT" => super::typ::number_literal(text).is_none_or(|n| {
            let odd = if n == 0 { 0 } else { n >> n.trailing_zeros() };
            odd < 1 << digits && (n as f64) <= most
        }),
        // Half a step above the largest number is rounded away from it; 53 digits show this but for `f64` itself.
        "FLOAT" => text.replace('_', "").parse::<f64>().is_ok_and(|x| x.is_finite() && (digits == 53 || x < most + half)),
        _ => true,
    }
}
