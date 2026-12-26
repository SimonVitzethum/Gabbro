//! A function written where it is used: `sort.by::[|a, b| a.count > b.count](xs)`. It becomes a private function of the
//! module, whose last parameters are the names around it that it reads.
use super::call::Call;
use super::fun::Fun;
use super::ty::*;
use super::{Decl, Sem, Sig};
use crate::base::ast::{made, K};
use crate::base::name::{name, Name};
use crate::base::tree::{Node, Np, X};
use std::sync::Arc;

/// The tokens of a node in their order.
fn tokens(n: &Np, all: &mut Vec<(Name, Name)>) {
    for x in &n.c {
        match x {
            X::T(t) => all.push((t.t, t.s)),
            X::N(n) => tokens(n, all),
        }
    }
}

/// The names in it that no dot stands before.
pub fn free_names(n: &Np) -> Vec<Name> {
    let mut all = vec![];
    tokens(n, &mut all);
    let free = (0..all.len()).filter(|i| all[*i].0 == "IDENT" && (*i == 0 || all[*i - 1].0 != "."));
    let mut names: Vec<Name> = free.map(|i| all[i].1).collect();
    names.sort_unstable();
    names.dedup();
    names
}

/// The tree with `new` in the place of its expressions.
fn graft(n: &Np, new: &Np) -> Np {
    let put = |x: &X| match x {
        X::N(e) if e.n == "expr" => X::N(new.clone()),
        X::N(e) => X::N(graft(e, new)),
        x => x.clone(),
    };
    Arc::new(Node { n: n.n, c: n.c.iter().map(put).collect(), l: new.l, mutable: false, steps: 0 })
}

impl Sem {
    /// The name under which the literal is known until the call gives it its types.
    pub fn literal(&mut self, x: &Np) -> T {
        let key = Arc::as_ptr(x) as usize;
        let next = self.literals.len();
        let line = self.at.1 + x.l;
        let made = || (name(&format!("literal_{line}_{next}")), x.clone());
        T::Const(self.literals.entry(key).or_insert_with(made).0)
    }
    fn literal_named(&self, n: Name) -> Option<Np> {
        self.literals.values().find(|x| x.0 == n).map(|x| x.1.clone())
    }
}

impl Fun<'_> {
    /// Gives each literal of the call its types and checks it like any other function.
    pub fn make_literals(&mut self, c: &mut Call) {
        self.results_given(c);
        for (g, bounds) in &c.d.clone().gens {
            let Some(T::Const(n)) = c.b.get(g).cloned() else { continue };
            let Some(x) = self.c.literal_named(n) else { continue };
            if self.c.m(self.m).d.contains_key(n) {
                continue;
            }
            let later = bounds.contains(&"later");
            let sig = self.literal_signature(c, bounds);
            let fails = later && !self.c.signature(c.f).error.is_nil();
            self.make_literal(n, &x, sig, (later, fails), c.e.l);
        }
    }
    /// A type that only the result of a function gives: `B` of `F: Turn[A, B]`.
    fn results_given(&mut self, c: &mut Call) {
        for (g, bounds) in &c.d.clone().gens {
            let Some(T::Const(n)) = c.b.get(g).cloned() else { continue };
            for x in bounds {
                let head = x.split('[').next().unwrap();
                let Some(q) = self.c.find_d(c.d.m, head).filter(|q| self.c.is_function_type(*q)) else { continue };
                let names: Vec<Name> = crate::base::rx::rx(r"[\w.]+").all(x)[1..].iter().map(|y| name(y.g(0))).collect();
                let t = n_of(self.c.d(q).name, names.iter().map(|y| T::Gen(y)).collect(), Some(q));
                let (own, f) = (self.c.bound_of(&t), self.c.function_of(q));
                let result = self.c.signature(f).result.clone();
                let result = self.c.subst(&result, &own);
                if let Some(z) = self.c.find_kind(self.m, n, "fn") {
                    let given = self.c.signature(z).result.clone();
                    self.c.unify(&result, &given, &mut c.b);
                } else if let Some(x) = self.c.literal_named(n) {
                    let params: Vec<T> = self.c.signature(f).params.iter().map(|p| p.1.clone()).collect();
                    let params = params.iter().map(|p| self.c.subst(&self.c.subst(p, &own), &c.b)).collect();
                    let t = self.literal_result(&x, params);
                    self.c.unify(&result, &t, &mut c.b);
                }
                for y in names.iter().filter(|y| result.mentions(y)) {
                    c.b.entry(y).or_insert(T::Any);
                }
            }
        }
    }
    /// The type of the expression that a literal consists of, with these types of its parameters.
    fn literal_result(&mut self, x: &Np, params: Vec<T>) -> T {
        let Some(body) = x.one("expr") else { return T::Any };
        let (moved, uses, errors) = (self.moved.clone(), self.uses.clone(), self.c.errs.len());
        self.vars.push(vec![]);
        for (n, t) in x.names().into_iter().zip(params) {
            if self.get(n).is_none() {
                self.declare(n, t, super::fun::Change::No, x.l);
            }
        }
        let t = self.ex(&crate::base::ast::expr(body), &T::Nil);
        self.vars.pop();
        self.c.errs.truncate(errors);
        (self.moved, self.uses) = (moved, uses);
        if t.is_literal() { T::Any } else { t }
    }
    /// What the operation gives to the function and wants from it.
    fn literal_signature(&mut self, c: &Call, bounds: &[Name]) -> Option<Sig> {
        for x in bounds {
            let head = x.split('[').next().unwrap();
            let Some(q) = self.c.find_d(c.d.m, head).filter(|q| self.c.is_function_type(*q)) else { continue };
            let words = crate::base::rx::rx(r"[\w.]+").all(x);
            let args = words[1..].iter().map(|y| {
                let y = name(y.g(0));
                c.b.get(y).cloned().unwrap_or(T::Gen(y))
            });
            let t = n_of(self.c.d(q).name, args.collect(), Some(q));
            let f = self.c.function_of(q);
            let (s, b) = (self.c.signature(f), self.c.bound_of(&t));
            return Some(Sig {
                params: s.params.iter().map(|p| (p.0, self.c.subst(&p.1, &b))).collect(),
                result: self.c.subst(&s.result, &b),
                error: self.c.subst(&s.error, &b),
            });
        }
        let of = |g: &str| c.b.get(g).cloned().unwrap_or(T::Any);
        let given = |t: T, result: T| Some(Sig { params: vec![("", t)].into(), result, error: T::Nil });
        match (c.d.owner, c.d.name) {
            (_, "allocate_with") => given(usize_(), of("T")),
            (_, "lock_when") => given(borrow("", of("T")), boolean()),
            (Some("published" | "cursor"), _) => given(borrow("", of("T")), borrow("", T::Any)),
            (_, "switch" | "finish") => {
                let run = self.c.core_t("execution", vec![]);
                let old = if c.d.name == "finish" { self.c.core_t("ended", vec![]) } else { self.c.core_t("own", vec![run]) };
                let mut params = vec![("", old)];
                if matches!(self.c.mod_name(&c.d), "gabbro.cpu") {
                    params.push(("", borrow("mut", self.c.mod_t("gabbro.cpu", "quiet", vec![]))));
                }
                Some(Sig { params, result: unit(), error: T::Nil })
            }
            _ => None,
        }
    }
    pub(crate) fn make_literal(&mut self, n: Name, x: &Np, sig: Option<Sig>, (later, fails): (bool, bool), l: usize) {
        let names = x.names();
        let sig = sig.unwrap_or(Sig { params: names.iter().map(|n| (*n, T::Any)).collect(), result: unit(), error: T::Nil });
        if names.len() != sig.params.len() {
            self.err(l, "contract-mismatch", format!("a function of {} values, wanted one of {}", names.len(), sig.params.len()));
        }
        let mut params: Vec<(Name, T)> = names.iter().copied().zip(sig.params.iter().map(|p| p.1.clone())).collect();
        let body = x.one("block").or_else(|| x.one("expr")).unwrap();
        let mut captured = vec![];
        for v in free_names(body) {
            let Some(var) = self.get(v).cloned().filter(|_| !names.contains(&v)) else { continue };
            let e = made(l, K::Id(v));
            self.c.i_mut(&e).ty = var.t.clone();
            let t = match &var.t {
                T::Ref(_, t) if !later => T::Ref("", t.clone()),
                t if !later && self.c.movable_only(t) => borrow("", t.clone()),
                t => t.clone(),
            };
            if later && self.c.borrows(&t) {
                self.err(l, "borrow-escapes", format!("{v} is borrowed by a function that runs when the lender may be gone"));
            } else if fails && self.c.movable_only(&t) {
                self.err(l, "type-mismatch", format!("{v} has no copy and is lost if the call fails"));
                self.take(&e, &t);
            } else if later {
                self.take(&e, &t);
            }
            params.push((v, t));
            captured.push(e);
        }
        let block = if body.n == "block" { body.clone() } else {
            let nothing = sig.result.is_unit() || sig.result.is_never() || sig.result.is_nil();
            let text = if nothing { "fn f() { 0; }" } else { "fn f() { return 0; }" };
            let shape = self.c.reader.read(text).unwrap();
            let mut found = None;
            shape.visit(&mut |z| {
                if z.n == "block" && found.is_none() {
                    found = Some(Arc::new(Node { n: z.n, c: z.c.clone(), l: z.l, mutable: false, steps: 0 }));
                }
            });
            graft(&found.unwrap(), body)
        };
        let mut d: Decl = self.c.blank_decl("fn", self.m, n, x);
        (d.gens, d.body) = (self.d.gens.clone(), Some(block));
        let i = self.c.add_decl(d);
        self.c.k(i).sig = Some(Arc::new(Sig { params: params.into(), result: sig.result, error: sig.error }));
        self.c.captured.insert(i, (Arc::new(captured), later));
        let module = &mut self.c.mods[self.m.0 as usize];
        module.d.insert(n, i);
        module.order.push(n);
        self.c.effects(i);
    }
}
