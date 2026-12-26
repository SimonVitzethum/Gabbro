//! What a function needs of the hardware, and what the platforms have.
use super::super::Func;
use super::decl::interface_of;
use super::Cx;
use crate::base::ast::{Body, Ep, Sk, K, S};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::ty::{Di, T};
use crate::sem::{Decl, Sem};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Abilities = BTreeSet<Name>;

fn words(t: &str) -> Abilities {
    rx(r"\.\w+").all(t).iter().map(|c| name(c.g(0))).collect()
}

/// The abilities after `needs` in the header.
fn stated(d: &Decl) -> Abilities {
    d.clauses.iter().filter(|c| c.0 == "needs").flat_map(|c| words(&c.1.text())).collect()
}

fn platforms(s: &Sem) -> BTreeMap<Name, Abilities> {
    let mut all = BTreeMap::new();
    for i in s.all_mods().flat_map(|m| s.m(m).all()) {
        let d = s.d(i);
        let t = d.text();
        if d.kind == "declare" && t.contains(":platform(") {
            all.insert(d.name, rx(r"has:\[([^\]]*)\]").cap(&t).map_or(Abilities::new(), |c| words(c.g(1))));
        }
    }
    all
}

/// The number of operations on atomics that were looked at.
pub fn check(x: &mut Cx) -> usize {
    let platforms = platforms(x.s);
    let mut n = 0;
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let mut walk = Needs { s: x.s, seen: BTreeSet::new(), atomics: 0 };
        let asked = walk.of(f.i);
        n += walk.atomics;
        let text = &x.s.m(f.d.m).text;
        let mut granted = stated(&f.d);
        rx(r"(?m)^needs ([^;]*);").all(text).iter().for_each(|c| granted.extend(words(c.g(1))));
        let missing: Vec<Name> = asked.difference(&granted).copied().collect();
        if !missing.is_empty() && !granted.is_empty() {
            x.r.refuse_whole(&f.d, "contract-missing", format!("it needs {}", missing.join(" ")));
        }
        if f.d.on.is_some() {
            runs_on(x, &f, &asked.union(&granted).copied().collect(), &platforms);
        }
    }
    n
}

/// An entry runs on every platform that its program may be built for.
fn runs_on(x: &mut Cx, f: &Func, asked: &Abilities, platforms: &BTreeMap<Name, Abilities>) {
    let declared = x.s.m(f.d.m).all().into_iter().map(|i| x.s.d(i)).filter(|d| d.kind == "declare");
    let interfaces: Vec<Name> = declared.filter_map(|d| interface_of(&d)).collect();
    for i in x.s.impls.clone().iter().filter(|i| interfaces.contains(&i.interface)) {
        let Some(has) = platforms.get(i.target) else { continue };
        let missing: Vec<Name> = asked.difference(has).copied().collect();
        if !missing.is_empty() {
            x.r.refuse_whole(&f.d, "capability-missing", format!("on {}: {}", i.target, missing.join(" ")));
        }
    }
}

struct Needs<'a> {
    s: &'a Sem,
    seen: BTreeSet<Di>,
    atomics: usize,
}

impl Needs<'_> {
    /// Abilities that the body asks for and that no condition around the call grants.
    fn of(&mut self, i: Di) -> Abilities {
        let mut all = Abilities::new();
        if self.seen.insert(i) {
            if let Some(b) = self.s.known(i).body.clone() {
                self.body(&b, &Abilities::new(), &mut all);
            }
        }
        all
    }
    fn body(&mut self, b: &Body, has: &Abilities, all: &mut Abilities) {
        b.iter().for_each(|s| self.statement(s, has, all));
    }
    fn statement(&mut self, s: &Arc<S>, has: &Abilities, all: &mut Abilities) {
        for e in s.exprs() {
            self.expression(e, has, all);
        }
        if let Sk::If { c, a, e, .. } = &s.k {
            self.body(a, &has.union(&granted_by(c)).copied().collect(), all);
            return e.iter().for_each(|e| self.body(e, has, all));
        }
        s.bodies().into_iter().for_each(|b| self.body(b, has, all));
    }
    fn expression(&mut self, e: &Ep, has: &Abilities, all: &mut Abilities) {
        let info = self.s.i(e);
        if let Some(g) = info.func {
            let d = self.s.d(g);
            let mut needs = stated(&d);
            if d.body.is_some() && needs.is_empty() {
                needs.extend(self.of(g));
            }
            let on = info.receiver.as_ref().map(|r| self.s.i(r).ty.deref().clone());
            if let Some(t) = on.filter(|t| d.owner == Some("atomic") && t.n() == "atomic") {
                needs.extend(atomic_needs(d.name, t.arg(0)));
                self.atomics += 1;
            }
            all.extend(needs.difference(has));
        }
        e.parts().into_iter().for_each(|x| self.expression(x, has, all));
    }
}

/// `has(.ability)` in a condition.
fn granted_by(c: &Ep) -> Abilities {
    let mut all = Abilities::new();
    c.visit(&mut |e| {
        if let Some((_, args)) = e.call().filter(|c| c.0.id() == Some("has")) {
            for (_, a) in args {
                if let K::Dot(n) = a.k {
                    all.insert(name(&format!(".{n}")));
                }
            }
        }
    });
    all
}

/// The table of section 11.3: operation and contents: the abilities it needs.
pub fn atomic_needs(op: Name, t: &T) -> Abilities {
    let weak = op.ends_with("_weak");
    let op = op.strip_suffix("_weak").unwrap_or(op);
    let float = matches!(t.n(), "f16" | "f32" | "f64");
    let small = matches!(t.n(), "u8" | "i8" | "bool" | "u16" | "i16");
    let exchange = op == "compare_exchange";
    let least = matches!(op, "fetch_min" | "fetch_max" | "min" | "max");
    let changes = op.starts_with("fetch_") || matches!(op, "swap" | "add" | "sub" | "and" | "or" | "xor" | "min" | "max");
    let rules = [
        (matches!(t, T::Array("2", _)), ".atomic_double"),
        (exchange && !weak, ".atomic_exchange"),
        (matches!(op, "fetch_and" | "fetch_or" | "fetch_xor"), ".atomic_bits"),
        (least && !float, ".atomic_min"),
        ((least || matches!(op, "fetch_add" | "fetch_sub" | "add" | "sub")) && float, ".atomic_float"),
        (small && (exchange || changes), ".atomic_small"),
    ];
    rules.into_iter().filter(|r| r.0).map(|r| r.1).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sem::ty::{array, u};

    #[test]
    fn table_of_atomics() {
        let double = array("2", u("u64"));
        let rows = [
            ("load", u("u8"), ""),
            ("store", u("bool"), ""),
            ("fetch_add", u("u32"), ""),
            ("fetch_sub", u("u64"), ""),
            ("swap", u("u32"), ""),
            ("set_bit", u("u32"), ""),
            ("or", u("u32"), ""),
            ("fetch_or", u("u32"), ".atomic_bits"),
            ("min", u("i64"), ".atomic_min"),
            ("fetch_max", u("f32"), ".atomic_float"),
            ("compare_exchange", u("u32"), ".atomic_exchange"),
            ("compare_exchange_weak", u("u64"), ""),
            ("compare_exchange", u("u8"), ".atomic_exchange .atomic_small"),
            ("add", u("u16"), ".atomic_small"),
            ("add", u("f32"), ".atomic_float"),
            ("load", double.clone(), ".atomic_double"),
            ("compare_exchange", double, ".atomic_double .atomic_exchange"),
        ];
        for (op, t, want) in rows {
            assert_eq!(atomic_needs(op, &t), words(want), "{op} {t}");
        }
    }
}
