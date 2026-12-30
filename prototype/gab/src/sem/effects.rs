//! A set of effects with a name, `type Net = uses wait event, ask host.system;`: `of Net` stands for its items.
use crate::base::name::Name;
use crate::base::gram::Tok;
use crate::base::tree::{Node, Np, X};
use std::collections::BTreeMap;
use std::sync::Arc;

type Sets = BTreeMap<Name, Vec<X>>;

fn collect(x: &Np, sets: &mut Sets) {
    if x.n == "type_item" && x.has("uses") {
        sets.insert(x.names()[0], x.c.iter().filter(|c| c.is_node("use")).cloned().collect());
    }
    if matches!(x.n, "item" | "declaration" | "when_item") {
        x.c.iter().filter_map(X::node).for_each(|c| collect(c, sets));
    }
}

/// The declarations of a module, those under a `when` too.
fn declarations<'a>(x: &'a Np, all: &mut Vec<&'a Np>) {
    for n in x.c.iter().filter_map(X::node) {
        match n.n {
            "declaration" => all.push(n),
            "item" | "when_item" => declarations(n, all),
            _ => {}
        }
    }
}

/// The items of a list of uses, names of sets replaced.
fn items(c: &[X], sets: &Sets) -> Vec<X> {
    let of = |x: &X| x.node().filter(|n| n.n == "use" && n.c[0].is(&["IDENT"]) && n.c[0].s() == "of").and_then(|n| sets.get(&*n.c.get(1)?.node()?.text()));
    c.iter().flat_map(|x| of(x).cloned().unwrap_or_else(|| vec![x.clone()])).collect()
}

fn replaced(x: &Np, sets: &Sets) -> Option<Np> {
    if x.n == "declaration" && x.c.iter().filter_map(X::node).any(|c| c.n == "type_item" && c.has("uses")) {
        return None;
    }
    let inner = |c: &X| match c {
        X::N(n) => replaced(n, sets).map(X::N),
        t => Some(t.clone()),
    };
    let c: Vec<X> = if x.n == "clauses" { items(&x.c, sets) } else if x.n == "block" { return Some(x.clone()) } else { x.c.iter().filter_map(inner).collect() };
    Some(Arc::new(Node { n: x.n, c, l: x.l, mutable: x.mutable, steps: x.steps }))
}

/// The sets that other modules of the program may name, `storage.Disk`, by the module and the name.
pub type Shared = BTreeMap<(Name, bool), Sets>;

/// What a module shows again with `pub use`: the module, the name there, the module it is from, its name.
pub type Again = Vec<((Name, bool), Name, String, String)>;

/// Adds those of a module.
pub fn share(file: Name, module: Name, std: bool, tree: &Np, all: &mut Shared, again: &mut Again) {
    let (mut sets, mut private) = (Sets::new(), vec![]);
    let mut all_of = vec![];
    declarations(tree, &mut all_of);
    for &x in &all_of {
        let inner = x.c.iter().filter_map(X::node).last();
        if x.pub_vis() > 0 {
            collect(x, &mut sets);
            for y in inner.filter(|i| i.n == "use_item").into_iter().flat_map(|i| i.all(&["used"])) {
                let path = y.c[0].text();
                let Some(name) = path.rsplit_once('.').map(|p| crate::base::name::name(p.1)) else { continue };
                let path = crate::crates::meant(file, &path);
                let Some((from, last)) = path.rsplit_once('.') else { continue };
                let name = y.c.get(2).map_or(name, X::s);
                again.push(((module, std), name, from.into(), last.into()));
            }
        } else if let Some(i) = inner {
            private.extend(i.names().first().copied());
        }
    }
    if !sets.is_empty() {
        let mut own = Sets::new();
        tree.c.iter().filter_map(X::node).for_each(|x| collect(x, &mut own));
        for _ in 0..own.len() {
            sets = sets.iter().map(|(n, c)| (*n, items(c, &own))).collect();
        }
        // Outside, `of M` stands for what only the module can name: the whole
        // module, so a marker never stands for every module of the same last part.
        let hides = |x: &X| {
            let head = x.node().and_then(|n| n.c.get(1)?.node().map(|p| p.text())).unwrap_or_default();
            private.iter().any(|p| **p == *head.split(['.', '[']).next().unwrap_or(""))
        };
        for c in sets.values_mut() {
            c.iter_mut().for_each(|x| *x = asked(x, file, module, &all_of));
            let Some(l) = c.iter().find(|x| hides(x)).and_then(X::node).map(|n| n.l) else { continue };
            let word = |s: Name| X::T(Tok { t: "IDENT", s, l });
            let node = |n: Name, c: Vec<X>| X::N(Arc::new(Node { n, c, l, mutable: false, steps: 0 }));
            c.retain(|x| !hides(x));
            c.push(node("use", vec![word("of"), node("use_place", vec![word(module)])]));
        }
        all.entry((module, std)).or_default().extend(sets);
    }
}

/// `ask` and `send` of a set for other modules: the declaration by its whole path, for what the module of the set calls
/// `calls` may be nothing or something else where the set is named.
fn asked(x: &X, file: Name, module: Name, all_of: &[&Np]) -> X {
    let Some(n) = x.node().filter(|n| n.n == "use" && n.c.len() == 2 && matches!(n.c[0].s(), s if *s == *"ask" || *s == *"send")) else { return x.clone() };
    let Some(place) = n.c[1].node().map(|p| p.text()).filter(|p| !p.contains('[')) else { return x.clone() };
    let whole = match place.split_once('.') {
        Some((head, rest)) => all_of.iter().flat_map(|d| d.c.iter().filter_map(X::node)).filter(|i| i.n == "use_item").flat_map(|i| i.all(&["used"]))
            .map(|u| crate::crates::meant(file, &u.text())).find(|u| u.rsplit('.').next() == Some(head)).map(|u| format!("{u}.{rest}")),
        None => all_of.iter().any(|d| d.c.iter().filter_map(X::node).last().is_some_and(|i| i.names().first().is_some_and(|m| **m == *place))).then(|| format!("{module}.{place}")),
    };
    let Some(whole) = whole else { return x.clone() };
    let word = X::T(Tok { t: "IDENT", s: crate::base::name::name(&whole), l: n.l });
    let place = X::N(Arc::new(Node { n: "use_place", c: vec![word], l: n.l, mutable: false, steps: 0 }));
    X::N(Arc::new(Node { n: "use", c: vec![n.c[0].clone(), place], l: n.l, mutable: n.mutable, steps: n.steps }))
}

/// Replaces the sets of other modules in those that contain them.
pub fn close(all: &mut Shared, again: &Again) {
    for _ in again {
        for (module, name, from, last) in again {
            let of = all.iter().find(|((m, _), _)| **m == **from).and_then(|(_, s)| s.get(last.as_str()).cloned());
            if let Some(c) = of {
                all.entry(*module).or_default().entry(*name).or_insert(c);
            }
        }
    }
    for _ in 0..all.len() {
        let mut names = Sets::new();
        for ((m, _), of) in all.iter() {
            let last = m.rsplit('.').next().unwrap();
            names.extend(of.iter().map(|(n, c)| (crate::base::name::name(&format!("{last}.{n}")), c.clone())));
        }
        for of in all.values_mut() {
            of.values_mut().for_each(|c| *c = items(c, &names));
        }
    }
}

/// A module of a hosted system stands for the interface that it fills.
fn filled(path: String) -> String {
    let part = path.strip_prefix("std.").and_then(|p| p.split('.').next()).unwrap_or("");
    if matches!(part, "files" | "sockets" | "ready" | "pipes" | "programs") { path.replacen("std.", "std.linux.", 1) } else { path }
}

/// The text of a module without its sets, whose items stand where the names stood.
pub fn named(file: Name, tree: &Np, std: bool, shared: &Shared) -> Np {
    let mut sets = Sets::new();
    let mut all_of = vec![];
    declarations(tree, &mut all_of);
    let uses = all_of.iter().flat_map(|d| d.c.iter().filter_map(X::node)).filter(|x| x.n == "use_item");
    let used: Vec<String> = uses.flat_map(|x| x.all(&["used"]).map(|u| filled(crate::crates::meant(file, &u.text()))).collect::<Vec<_>>()).collect();
    for ((m, s), of) in shared {
        // `use a.b;` and `use a.b.Name;` both bring the name `b`.
        let near = used.iter().any(|u| u == &**m || u.rsplit_once('.').is_some_and(|x| x.0 == &**m));
        if near && (*s == std || *s && m.starts_with("std.")) {
            let last = m.rsplit('.').next().unwrap();
            sets.extend(of.iter().map(|(n, c)| (crate::base::name::name(&format!("{last}.{n}")), c.clone())));
        }
    }
    tree.c.iter().filter_map(X::node).for_each(|x| collect(x, &mut sets));
    if sets.is_empty() {
        return tree.clone();
    }
    // One set may contain another; what still stands after so many rounds names itself.
    for _ in 0..sets.len() {
        sets = sets.iter().map(|(n, c)| (*n, items(c, &sets))).collect();
    }
    replaced(tree, &sets).expect("a module")
}
