//! Which functions stand on the stack beside themselves: the graph of calls with what each instance of a generic
//! function calls, what an implementation puts in the place of a method of an interface, what may stand for a function
//! type, and what a `for` calls in each pass. From it: recursions, the number that ends each of them, and its limit.
use super::{Cx, Func};
use crate::base::ast::{self, expr, made, Body, Ep, Sk, K};
use crate::base::name::Name;
use crate::sem::ty::{Bound, Di, Mi, T};
use crate::sem::typ::{literal_value, number_literal};
use crate::sem::Sem;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// How one function comes to another.
#[derive(Clone)]
pub enum By {
    /// The arguments of this call.
    Call(Ep),
    /// The function stands for a function type or for a method of an interface, with the same arguments.
    Stands,
    /// It was handed over as the argument of a generic function, or `for` calls it.
    Hidden(usize),
}

pub struct Ways {
    /// The edges between functions of one circle.
    pub round: BTreeMap<Di, Vec<(Di, By)>>,
    circle: BTreeMap<Di, usize>,
    /// The functions that a function calls, over all its instances.
    pub to: BTreeMap<Di, BTreeSet<Di>>,
    /// A generic function whose instances have no end.
    pub endless: Option<Di>,
}

/// More instances than any program has, and a longer text than the types of any of them make.
const INSTANCES: usize = 100_000;
const LONGEST: usize = 4096;

pub struct Graph {
    nodes: Vec<(Di, Bound)>,
    to: Vec<Vec<(usize, By)>>,
    index: HashMap<(Di, String), usize>,
    endless: Option<Di>,
}

fn key(b: &Bound) -> String {
    b.iter().map(|(k, t)| format!("{k}={t};")).collect()
}

/// The functions that became a value of each function type, by module and name of the type.
pub type Values = BTreeMap<(u32, String), BTreeSet<Di>>;

pub fn values(s: &Sem) -> Values {
    let mut all = Values::new();
    for (ft, f, ..) in &s.values {
        let d = s.d(*ft);
        all.entry((d.m.0, d.name.to_string())).or_default().insert(*f);
    }
    all
}

/// What a call of a method of an interface runs, for a value of the type `of`.
pub fn runs(s: &Sem, method: Di, of: Option<&T>) -> Vec<Di> {
    let d = s.d(method);
    let Some(interface) = d.interface else { return vec![method] };
    let named = of.map(|t| t.deref()).filter(|t| !matches!(t, T::Dyn(_) | T::Gen(_) | T::Any | T::Nil) && t.n() != "Self");
    if let Some(t) = named {
        let own = s.method_at(s.owner_key(t), d.name).filter(|h| s.d(*h).implements == Some(interface));
        return vec![own.unwrap_or(method)];
    }
    let stands = |h: &Di| s.d(*h).implements == Some(interface) && s.d(*h).name == d.name && s.d(*h).kind == "fn";
    let mut all: Vec<Di> = (0..s.decls.len() as u32).map(Di).filter(stands).collect();
    all.extend(d.body.is_some().then_some(method));
    all
}

/// The function that the argument of a generic parameter names.
fn given(s: &Sem, t: &T, m: Mi) -> Option<Di> {
    let d = match t {
        T::Fn(d) => *d,
        T::Const(n) => *s.m(m).d.get(n)?,
        _ => return None,
    };
    (s.d(d).kind == "fn" && s.d(d).node.n != "type_item").then_some(d)
}

/// The expressions of a body that become code: those of its clauses do not.
pub fn each_run(body: &Body, f: &mut dyn FnMut(&Ep)) {
    ast::each(body, &mut |t| {
        if t.said || matches!(t.k, Sk::Assert(_)) {
            return;
        }
        let clauses: Vec<u32> = if let Sk::Loop(l) = &t.k { l.clauses.iter().map(|c| c.1.id).collect() } else { vec![] };
        t.exprs().into_iter().filter(|e| !clauses.contains(&e.id)).for_each(|e| {
            e.any(&mut |e| {
                f(e);
                false
            });
        });
    });
}

impl Graph {
    fn node(&mut self, i: Di, b: Bound) -> usize {
        let n = self.nodes.len();
        let k = key(&b);
        if k.len() > LONGEST {
            self.endless.get_or_insert(i);
            return self.node(i, Bound::new());
        }
        let at = *self.index.entry((i, k)).or_insert(n);
        if at == n {
            self.nodes.push((i, b));
        }
        at
    }
    fn leaves(&mut self, s: &Sem, at: usize, values: &Values) -> Vec<(usize, By)> {
        let (i, b) = self.nodes[at].clone();
        let d = s.d(i);
        let mut out = vec![];
        if d.node.n == "type_item" {
            for g in values.get(&(d.m.0, d.name.to_string())).into_iter().flatten() {
                out.push((self.node(*g, Bound::new()), By::Stands));
            }
            return out;
        }
        if d.interface.is_some() && b.get("Self").is_none_or(|t| matches!(t.deref(), T::Dyn(_))) {
            for g in runs(s, i, None).into_iter().filter(|g| *g != i) {
                out.push((self.node(g, Bound::new()), By::Stands));
            }
        }
        let Some(body) = s.known(i).body.clone() else { return out };
        each_run(&body, &mut |e| {
            let info = s.i(e);
            if let Some(n) = info.next {
                let of = s.subst(info.ty.deref(), &b);
                for g in runs(s, n, Some(&of)) {
                    out.push((self.node(g, Bound::from([("Self", of.clone())])), By::Hidden(e.l)));
                }
            }
            let Some((via, _)) = e.call() else { return };
            let of_type = || match &s.i(via).ty {
                T::Fn(d) | T::Method(d, ..) => Some(*d),
                T::N(_, _, Some(d), _) if s.is_function_type(*d) => Some(*d),
                _ => None,
            };
            let with: Bound = info.bound.iter().flat_map(|q| q.iter()).map(|(k, t)| (*k, s.subst(t, &b))).collect();
            if let Some(g) = info.func.or_else(of_type) {
                let own = with.get("Self").cloned();
                let open = matches!(own.as_ref().map(|t| t.deref()), Some(T::Gen(_)));
                if s.d(g).interface.is_none() || matches!(own.as_ref().map(|t| t.deref()), None | Some(T::Dyn(_))) {
                    out.push((self.node(g, with.clone()), By::Call(e.clone())));
                } else if !open {
                    for h in runs(s, g, own.as_ref()) {
                        out.push((self.node(h, with.clone()), By::Call(e.clone())));
                    }
                }
                let callee = s.d(g);
                let typed = |b: &Name| s.m(callee.m).d.get(b.split('[').next().unwrap_or(b)).is_some_and(|q| s.is_function_type(*q));
                for (n, t) in &with {
                    // What runs later has a stack of its own; one of a function type is reached through that type.
                    let of = callee.gens.iter().find(|q| q.0 == *n);
                    let apart = of.is_none_or(|q| q.1.iter().any(|b| *b == "later" || typed(b)));
                    // A generic that holds no function (a named place such
                    // as `heap`) takes its value from the callee's own
                    // module by its bare name; a same-named function of
                    // the caller's is not what was given. A function value
                    // itself (`T::Fn`) names its declaration exactly.
                    let holds_fn = of.is_some_and(|q| q.1.iter().any(|b| matches!(*b, "function" | "predicate")));
                    if let Some(h) = given(s, t, d.m).filter(|_| !apart && (holds_fn || matches!(t, T::Fn(_)))) {
                        out.push((self.node(h, Bound::new()), By::Hidden(e.l)));
                    }
                }
            }
        });
        out
    }
}

impl Ways {
    pub fn of(s: &Sem, all: &[Func]) -> Ways {
        let values = values(s);
        let mut g = Graph { nodes: vec![], to: vec![], index: HashMap::new(), endless: None };
        for f in all {
            g.node(f.i, Bound::new());
        }
        while g.to.len() < g.nodes.len() {
            if g.nodes.len() > INSTANCES {
                g.endless = Some(g.nodes[g.to.len()].0);
                break;
            }
            let to = g.leaves(s, g.to.len(), &values);
            g.to.push(to);
        }
        g.to.resize(g.nodes.len(), vec![]);
        let circle = circles(&g);
        let mut w = Ways { round: BTreeMap::new(), circle: BTreeMap::new(), to: BTreeMap::new(), endless: g.endless };
        for (n, to) in g.to.iter().enumerate() {
            w.to.entry(g.nodes[n].0).or_default().extend(to.iter().map(|m| g.nodes[m.0].0));
        }
        // Instances of one function in different circles make one circle: a measure is stated for the function.
        let mut same: BTreeMap<usize, usize> = BTreeMap::new();
        let find = |same: &BTreeMap<usize, usize>, mut c: usize| {
            while let Some(n) = same.get(&c).filter(|n| **n != c) {
                c = *n;
            }
            c
        };
        for (n, c) in circle.iter().enumerate().filter_map(|(n, c)| Some((n, (*c)?))) {
            let before = *w.circle.entry(g.nodes[n].0).or_insert(c);
            let (a, b) = (find(&same, before), find(&same, c));
            if a != b {
                same.insert(a, b);
            }
        }
        w.circle.values_mut().for_each(|c| *c = find(&same, *c));
        for (n, c) in circle.iter().enumerate().filter(|c| c.1.is_some()) {
            for (m, by) in g.to[n].iter().filter(|m| circle[m.0] == *c) {
                w.round.entry(g.nodes[n].0).or_default().push((g.nodes[*m].0, by.clone()));
            }
        }
        w
    }
    pub fn recursive(&self, i: Di) -> bool {
        self.circle.contains_key(&i)
    }
    /// Every function that stands in one circle with this one.
    pub fn beside(&self, i: Di) -> Vec<Di> {
        let Some(c) = self.circle.get(&i) else { return vec![] };
        self.circle.iter().filter(|x| x.1 == c).map(|x| *x.0).collect()
    }
    /// The line of a call in the function that leads round without its arguments being in sight.
    pub fn hidden(&self, i: Di) -> Option<usize> {
        let at = |x: &(Di, By)| if let By::Hidden(l) = x.1 { Some(l) } else { None };
        self.round.get(&i).into_iter().flatten().find_map(at)
    }
    /// The name of a function with that of its type or interface.
    pub fn title(s: &Sem, i: Di) -> String {
        let d = s.d(i);
        if d.name.starts_with("literal_") {
            return "a function written in place".to_string();
        }
        let of = d.interface.map(|i| s.d(i).name).or(d.owner);
        of.map_or(d.name.to_string(), |o| format!("{o}.{}", d.name))
    }
    /// The shortest way from the function back to itself.
    pub fn way(&self, s: &Sem, i: Di) -> String {
        let mut from: BTreeMap<Di, Di> = BTreeMap::new();
        let mut open = std::collections::VecDeque::from([i]);
        while let Some(f) = open.pop_front() {
            for (g, _) in self.round.get(&f).into_iter().flatten() {
                if !from.contains_key(g) {
                    from.insert(*g, f);
                    open.push_back(*g);
                }
            }
        }
        let (mut names, mut at) = (vec![Ways::title(s, i)], i);
        while let Some(f) = from.get(&at) {
            names.push(Ways::title(s, *f));
            at = *f;
            if at == i {
                break;
            }
        }
        names.reverse();
        names.join(" -> ")
    }
    /// The parameter that every function of the circle has, that no call in it makes larger and every way round makes
    /// smaller by a constant.
    pub fn falling(&self, s: &Sem, i: Di) -> Option<Name> {
        let all = self.beside(i);
        let first = s.known(*all.first()?).sig.clone()?;
        first.params.iter().map(|p| p.0).find(|p| all.iter().all(|f| counts(s, *f, p)) && self.falls(s, &all, p))
    }
    fn falls(&self, s: &Sem, all: &[Di], p: Name) -> bool {
        let mut equal: Vec<(Di, Di)> = vec![];
        for f in all {
            for (g, by) in self.round.get(f).into_iter().flatten() {
                let sig = s.known(*g).sig.clone();
                let Some(at) = sig.and_then(|q| q.params.iter().position(|x| x.0 == p)) else { return false };
                match by {
                    By::Hidden(_) => return false,
                    By::Stands => {
                        let own = s.known(*f).sig.clone().and_then(|q| q.params.iter().position(|x| x.0 == p));
                        if own != Some(at) {
                            return false;
                        }
                        equal.push((*f, *g));
                    }
                    By::Call(e) => {
                        let Some((_, args)) = e.call() else { return false };
                        let skipped = usize::from(s.i(e).receiver.is_some());
                        let named = args.iter().find(|a| a.0 == Some(p));
                        let by_place = || args.get(at.checked_sub(skipped)?).filter(|a| a.0.is_none());
                        match named.or_else(by_place).map(|a| &a.1) {
                            Some(a) if a.id() == Some(p) => equal.push((*f, *g)),
                            Some(a) if is_smaller(a, p) => {}
                            _ => return false,
                        }
                    }
                }
            }
        }
        // No way round may consist of calls that hand the number on as it is.
        while let Some(at) = equal.iter().position(|k| !equal.iter().any(|n| n.0 == k.1)) {
            equal.swap_remove(at);
        }
        equal.is_empty()
    }
}

/// Is the parameter a whole number that is never below zero and that the function does not set?
fn counts(s: &Sem, f: Di, p: Name) -> bool {
    let whole = |t: &T| matches!(t.n(), "u8" | "u16" | "u32" | "u64" | "u128" | "usize");
    !s.d(f).mutable.contains(&p) && s.known(f).sig.as_ref().is_some_and(|q| q.params.iter().any(|x| x.0 == p && whole(&x.1)))
}

fn is_smaller(e: &Ep, p: Name) -> bool {
    matches!(&e.k, K::Bin("-", a, b) if a.id() == Some(p) && literal_value(b).is_some_and(|v| v > 0))
}

/// The circle of each node, by number, for nodes that come back to themselves.
fn circles(g: &Graph) -> Vec<Option<usize>> {
    let n = g.nodes.len();
    let (mut order, mut low, mut on) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut count, mut out) = (vec![], 0, vec![None; n]);
    for start in 0..n {
        if order[start] != usize::MAX {
            continue;
        }
        let mut open = vec![(start, 0)];
        while let Some((v, k)) = open.pop() {
            if k == 0 {
                (order[v], low[v], on[v]) = (count, count, true);
                count += 1;
                stack.push(v);
            }
            if let Some((w, _)) = g.to[v].get(k) {
                open.push((v, k + 1));
                if order[*w] == usize::MAX {
                    open.push((*w, 0));
                } else if on[*w] {
                    low[v] = low[v].min(order[*w]);
                }
                continue;
            }
            if low[v] == order[v] {
                let at = stack.iter().rposition(|x| *x == v).expect("on the stack");
                let part = stack.split_off(at);
                let round = part.len() > 1 || g.to[v].iter().any(|w| w.0 == v);
                for w in part {
                    on[w] = false;
                    out[w] = round.then_some(v);
                }
            }
            if let Some((u, _)) = open.last() {
                low[*u] = low[*u].min(low[v]);
            }
        }
    }
    out
}

/// The clauses of a kind of the function, or those of the interface it implements where it writes none.
pub fn stated(s: &Sem, i: Di, kind: &str) -> Vec<Ep> {
    let of = |i: Di| s.known(i).clauses.iter().filter(|c| c.0 == kind).map(|c| c.1.clone()).collect::<Vec<_>>();
    let own = of(i);
    let part = s.d(i).implements.and_then(|q| s.d(q).part(s.d(i).name));
    if own.is_empty() { part.map_or(own, of) } else { own }
}

/// How often the function stands on the stack at once: once more than its measure counts, or once if it is a jump.
/// Nothing if its measure has no limit.
pub fn deepest_round(x: &mut Cx, f: &Func) -> Option<u64> {
    if !x.ways.recursive(f.i) || f.d.has("tail") {
        return Some(1);
    }
    let written = stated(x.s, f.i, "decreases").into_iter().next();
    let falling = x.ways.falling(x.s, f.i).map(|n| made(0, K::Id(n)));
    let all: Vec<u64> = written.into_iter().chain(falling).filter_map(|m| limit(x.s, f, &m)).collect();
    all.into_iter().min().map(|n| n.saturating_add(1))
}

/// Do both expressions say the same? What is not one of these forms never does.
fn same(a: &Ep, b: &Ep) -> bool {
    match (&a.k, &b.k) {
        (K::Lit(j, x), K::Lit(k, y)) => j == k && x == y,
        (K::Id(x), K::Id(y)) => x == y,
        (K::Fld(x, m), K::Fld(y, n)) => m == n && same(x, y),
        (K::Un(m, x), K::Un(n, y)) => m == n && same(x, y),
        (K::Bin(m, x, v), K::Bin(n, y, w)) => m == n && same(x, y) && same(v, w),
        (K::Idx(x, v), K::Idx(y, w)) => same(x, y) && same(v, w),
        (K::Call(x, v), K::Call(y, w)) => same(x, y) && v.len() == w.len() && v.iter().zip(w).all(|(a, b)| a.0 == b.0 && same(&a.1, &b.1)),
        _ => false,
    }
}

/// The largest value that the clauses and the type of a parameter allow a measure to have at the start of the function.
pub fn limit(s: &mut Sem, f: &Func, measure: &Ep) -> Option<u64> {
    let m = f.d.m;
    let clauses = s.known(f.i).clauses.clone();
    let mut found: Vec<Option<i128>> = vec![];
    for c in stated(s, f.i, "requires") {
        let mut open = vec![c];
        while let Some(c) = open.pop() {
            let K::Bin(op, a, b) = &c.k else { continue };
            match *op {
                "&&" => open.extend([a.clone(), b.clone()]),
                "<=" | "<" if same(a, measure) => found.push(most(s, b, m, &clauses).map(|v| v - i128::from(*op == "<"))),
                ">=" | ">" if same(b, measure) => found.push(most(s, a, m, &clauses).map(|v| v - i128::from(*op == ">"))),
                "==" if same(a, measure) => found.push(most(s, b, m, &clauses)),
                _ => {}
            }
        }
    }
    if let Some((_, t)) = measure.id().and_then(|n| f.sig.params.iter().find(|p| p.0 == n)) {
        found.push(match t.n() {
            "u8" => Some(255),
            "u16" => Some(65_535),
            _ => None,
        });
        if let Some((r, rm)) = t.extra().and_then(|x| x.range.as_ref()) {
            let open = r.c[1].text() == "..<";
            let end = match r.c[2].node() {
                Some(q) => most(s, &expr(q), *rm, &clauses),
                None => number_literal(s.value_of(Some(*rm), &r.c[2].text())),
            };
            found.push(end.map(|v| v - i128::from(open)));
        }
    }
    found.into_iter().flatten().min().map(|v| u64::try_from(v.max(0)).unwrap_or(u64::MAX))
}

/// The largest value of a limit: a constant, or the end of the range of a constant parameter.
fn most(s: &mut Sem, e: &Ep, m: Mi, clauses: &[(Name, Ep)]) -> Option<i128> {
    if let Some(v) = s.const_value(e, m, 0) {
        return Some(v);
    }
    let n = e.id()?;
    for (_, c) in clauses.iter().filter(|c| c.0 == "range") {
        let K::Bin("&&", _, high) = &c.k else { continue };
        let K::Bin(op, a, b) = &high.k else { continue };
        if a.id() == Some(n) {
            return s.const_value(b, m, 0).map(|v| v - i128::from(*op == "<"));
        }
    }
    None
}
