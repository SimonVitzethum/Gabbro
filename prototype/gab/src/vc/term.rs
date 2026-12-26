//! Terms: a table of shared nodes, built with constants folded, and their text for the decision procedure.
use super::big::Big;
use crate::vc::fast::{HashMap, HashSet};
use std::{cell::RefCell, rc::Rc};
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct T(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sort {
    Int,
    Bool,
    V,
}
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Num(Big),
    Tru(bool),
    Const(Rc<str>),
    Bound(u32),
    App(Rc<str>),
    Add,
    Mul,
    Div,
    Mod,
    Le,
    Eq,
    Not,
    And,
    Or,
    Ite,
    All(Rc<Vec<T>>),
}
pub struct Node {
    pub op: Op,
    pub a: Rc<Vec<T>>,
    pub sort: Sort,
    pub bound: Rc<Vec<u32>>,
    /// a product or quotient of two unknowns, and one of them under a quantifier
    pub prod: bool,
    pub bprod: bool,
    pub quant: bool,
}
#[derive(Default)]
struct Tab {
    v: Vec<Rc<Node>>,
    m: HashMap<(Op, Rc<Vec<T>>, Sort), T>,
    n: u32,
}
thread_local!(static TAB: RefCell<Tab> = RefCell::new(Tab::default()));
pub fn node(t: T) -> Rc<Node> {
    TAB.with(|x| x.borrow().v[t.0 as usize].clone())
}
pub fn sort(t: T) -> Sort {
    TAB.with(|x| x.borrow().v[t.0 as usize].sort)
}
/// forgets all terms: what follows does not depend on what was asked before
pub fn reset() {
    super::solve::forget();
    TAB.with(|x| *x.borrow_mut() = Tab::default());
}
pub fn number() -> u32 {
    TAB.with(|x| {
        let mut x = x.borrow_mut();
        x.n += 1;
        x.n
    })
}
fn mk(op: Op, a: Vec<T>, sort: Sort) -> T {
    let a = Rc::new(a);
    let key = (op.clone(), a.clone(), sort);
    if let Some(t) = TAB.with(|x| x.borrow().m.get(&key).copied()) {
        return t;
    }
    let (mut b, mut p, mut bp, mut q): (Vec<u32>, bool, bool, bool) = (vec![], false, false, false);
    for &c in a.iter() {
        let n = node(c);
        if !n.bound.is_empty() {
            b.extend(n.bound.iter());
        }
        p |= n.prod;
        bp |= n.bprod;
        q |= n.quant;
    }
    match &op {
        Op::Bound(i) => b.push(*i),
        Op::App(f) if matches!(&**f, "mul!" | "div!" | "mod!") => {
            p = true;
            bp |= !b.is_empty();
        }
        Op::All(vs) => {
            q = true;
            for v in vs.iter() {
                if let Op::Bound(i) = node(*v).op {
                    b.retain(|x| *x != i);
                }
            }
        }
        _ => {}
    }
    b.sort_unstable();
    b.dedup();
    TAB.with(|x| {
        let mut x = x.borrow_mut();
        let t = T(x.v.len() as u32);
        x.v.push(Rc::new(Node { op, a, sort, bound: Rc::new(b), prod: p, bprod: bp, quant: q }));
        x.m.insert(key, t);
        t
    })
}
pub fn num(b: Big) -> T {
    mk(Op::Num(b), vec![], Sort::Int)
}
pub fn int(n: i64) -> T {
    num(Big::from(n))
}
pub fn pow2(n: usize) -> T {
    num(Big::pow2(n))
}
pub fn tru(b: bool) -> T {
    mk(Op::Tru(b), vec![], Sort::Bool)
}
pub fn cst(n: &str, s: Sort) -> T {
    mk(Op::Const(n.into()), vec![], s)
}
pub fn fresh(p: &str, s: Sort) -> T {
    cst(&format!("{p}!{}", number()), s)
}
pub fn bound(s: Sort) -> T {
    mk(Op::Bound(number()), vec![], s)
}
/// the index at one place of a property: the same for all, so that equal properties are one term
pub fn index(i: usize, s: Sort) -> T {
    mk(Op::Bound(3_000_000_000 + i as u32 * 3 + s as u32), vec![], s)
}
pub fn app(n: &str, a: Vec<T>, s: Sort) -> T {
    if a.is_empty() {
        cst(n, s)
    } else {
        mk(Op::App(n.into()), a, s)
    }
}
pub fn val(t: T) -> Option<Big> {
    if let Op::Num(b) = &node(t).op {
        Some(b.clone())
    } else {
        None
    }
}
pub fn small(t: T) -> Option<i64> {
    val(t).and_then(|b| b.small())
}
pub fn is_true(t: T) -> bool {
    node(t).op == Op::Tru(true)
}
pub fn is_false(t: T) -> bool {
    node(t).op == Op::Tru(false)
}
pub fn add(a: T, b: T) -> T {
    match (val(a), val(b)) {
        (Some(x), Some(y)) => num(x.add(&y)),
        (Some(_), None) => add(b, a),
        (None, Some(y)) => {
            if y.is_zero() {
                return a;
            }
            let n = node(a);
            if n.op == Op::Add {
                if let Some(z) = val(n.a[1]) {
                    return add(n.a[0], num(z.add(&y)));
                }
            }
            mk(Op::Add, vec![a, b], Sort::Int)
        }
        _ => {
            // a number behind, so that differences of places fold
            let n = node(a);
            if n.op == Op::Add && val(n.a[1]).is_some() {
                return add(add(n.a[0], b), n.a[1]);
            }
            let n = node(b);
            if n.op == Op::Add && val(n.a[1]).is_some() {
                return add(add(a, n.a[0]), n.a[1]);
            }
            for (p, q) in [(a, b), (b, a)] {
                let n = node(p);
                if n.op == Op::Mul && n.a[1] == q && small(n.a[0]) == Some(-1) {
                    return int(0);
                }
            }
            mk(Op::Add, vec![a, b], Sort::Int)
        }
    }
}
/// a term as a base and a number behind it
fn split(a: T) -> (Option<T>, Big) {
    if let Some(v) = val(a) {
        return (None, v);
    }
    let n = node(a);
    if n.op == Op::Add {
        if let Some(v) = val(n.a[1]) {
            return (Some(n.a[0]), v);
        }
    }
    (Some(a), Big::from(0))
}
/// b - a where it is a number
fn gap(a: T, b: T) -> Option<Big> {
    let (x, y) = (split(a), split(b));
    if x.0 == y.0 {
        Some(y.1.sub(&x.1))
    } else {
        None
    }
}
pub fn sub(a: T, b: T) -> T {
    if let Some(d) = gap(b, a) {
        return num(d);
    }
    add(a, mul(int(-1), b))
}
pub fn mul(a: T, b: T) -> T {
    match (val(a), val(b)) {
        (Some(x), Some(y)) => num(x.mul(&y)),
        (None, Some(_)) => mul(b, a),
        (Some(x), None) => {
            if x.is_zero() {
                return a;
            }
            if x == Big::from(1) {
                return b;
            }
            let n = node(b);
            if n.op == Op::Mul {
                return mul(num(x.mul(&val(n.a[0]).expect("factor"))), n.a[1]);
            }
            if n.op == Op::Add && val(n.a[1]).is_some() {
                return add(mul(a, n.a[0]), mul(a, n.a[1]));
            }
            mk(Op::Mul, vec![a, b], Sort::Int)
        }
        _ => {
            // a constant factor stays outside
            let (n, k) = (node(a), node(b));
            if n.op == Op::Mul {
                return mul(n.a[0], mul(n.a[1], b));
            }
            if k.op == Op::Mul {
                return mul(k.a[0], mul(a, k.a[1]));
            }
            let (a, b) = if a < b { (a, b) } else { (b, a) };
            mk(Op::App("mul!".into()), vec![a, b], Sort::Int)
        }
    }
}
pub fn div(a: T, b: T) -> T {
    match (val(a), val(b)) {
        (Some(x), Some(y)) if !y.is_zero() => num(x.divmod(&y).expect("division").0),
        (_, Some(y)) if y == Big::from(1) => a,
        (_, Some(y)) if !y.is_zero() => mk(Op::Div, vec![a, b], Sort::Int),
        _ => mk(Op::App("div!".into()), vec![a, b], Sort::Int),
    }
}
pub fn rem(a: T, b: T) -> T {
    match (val(a), val(b)) {
        (Some(x), Some(y)) if !y.is_zero() => num(x.divmod(&y).expect("division").1),
        (_, Some(y)) if y == Big::from(1) => int(0),
        (_, Some(y)) if !y.is_zero() => mk(Op::Mod, vec![a, b], Sort::Int),
        _ => mk(Op::App("mod!".into()), vec![a, b], Sort::Int),
    }
}
pub fn le(a: T, b: T) -> T {
    if a == b {
        return tru(true);
    }
    if let (Some(x), Some(y)) = (val(a), val(b)) {
        return tru(x <= y);
    }
    if let Some(d) = gap(a, b) {
        return tru(!d.is_neg());
    }
    mk(Op::Le, vec![a, b], Sort::Bool)
}
pub fn lt(a: T, b: T) -> T {
    not(le(b, a))
}
/// A term as a sum of products of atoms, or `None` past the bounds: at most
/// 48 monomials, each of at most 8 atoms, over at most 512 nodes visited.
/// Products are multiplied out, so `a * (b + c)` stands as `a * b + a * c`
/// (22.7: identities of sums and products are decided).
fn ring(t: T, budget: &mut usize) -> Option<std::collections::BTreeMap<Vec<T>, Big>> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let n = node(t);
    let mut one = |mono: Vec<T>| {
        let mut p = std::collections::BTreeMap::new();
        p.insert(mono, Big::from(1));
        Some(p)
    };
    match &n.op {
        Op::Num(b) => {
            let mut p = std::collections::BTreeMap::new();
            if !b.is_zero() {
                p.insert(vec![], b.clone());
            }
            Some(p)
        }
        Op::Add => {
            let (mut p, q) = (ring(n.a[0], budget)?, ring(n.a[1], budget)?);
            for (m, c) in q {
                let e = p.entry(m).or_insert_with(|| Big::from(0));
                *e = e.add(&c);
            }
            p.retain(|_, c| !c.is_zero());
            if p.len() > 48 {
                return None;
            }
            Some(p)
        }
        Op::Mul => {
            let (p, q) = (ring(n.a[0], budget)?, ring(n.a[1], budget)?);
            let mut o = std::collections::BTreeMap::new();
            for (a, x) in &p {
                for (b, y) in &q {
                    if a.len() + b.len() > 8 {
                        return None;
                    }
                    let mut m = a.clone();
                    m.extend(b.iter());
                    m.sort();
                    let e = o.entry(m).or_insert_with(|| Big::from(0));
                    *e = e.add(&x.mul(y));
                }
            }
            o.retain(|_, c| !c.is_zero());
            if o.len() > 48 {
                return None;
            }
            Some(o)
        }
        Op::App(f) if &**f == "mul!" => {
            let (p, q) = (ring(n.a[0], budget)?, ring(n.a[1], budget)?);
            let mut o = std::collections::BTreeMap::new();
            for (a, x) in &p {
                for (b, y) in &q {
                    if a.len() + b.len() > 8 {
                        return None;
                    }
                    let mut m = a.clone();
                    m.extend(b.iter());
                    m.sort();
                    let e = o.entry(m).or_insert_with(|| Big::from(0));
                    *e = e.add(&x.mul(y));
                }
            }
            o.retain(|_, c| !c.is_zero());
            if o.len() > 48 {
                return None;
            }
            Some(o)
        }
        _ => one(vec![t]),
    }
}

pub fn eq(a: T, b: T) -> T {
    if a == b {
        return tru(true);
    }
    let (x, y) = (node(a), node(b));
    if x.sort != y.sort {
        return fresh("eq", Sort::Bool);
    }
    if x.sort == Sort::Int {
        if let Some(d) = gap(a, b) {
            return tru(d.is_zero());
        }
        // An identity of sums and products: both sides in one normal form
        // of a ring are the same term.
        let (mut ba, mut bb) = (512usize, 512usize);
        if let (Some(p), Some(q)) = (ring(a, &mut ba), ring(b, &mut bb)) {
            if p == q {
                return tru(true);
            }
        }
    }
    if let (Op::Tru(p), _) = (&x.op, 0) {
        return if *p { b } else { not(b) };
    }
    if let (Op::Tru(p), _) = (&y.op, 0) {
        return if *p { a } else { not(a) };
    }
    if a < b {
        mk(Op::Eq, vec![a, b], Sort::Bool)
    } else {
        mk(Op::Eq, vec![b, a], Sort::Bool)
    }
}
pub fn not(a: T) -> T {
    let n = node(a);
    match &n.op {
        Op::Tru(b) => tru(!b),
        Op::Not => n.a[0],
        _ => mk(Op::Not, vec![a], Sort::Bool),
    }
}
fn junction(v: Vec<T>, and: bool) -> T {
    let mut o: Vec<T> = vec![];
    let mut seen: HashSet<T> = HashSet::default();
    let op = if and { Op::And } else { Op::Or };
    for t in v {
        let n = node(t);
        if n.op == Op::Tru(and) {
            continue;
        }
        if n.op == Op::Tru(!and) {
            return tru(!and);
        }
        let l: Vec<T> = if n.op == op { n.a.to_vec() } else { vec![t] };
        for x in l {
            if seen.contains(&not(x)) {
                return tru(!and);
            }
            if seen.insert(x) {
                o.push(x);
            }
        }
    }
    match o.len() {
        0 => tru(and),
        1 => o[0],
        _ => mk(op, o, Sort::Bool),
    }
}
pub fn and(v: Vec<T>) -> T {
    junction(v, true)
}
pub fn or(v: Vec<T>) -> T {
    junction(v, false)
}
pub fn imp(a: T, b: T) -> T {
    or(vec![not(a), b])
}
pub fn ite(c: T, a: T, b: T) -> T {
    if a == b || is_true(c) {
        return a;
    }
    if is_false(c) {
        return b;
    }
    if sort(a) == Sort::Bool {
        return and(vec![imp(c, a), or(vec![c, b])]);
    }
    mk(Op::Ite, vec![c, a, b], sort(a))
}
pub fn forall(vs: Vec<T>, b: T) -> T {
    let used = node(b).bound.clone();
    let vs: Vec<T> = vs.into_iter().filter(|v| matches!(node(*v).op, Op::Bound(i) if used.contains(&i))).collect();
    if vs.is_empty() {
        return b;
    }
    mk(Op::All(Rc::new(vs)), vec![b], Sort::Bool)
}
pub fn exists(vs: Vec<T>, b: T) -> T {
    not(forall(vs, not(b)))
}
pub fn between(lo: T, x: T, hi: T) -> T {
    and(vec![le(lo, x), lt(x, hi)])
}
/// the term with some of its parts replaced
pub fn replace(t: T, m: &mut HashMap<T, T>) -> T {
    if let Some(r) = m.get(&t) {
        return *r;
    }
    let n = node(t);
    if n.a.is_empty() {
        return t;
    }
    let a: Vec<T> = n.a.iter().map(|c| replace(*c, m)).collect();
    let r = if a == **n.a { t } else { rebuild(&n, a) };
    m.insert(t, r);
    r
}
pub fn rebuild(n: &Node, a: Vec<T>) -> T {
    match &n.op {
        Op::Add => add(a[0], a[1]),
        Op::Mul => mul(a[0], a[1]),
        Op::Div => div(a[0], a[1]),
        Op::Mod => rem(a[0], a[1]),
        Op::Le => le(a[0], a[1]),
        Op::Eq => eq(a[0], a[1]),
        Op::Not => not(a[0]),
        Op::And => and(a),
        Op::Or => or(a),
        Op::Ite => ite(a[0], a[1], a[2]),
        Op::All(v) => forall(v.to_vec(), a[0]),
        Op::App(f) if &**f == "mul!" => mul(a[0], a[1]),
        Op::App(f) if &**f == "div!" => div(a[0], a[1]),
        Op::App(f) if &**f == "mod!" => rem(a[0], a[1]),
        op => mk(op.clone(), a, n.sort),
    }
}
/// a node for each unknown: constants and the uses of unknown functions
pub fn unknowns(t: T, seen: &mut crate::vc::fast::HashSet<T>, o: &mut Vec<T>) {
    if !seen.insert(t) {
        return;
    }
    let n = node(t);
    if let Op::Const(_) | Op::App(_) = n.op {
        o.push(t);
    }
    for c in n.a.iter() {
        unknowns(*c, seen, o);
    }
}
/// A term as a structure, without the numbers of one table and without anything that cannot go to another
/// thread: the same term built in another table is the term itself, except that names and bound indices that
/// were made fresh in the one table get fresh ones in the other, so that two different fresh things do not
/// become one. Bound indices from `index` are the same for all and stay.
#[derive(Clone)]
pub enum Shape {
    Num(Big),
    Tru(bool),
    Const(String, Sort),
    Bound(u32, Sort),
    App(String, Sort, Vec<Shape>),
    Add(Box<Shape>, Box<Shape>),
    Mul(Box<Shape>, Box<Shape>),
    Div(Box<Shape>, Box<Shape>),
    Mod(Box<Shape>, Box<Shape>),
    Le(Box<Shape>, Box<Shape>),
    Eq(Box<Shape>, Box<Shape>),
    Not(Box<Shape>),
    And(Vec<Shape>),
    Or(Vec<Shape>),
    Ite(Box<Shape>, Box<Shape>, Box<Shape>),
    All(Vec<Shape>, Box<Shape>),
}
/// The shape of a term.
pub fn shape(t: T) -> Shape {
    let n = node(t);
    let s = |x: T| shape(x);
    match &n.op {
        Op::Num(b) => Shape::Num(b.clone()),
        Op::Tru(b) => Shape::Tru(*b),
        Op::Const(c) => Shape::Const(c.to_string(), n.sort),
        Op::Bound(i) => Shape::Bound(*i, n.sort),
        Op::App(f) => Shape::App(f.to_string(), n.sort, n.a.iter().map(|x| s(*x)).collect()),
        Op::Add => Shape::Add(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Mul => Shape::Mul(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Div => Shape::Div(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Mod => Shape::Mod(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Le => Shape::Le(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Eq => Shape::Eq(Box::new(s(n.a[0])), Box::new(s(n.a[1]))),
        Op::Not => Shape::Not(Box::new(s(n.a[0]))),
        Op::And => Shape::And(n.a.iter().map(|x| s(*x)).collect()),
        Op::Or => Shape::Or(n.a.iter().map(|x| s(*x)).collect()),
        Op::Ite => Shape::Ite(Box::new(s(n.a[0])), Box::new(s(n.a[1])), Box::new(s(n.a[2]))),
        Op::All(vs) => Shape::All(vs.iter().map(|x| s(*x)).collect(), Box::new(s(n.a[0]))),
    }
}
/// From which bound index on the indices of `index` lie; those are for all tables the same.
const INDEXED: u32 = 3_000_000_000;
/// The term of a shape in the table at hand. `bounds` and `names` hold what was already made fresh for this
/// Done, so that one fresh thing of the other table is one fresh thing here, and no other.
pub fn build(s: &Shape, bounds: &mut HashMap<u32, T>, names: &mut HashMap<(String, Sort), T>) -> T {
    let b = |x: &Shape, bounds: &mut HashMap<u32, T>, names: &mut HashMap<(String, Sort), T>| build(x, bounds, names);
    match s {
        Shape::Num(x) => num(x.clone()),
        Shape::Tru(x) => tru(*x),
        Shape::Const(c, sort) => {
            if c.contains('!') {
                let key = (c.clone(), *sort);
                if let Some(t) = names.get(&key) {
                    return *t;
                }
                let t = cst(&format!("{c}!{}", number()), *sort);
                names.insert(key, t);
                t
            } else {
                cst(c, *sort)
            }
        }
        Shape::Bound(i, sort) => {
            if *i >= INDEXED {
                mk(Op::Bound(*i), vec![], *sort)
            } else if let Some(t) = bounds.get(i) {
                *t
            } else {
                let t = bound(*sort);
                bounds.insert(*i, t);
                t
            }
        }
        Shape::App(f, sort, a) => app(f, a.iter().map(|x| b(x, bounds, names)).collect(), *sort),
        Shape::Add(x, y) => add(b(x, bounds, names), b(y, bounds, names)),
        Shape::Mul(x, y) => mul(b(x, bounds, names), b(y, bounds, names)),
        Shape::Div(x, y) => div(b(x, bounds, names), b(y, bounds, names)),
        Shape::Mod(x, y) => rem(b(x, bounds, names), b(y, bounds, names)),
        Shape::Le(x, y) => le(b(x, bounds, names), b(y, bounds, names)),
        Shape::Eq(x, y) => eq(b(x, bounds, names), b(y, bounds, names)),
        Shape::Not(x) => not(b(x, bounds, names)),
        Shape::And(a) => and(a.iter().map(|x| b(x, bounds, names)).collect()),
        Shape::Or(a) => or(a.iter().map(|x| b(x, bounds, names)).collect()),
        Shape::Ite(c, x, y) => ite(b(c, bounds, names), b(x, bounds, names), b(y, bounds, names)),
        Shape::All(vars, body) => {
            let vars: Vec<T> = vars.iter().map(|v| b(v, bounds, names)).collect();
            forall(vars, b(body, bounds, names))
        }
    }
}
pub fn tshow(t: T) -> String {
    deep(t, 9)
}
fn deep(t: T, k: u32) -> String {
    if k == 0 {
        return "..".into();
    }
    let k0 = k - 1;
    let n = node(t);
    let s = |i: usize| deep(n.a[i], k0);
    let j = |x: &str| n.a.iter().map(|c| deep(*c, k0)).collect::<Vec<_>>().join(x);
    match &n.op {
        Op::Num(b) => b.text(),
        Op::Tru(b) => b.to_string(),
        Op::Const(c) => c.to_string(),
        Op::Bound(i) => format!("q{i}"),
        Op::App(f) => format!("{f}({})", j(", ")),
        Op::Add => format!("({})", j(" + ")),
        Op::Mul => format!("{}*{}", s(0), s(1)),
        Op::Div => format!("({} / {})", s(0), s(1)),
        Op::Mod => format!("({} % {})", s(0), s(1)),
        Op::Le => format!("{} <= {}", s(0), s(1)),
        Op::Eq => format!("{} == {}", s(0), s(1)),
        Op::Not => {
            let k = node(n.a[0]);
            if k.op == Op::Le {
                format!("{} < {}", deep(k.a[1], k0), deep(k.a[0], k0))
            } else {
                format!("!({})", s(0))
            }
        }
        Op::And => format!("({})", j(" && ")),
        Op::Or => format!("({})", j(" || ")),
        Op::Ite => format!("(if {} then {} else {})", s(0), s(1), s(2)),
        Op::All(_) => format!("(forall {})", s(0)),
    }
}
