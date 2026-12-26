//! The syntax tree: expressions and statements, made from the parse tree on demand.
use super::name::Name;
use super::pat::{matched, Deep};
use super::tree::{Node, Np, X};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

/// An expression. Its number leads to what the passes find out about it.
pub struct E {
    pub id: u32,
    pub l: usize,
    pub k: K,
}
pub type Ep = Arc<E>;
pub type Args = Vec<(Option<Name>, Ep)>;

pub enum K {
    /// Kind of the token and its text.
    Lit(Name, Name),
    Id(Name),
    /// `.name`
    Dot(Name),
    Uninit,
    /// `(a else b)`
    OrElse(Ep, Ep),
    Arr(Vec<Ep>),
    /// `[value; count]`
    Rep(Ep, Ep),
    /// `forall` or `exists`: names, source, body
    Quant(Name, Vec<Name>, Ep, Ep),
    Sum(Name, Ep, Ep),
    Un(Name, Ep),
    As(Ep, Np),
    Bin(Name, Ep, Ep),
    Lend(Ep, Ep, Ep),
    Try(Ep),
    Rng(Name, Ep, Ep),
    /// `name::[arguments]`
    Gen(Ep, Vec<Np>),
    Idx(Ep, Ep),
    /// Several indices.
    Idxn(Ep, Vec<Ep>),
    Fld(Ep, Name),
    Call(Ep, Args),
    /// A function written where it is used.
    Fun(Np),
}

fn number() -> u32 {
    static NEXT: AtomicU32 = AtomicU32::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

pub fn made(l: usize, k: K) -> Ep {
    Arc::new(E { id: number(), l, k })
}

impl E {
    /// The expressions that stand in it directly.
    pub fn parts(&self) -> Vec<&Ep> {
        match &self.k {
            K::Lit(..) | K::Id(_) | K::Dot(_) | K::Uninit | K::Fun(_) => vec![],
            K::Arr(v) => v.iter().collect(),
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) | K::Fld(a, _) => vec![a],
            K::OrElse(a, b) | K::Rep(a, b) | K::Quant(_, _, a, b) | K::Sum(_, a, b) => vec![a, b],
            K::Bin(_, a, b) | K::Rng(_, a, b) | K::Idx(a, b) => vec![a, b],
            K::Lend(a, b, c) => vec![a, b, c],
            K::Idxn(a, v) => [a].into_iter().chain(v).collect(),
            K::Call(f, a) => [f].into_iter().chain(a.iter().map(|x| &x.1)).collect(),
        }
    }
    pub fn id(&self) -> Option<Name> {
        match self.k {
            K::Id(n) => Some(n),
            _ => None,
        }
    }
    /// The function and the arguments, where it is a call.
    pub fn call(&self) -> Option<(&Ep, &Args)> {
        match &self.k {
            K::Call(f, a) => Some((f, a)),
            _ => None,
        }
    }
    pub fn is_range(&self) -> bool {
        matches!(self.k, K::Rng(..))
    }
    pub fn is_lit(&self) -> bool {
        matches!(self.k, K::Lit(..))
    }
    pub fn is_dot(&self, n: &str) -> bool {
        matches!(self.k, K::Dot(x) if x == n)
    }
    /// The name of its form, as messages show it.
    pub fn kind(&self) -> Name {
        match self.k {
            K::Lit(..) => "lit",
            K::Id(_) => "id",
            K::Dot(_) => "dot",
            K::Uninit => "uninit",
            K::OrElse(..) => "orelse",
            K::Arr(_) => "arr",
            K::Rep(..) => "rep",
            K::Quant(..) => "quant",
            K::Sum(..) => "sum",
            K::Un(..) => "un",
            K::As(..) => "as",
            K::Bin(..) => "bin",
            K::Lend(..) => "lend",
            K::Try(_) => "try",
            K::Rng(..) => "rng",
            K::Gen(..) => "gen",
            K::Idx(..) => "idx",
            K::Idxn(..) => "idxn",
            K::Fld(..) => "fld",
            K::Call(..) => "call",
            K::Fun(_) => "function",
        }
    }
    pub fn is_place(&self) -> bool {
        matches!(self.k, K::Id(_) | K::Fld(..) | K::Idx(..))
    }
    pub fn visit<'a>(self: &'a Ep, f: &mut dyn FnMut(&'a Ep)) {
        f(self);
        self.parts().into_iter().for_each(|x| x.visit(f));
    }
    pub fn any(self: &Ep, f: &mut dyn FnMut(&Ep) -> bool) -> bool {
        f(self) || self.parts().into_iter().any(|x| x.any(f))
    }
}

fn node_of(x: &X) -> &Np {
    x.node().expect("a node")
}

/// The steps that a clause gives itself, by the number of its expression.
static OWN_STEPS: std::sync::Mutex<std::collections::BTreeMap<u32, usize>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
pub fn own_steps(e: &Ep) -> usize {
    OWN_STEPS.lock().unwrap().get(&e.id).copied().unwrap_or(0)
}
pub fn expr(x: &Np) -> Ep {
    let e = expression(x);
    if x.steps > 0 {
        OWN_STEPS.lock().unwrap().insert(e.id, x.steps);
    }
    e
}
fn expression(x: &Np) -> Ep {
    let (c, l) = (&x.c, x.l);
    match x.n {
        "expr" if c[0].is(&["forall", "exists"]) => {
            made(l, K::Quant(c[0].t(), x.names(), source(x.the("source")), expr(node_of(c.last().unwrap()))))
        }
        "expr" => {
            let a = expr(node_of(&c[0]));
            if c.len() > 1 { made(l, K::Bin("==>", a, expr(node_of(&c[2])))) } else { a }
        }
        "quantity" if c.len() > 1 => quantity(x),
        "disjunction" | "conjunction" | "comparison" | "quantity" => {
            let mut a = expr(node_of(&c[0]));
            for p in c[1..].chunks(2) {
                a = made(l, K::Bin(p[0].t(), a, expr(node_of(&p[1]))));
            }
            a
        }
        "converted" => {
            let mut a = expr(node_of(&c[0]));
            for y in x.all(&["value_type"]) {
                let t = if y.c.len() == 1 { y.c[0].node().unwrap_or(y) } else { y };
                a = made(l, K::As(a, t.clone()));
            }
            a
        }
        "unary" => unary(x),
        "postfix" => postfix(x),
        "primary" => primary(x),
        n => panic!("line {l}: {n} is no expression"),
    }
}

/// `*`, `/`, `%` bind before `+` and `-`; the words between bits stand at the end of the chain.
fn quantity(x: &Np) -> Ep {
    let l = x.l;
    let mut items: Vec<&X> = vec![];
    for y in &x.c[1..] {
        match y {
            X::N(n) if n.n == "bits" => items.extend(&n.c),
            _ => items.push(y),
        }
    }
    let (mut values, mut pending) = (vec![expr(node_of(&x.c[0]))], vec![]);
    let mut op: Option<(Name, bool)> = None;
    for y in items {
        match y {
            X::T(t) => op = Some((t.t, false)),
            X::N(n) if n.n == "times" || n.n == "plus" => op = Some((n.c[0].t(), n.n == "times")),
            X::N(n) => {
                let (o, times) = op.take().expect("an operator");
                let v = expr(n);
                if times {
                    let a = values.pop().unwrap();
                    values.push(made(l, K::Bin(o, a, v)));
                } else {
                    values.push(v);
                    pending.push(o);
                }
            }
        }
    }
    let mut it = values.into_iter();
    let first = it.next().unwrap();
    pending.into_iter().zip(it).fold(first, |a, (o, v)| made(l, K::Bin(o, a, v)))
}

fn unary(x: &Np) -> Ep {
    let (c, l) = (&x.c, x.l);
    if c[0].is(&["lend"]) {
        let asks = c.last().unwrap().is(&["?"]);
        let w = &c[c.len() - if asks { 2 } else { 1 }];
        let right = made(l, if c[5].is(&["."]) { K::Dot(w.s()) } else { K::Id(w.s()) });
        let z = made(l, K::Lend(expr(node_of(&c[1])), expr(node_of(&c[3])), right));
        return if asks { made(l, K::Try(z)) } else { z };
    }
    let Some(t) = c[0].tok() else { return expr(node_of(&c[0])) };
    let op = match (t.t, c[1].t()) {
        ("&", "mut") => "&mut",
        ("&", "out") => "&out",
        (o, _) => o,
    };
    made(l, K::Un(op, expr(node_of(c.last().unwrap()))))
}

fn postfix(x: &Np) -> Ep {
    let c = &x.c;
    let (mut a, mut i) = (expr(node_of(&c[0])), 1);
    while i < c.len() {
        let l = c[i].tok().map_or(x.l, |t| t.l);
        match c[i].t() {
            "." => {
                a = made(l, K::Fld(a, c[i + 1].s()));
                i += 2;
            }
            "(" => {
                let given = c[i + 1].node();
                let given_args = given.map_or(vec![], args);
                if a.id() == Some("unchanged") && !given_args.is_empty() {
                    a = unchanged(l, given_args, args(given.expect("arguments")));
                } else {
                    a = for_scope(l, a, given_args);
                }
                i += if given.is_some() { 3 } else { 2 };
            }
            "[" => {
                let end = (i..c.len()).find(|j| c[*j].is(&["]"])).unwrap();
                let all: Vec<&Np> = c[i..end].iter().filter_map(X::node).collect();
                let mut xs: Vec<Ep> = all.iter().enumerate().map(|(k, x)| index(x, &a, k, all.len())).collect();
                a = made(l, if xs.len() == 1 { K::Idx(a, xs.pop().unwrap()) } else { K::Idxn(a, xs) });
                i = end + 1;
            }
            "::" => {
                a = made(l, K::Gen(a, node_of(&c[i + 2]).list("generic_arg")));
                i += 4;
            }
            _ => {
                a = made(l, K::Try(a));
                i += 1;
            }
        }
    }
    a
}

fn primary(x: &Np) -> Ep {
    let X::T(t) = &x.c[0] else {
        let q = node_of(&x.c[0]).c[0].tok().expect("a literal");
        return made(q.l, K::Lit(q.t, q.s));
    };
    let k = match t.t {
        "IDENT" => K::Id(t.s),
        "." => K::Dot(x.c[1].s()),
        "uninit" => K::Uninit,
        "(" => {
            let e = x.list("expr");
            let a = expr(&e[0]);
            match e.get(1) {
                Some(b) => K::OrElse(a, expr(b)),
                None => return a,
            }
        }
        "[" => match x.one("elements") {
            None => K::Arr(vec![]),
            Some(el) => {
                let es: Vec<Ep> = el.all(&["expr"]).map(expr).collect();
                if el.has(";") { K::Rep(es[0].clone(), es[1].clone()) } else { K::Arr(es) }
            }
        },
        "sum_of" => K::Sum(x.c[2].s(), source(x.the("source")), expr(x.the("expr"))),
        n => panic!("line {}: {n} begins no expression", t.l),
    };
    made(t.l, k)
}

/// An index; `xs[a ..]` goes to the end.
fn index(x: &Np, of: &Ep, k: usize, count: usize) -> Ep {
    if !x.c.last().is_some_and(|t| t.is(&[".."])) {
        return source(x);
    }
    let end = if count == 1 { K::Fld(of.clone(), "len") } else {
        let k = made(x.l, K::Lit("INT", super::name::name(&k.to_string())));
        K::Idx(made(x.l, K::Fld(of.clone(), "extents")), k)
    };
    made(x.l, K::Rng("..<", expr(node_of(&x.c[0])), made(x.l, end)))
}

pub fn source(x: &Np) -> Ep {
    let a = expr(node_of(&x.c[0]));
    if x.c.len() == 1 {
        return a;
    }
    made(x.l, K::Rng(node_of(&x.c[1]).c[0].t(), a, expr(node_of(&x.c[2]))))
}

/// The fields of a record, each with its constant. Which record a name denotes is
/// decided where the call is checked, by its module, not here.
pub type Fields = Vec<(Name, Option<Np>)>;

pub fn args(x: &Np) -> Args {
    let one = |a: &Np| {
        let named = a.c[1..].first().filter(|c| c.is(&[":"])).map(|_| a.c[0].s());
        if let Some(f) = a.one("function_literal") {
            return (named, made(a.l, K::Fun(f.clone())));
        }
        let es = a.list("expr");
        let e = expr(&es[0]);
        let e = if let Some(v) = es.get(1) { made(a.l, K::OrElse(e, expr(v))) } else { e };
        (named, e)
    };
    let mut all: Args = x.all(&["argument"]).map(one).collect();
    // Behind the first `name: value` a name alone stands for the parameter of that name.
    let first = all.iter().position(|a| a.0.is_some()).unwrap_or(all.len());
    all[first..].iter_mut().for_each(|(n, e)| *n = n.or(e.id()));
    all
}

thread_local! {
    /// The names of the scopes of jobs around the text that is read.
    static SCOPES: std::cell::RefCell<Vec<Name>> = const { std::cell::RefCell::new(vec![]) };
}

/// `unchanged(a, b)` is `same_bits(a, old(a)) && same_bits(b, old(b))`; for `elements` it is `==`.
fn unchanged(l: usize, now: Args, before: Args) -> Ep {
    let call = |n: &'static str, a: Vec<Ep>| {
        made(l, K::Call(made(l, K::Id(n)), a.into_iter().map(|e| (None, e)).collect()))
    };
    let one = |(a, b): (Ep, Ep)| {
        let bag = matches!(&a.k, K::Call(f, _) if f.id() == Some("elements"));
        let b = call("old", vec![b]);
        if bag { made(l, K::Bin("==", a, b)) } else { call("same_bits", vec![a, b]) }
    };
    let mut all = now.into_iter().zip(before).map(|(a, b)| one((a.1, b.1)));
    let first = all.next().expect("one place");
    all.fold(first, |a, b| made(l, K::Bin("&&", a, b)))
}

/// `f.spawn(jobs, a)` for a scope is an operation of the scope: it holds what `a` borrows.
fn for_scope(l: usize, f: Ep, mut a: Args) -> Ep {
    let scope = a.first().and_then(|x| x.1.id()).filter(|n| SCOPES.with_borrow(|s| s.contains(n)));
    if let (Some(_), K::Fld(entry, "spawn")) = (scope, &f.k) {
        let first = std::mem::replace(&mut a[0].1, entry.clone());
        let of = made(f.l, K::Fld(first, "start_job"));
        return made(l, K::Call(of, a));
    }
    made(l, K::Call(f, a))
}

/// A statement; its number leads to what the passes find out about it.
pub struct S {
    pub id: u32,
    pub l: usize,
    /// It stands behind `assert`: for clauses, without code.
    pub said: bool,
    /// A `check` in the words of a clause: an `if` that the checker also asks.
    pub check: bool,
    pub k: Sk,
}
pub type Body = Vec<Arc<S>>;

#[derive(Clone)]
pub enum Bind {
    Skip,
    /// Of a result with named parts: the part, where it is named, and what holds it.
    Parts(Vec<(Option<Name>, Bind)>),
    Name { n: Name, mutable: bool, l: usize },
}

/// What stands behind an expression that may fail.
pub enum End {
    None,
    Block(Option<Name>, Body),
    /// `else e => v;`: does with `v` what the statement does with its value, so its end is reached.
    Arm(Option<Name>, Body),
    Val(Ep),
}

pub type Parts = Option<Vec<(Option<Name>, Bind)>>;

pub enum Pat {
    Skip,
    Case(Name, Parts),
    Val(Vec<Np>),
    /// What is left for a tree made of nested patterns; there may be nothing.
    Rest,
    /// A row that nothing reaches.
    Unmet,
    /// A row with another number of patterns than values.
    Unfit,
}

pub struct Arm {
    pub pats: Vec<Pat>,
    pub b: Body,
    pub l: usize,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Match {
    Plain,
    /// `if .case(x) = e`
    If,
    /// `let .case(x) = e else { }`: the rest of the block is the first arm.
    Let,
}

pub struct Loop {
    pub kind: Name,
    pub label: Option<Name>,
    pub clauses: Vec<(Name, Ep)>,
    pub b: Body,
    pub e: Option<Body>,
    pub c: Option<Ep>,
    /// The pool that the passes are divided among.
    pub on: Option<Ep>,
    /// The passes run in the lanes of vectors, with the number that is written.
    pub lanes: Option<Option<Ep>>,
    pub v: Option<Bind>,
    /// What counts the passes, `i` of `for i, x in xs`.
    pub n: Option<Name>,
    pub src: Option<Ep>,
    /// From the end of the range or array to its begin.
    pub down: bool,
    /// `p.left()` for each place `p` whose methods the condition calls: a measure, if the type has it.
    pub left: Vec<Ep>,
}

pub enum Sk {
    Let { b: Bind, t: Option<Np>, v: Option<Ep>, end: End },
    Assign { p: Ep, op: Name, v: Ep, end: End },
    Expr { e: Ep, end: End },
    Defer { b: Body, on_error: bool },
    Assert(Ep),
    If { c: Ep, a: Body, e: Option<Body>, when: bool },
    Block(Body),
    Match { e: Ep, arms: Vec<Arm>, form: Match },
    With { guards: Vec<(Option<Name>, Ep)>, b: Body, e: Option<Body>, name: Option<Name> },
    Return { v: Option<Ep>, end: End, err: Option<Ep>, parts: Option<Vec<(Name, Ep)>> },
    Loop(Loop),
    Jump { word: Name, label: Option<Name> },
    /// A block that runs several times: its attribute, what it does where the runs differ.
    Repeated { attribute: Name, b: Body, e: Option<(Option<Name>, Body)> },
}

pub fn stmt(l: usize, k: Sk) -> Arc<S> {
    Arc::new(S { id: number(), l, said: false, check: false, k })
}

fn binding(x: &Np) -> Bind {
    match x.c[0].t() {
        "_" => Bind::Skip,
        "(" => Bind::Parts(x.all(&["named"]).map(|p| (p.names().first().copied(), binding(p.the("binding")))).collect()),
        first => Bind::Name { n: x.c.last().unwrap().s(), mutable: first == "mut", l: x.l },
    }
}

fn end_of(x: &Np) -> End {
    if x.c[0].is(&[";"]) {
        return End::None;
    }
    match (x.one("block"), x.one("other")) {
        (Some(b), _) => End::Block(x.names().first().copied(), block(b)),
        (_, Some(b)) => End::Block(None, other(b)),
        _ => End::Val(expr(x.the("expr"))),
    }
}

/// What stands behind the `else` of a failure: a block, or one statement that leaves.
fn other(x: &Np) -> Body {
    let b = node_of(&x.c[0]);
    if b.n == "leave" { vec![leave(b)] } else { block(b) }
}

/// `else e => ...`: the name of the error and what stands behind the arrow.
fn arm(x: &Np) -> Option<(Name, &Np)> {
    (x.c.len() > 2 && x.c[2].is(&["=>"])).then(|| (x.c[1].s(), node_of(&x.c[3])))
}

/// The end of a statement that does `to` with its value: an arm does the same with a value made of the error.
fn end_with(x: &Np, to: Use) -> End {
    match arm(x) {
        Some((n, y)) if y.n == "leave" => End::Block(Some(n), vec![leave(y)]),
        Some((n, y)) if y.n == "choice" => End::Arm(Some(n), vec![choice(y, to)]),
        Some((n, y)) => End::Arm(Some(n), vec![to(expr(y), End::None)]),
        None => end_of(x),
    }
}

pub fn block(x: &Np) -> Body {
    body(&x.list("statement"))
}

fn body(xs: &[Np]) -> Body {
    let mut r = vec![];
    for (i, x) in xs.iter().enumerate() {
        if let Some((l, h)) = let_case(x) {
            // Without an `else` the checker decides that the case is there.
            let (b, at) = h.one("other").map_or_else(|| (vec![stmt(l, Sk::Assert(made(l, K::Lit("bool", "false".into()))))], l), |b| (other(b), b.l));
            r.push(one_case(h.l, h, body(&xs[i + 1..]), l, b, at, Match::Let));
            return r;
        }
        if let Some(h) = x.c[0].node().filter(|h| h.n == "let_stmt") {
            if let Some(t) = h.one("tail").filter(|t| t.one("end").and_then(arm).is_some_and(|a| a.1.n != "leave")) {
                let n = h.the("binding").c.last().unwrap().s();
                r.push(stmt(h.l, Sk::Let { b: binding(h.the("binding")), t: h.one("type").cloned(), v: None, end: End::None }));
                r.push(with_tail(t, &|v, end| stmt(h.l, Sk::Assign { p: made(h.l, K::Id(n)), op: "=", v, end })));
                continue;
            }
            if let Some(c) = h.one("tail").and_then(|t| t.one("choice")) {
                r.push(stmt(h.l, Sk::Let { b: binding(h.the("binding")), t: h.one("type").cloned(), v: None, end: End::None }));
                let (n, l) = (h.the("binding").c.last().unwrap().s(), h.l);
                // A part of an arm may have the name that the whole gets.
                if super::rx::rx(&format!(r"\([^()]*\b{n}\b[^()]*\)[^=]*=>")).is(&c.text()) {
                    let own = super::name::name(&format!("value_of_{n}"));
                    let b = Bind::Name { n: own, mutable: false, l };
                    r.pop();
                    r.push(stmt(l, Sk::Let { b, t: h.one("type").cloned(), v: None, end: End::None }));
                    r.push(choice(c, &|v, end| stmt(l, Sk::Assign { p: made(l, K::Id(own)), op: "=", v, end })));
                    let v = Some(made(l, K::Id(own)));
                    r.push(stmt(l, Sk::Let { b: binding(h.the("binding")), t: h.one("type").cloned(), v, end: End::None }));
                    continue;
                }
                r.push(choice(c, &|v, end| stmt(l, Sk::Assign { p: made(l, K::Id(n)), op: "=", v, end })));
                continue;
            }
        }
        r.push(statement(x));
    }
    r
}

/// `if` and `match` that stand for a value: each arm does with its value what the statement does.
type Use<'a> = &'a dyn Fn(Ep, End) -> Arc<S>;

fn choice(h: &Np, to: Use) -> Arc<S> {
    let l = h.l;
    if h.c[0].node().is_some() {
        return value_if(node_of(&h.c[0]), to);
    }
    matched(l, h.all(&["expr"]).map(expr).collect(), arms(h, &|y| vec![if y.n == "leave" { leave(y) } else { with_tail(y, to) }]), Match::Plain)
}

/// A match of one case and of everything else.
fn one_case(l: usize, h: &Np, a: Body, la: usize, other: Body, lo: usize, form: Match) -> Arc<S> {
    let e = expr(h.one("quantity").unwrap_or_else(|| h.the("expr")));
    matched(l, vec![e], vec![(vec![vec![case(h.the("one_case"))]], a, la), (vec![vec![Deep::Bind(Bind::Skip)]], other, lo)], form)
}

/// `if let .case(x) = e && c && d { a } else { other }`: the conditions stand inside, and `other` is read once more there.
fn chosen(l: usize, h: &Np, a: Body, other: &dyn Fn() -> Body) -> Arc<S> {
    let mut a = a;
    for c in h.all(&["comparison"]).collect::<Vec<_>>().into_iter().rev() {
        let e = Some(other()).filter(|e| !e.is_empty());
        a = vec![stmt(l, Sk::If { c: expr(c), a, e, when: false })];
    }
    one_case(l, h, a, l, other(), l, Match::If)
}

fn leave(x: &Np) -> Arc<S> {
    match &x.c[0] {
        X::N(h) => returned(h),
        X::T(h) if h.t == "fail" => {
            stmt(x.l, Sk::Return { v: None, end: End::None, err: Some(expr(x.the("expr"))), parts: None })
        }
        X::T(h) => stmt(x.l, Sk::Jump { word: h.t, label: x.names().first().copied() }),
    }
}

fn value_if(h: &Np, to: Use) -> Arc<S> {
    let (l, vs) = (h.l, h.list("value"));
    let one = |v: &Np| {
        let x = node_of(&v.c[0]);
        vec![if x.n == "leave" { leave(x) } else { to(expr(x), End::None) }]
    };
    let other = || h.one("value_if").map_or_else(|| one(&vs[1]), |x| vec![value_if(x, to)]);
    let a = one(&vs[0]);
    let condition = h.the("condition");
    if condition.one("one_case").is_some() {
        return chosen(l, condition, a, &other);
    }
    let other = other();
    stmt(l, Sk::If { c: expr(condition.the("expr")), a, e: Some(other), when: false })
}

fn with_tail(x: &Np, to: Use) -> Arc<S> {
    if let Some(c) = x.one("choice") {
        return choice(c, to);
    }
    to(expr(node_of(&x.c[0])), end_with(node_of(&x.c[1]), to))
}

/// `let .case(x) = e else { ... }`
fn let_case(x: &Np) -> Option<(usize, &Np)> {
    let mut h = x.c[0].node()?;
    if h.n == "attributed" {
        h = h.c.last()?.node()?;
    }
    (h.n == "let_stmt" && h.one("one_case").is_some()).then_some((h.l, h))
}

fn parts(x: &Node) -> Vec<(Option<Name>, Deep)> {
    let one = |p: &Np| {
        let what = |x: &Np| match x.n {
            "binding" => Deep::Bind(binding(x)),
            "one_case" => case(x),
            _ => Deep::Val(p.list("number")),
        };
        ((p.c.len() > 1 && p.c[1].is(&[":"])).then(|| p.c[0].s()), what(p.all(&["binding", "one_case", "number"]).next().unwrap()))
    };
    x.all(&["part"]).map(one).collect()
}

fn case(y: &Np) -> Deep {
    Deep::Case(y.c[1].s(), (y.c.len() > 2).then(|| parts(y)))
}

fn pattern(x: &Np) -> Deep {
    match &x.c[0] {
        h if h.is(&["_"]) => Deep::Bind(Bind::Skip),
        X::N(n) if n.n == "one_case" => case(n),
        h if h.is(&["."]) => case(x),
        _ => Deep::Val(x.list("bound")),
    }
}

fn statement(x: &Np) -> Arc<S> {
    let (c, l) = (&x.c, x.l);
    match &c[0] {
        X::N(h) if h.n == "attributed" => compound(node_of(h.c.last().unwrap())),
        X::N(h) if h.n == "attribute" => repeated(x),
        X::N(h) if h.n == "leave" => leave(h),
        X::N(h) if h.n != "expr" => compound(h),
        X::N(_) => simple(x),
        X::T(h) => match h.t {
            "defer" => {
                let b = match x.one("block") {
                    Some(b) => block(b),
                    None => vec![stmt(l, Sk::Expr { e: expr(x.the("expr")), end: End::None })],
                };
                stmt(l, Sk::Defer { b, on_error: c[1].is(&["else"]) })
            }
            "assert" if c[1].is(&["let"]) => {
                let b = Bind::Name { n: x.names()[0], mutable: false, l };
                let k = Sk::Let { b, t: None, v: Some(expr(x.the("expr"))), end: End::None };
                Arc::new(S { id: number(), l, said: true, check: false, k })
            }
            "assert" => stmt(l, Sk::Assert(expr(node_of(&c[1])))),
            "check" => {
                let c0 = made(l, K::Un("!", expr(node_of(&c[1]))));
                let mut s = stmt(l, Sk::If { c: c0, a: other(node_of(&c[3])), e: None, when: false });
                Arc::get_mut(&mut s).unwrap().check = true;
                s
            }
            word => panic!("line {l}: {word} begins no statement"),
        },
    }
}

/// An expression alone, or an assignment.
fn simple(x: &Np) -> Arc<S> {
    let (c, l) = (&x.c, x.l);
    let (e, next) = (expr(node_of(&c[0])), node_of(&c[1]));
    if next.n == "assign_op" {
        let op = next.c[0].t();
        return with_tail(node_of(&c[2]), &|v, end| stmt(l, Sk::Assign { p: e.clone(), op, v, end }));
    }
    stmt(l, Sk::Expr { e, end: end_with(next, &|e, end| stmt(l, Sk::Expr { e, end })) })
}

fn act(x: &Np) -> Body {
    match node_of(&x.c[0]) {
        b if b.n == "block" => block(b),
        b if b.n == "leave" => vec![leave(b)],
        _ => vec![simple(x)],
    }
}

fn repeated(x: &Np) -> Arc<S> {
    let b = x.list("block");
    let e = b.get(1).map(|e| (x.names().first().copied(), block(e)));
    let attribute = super::name::name(&node_of(&x.c[0]).text());
    stmt(x.l, Sk::Repeated { attribute, b: block(&b[0]), e })
}

/// The part after `else`: a block, or another `if`.
fn otherwise(x: &Np) -> Body {
    if x.n == "block" { block(x) } else { vec![compound(x)] }
}

fn compound(h: &Np) -> Arc<S> {
    let l = h.l;
    match h.n {
        "let_stmt" => {
            let (v, end) = h.one("tail").map_or((None, End::None), |t| {
                let never: Use = &|_, _| unreachable!("a value for a `let` is taken apart in `body`");
                (Some(expr(node_of(&t.c[0]))), end_with(node_of(&t.c[1]), never))
            });
            stmt(l, Sk::Let { b: binding(h.the("binding")), t: h.one("type").cloned(), v, end })
        }
        "block" => stmt(l, Sk::Block(block(h))),
        "if_stmt" | "when_stmt" => conditional(h),
        "match_stmt" => matched(l, h.all(&["expr"]).map(expr).collect(), arms(h, &act), Match::Plain),
        "with_stmt" => {
            let one = |y: &Np| ((y.c.len() > 1).then(|| y.c[0].s()), expr(node_of(y.c.last().unwrap())));
            let guards = h.all(&["guard"]).map(one).collect();
            let bs = h.list("block");
            let name = h.names().first().copied();
            let scopes = |g: &(Option<Name>, Ep)| g.0.filter(|_| g.1.call().is_some_and(|c| matches!(c.0.k, K::Fld(_, "scope"))));
            let guards: Vec<_> = guards;
            let n = SCOPES.with_borrow_mut(|s| {
                let n = s.len();
                s.extend(guards.iter().filter_map(scopes));
                n
            });
            let b = block(&bs[0]);
            SCOPES.with_borrow_mut(|s| s.truncate(n));
            let e = bs.get(1).map(block).or_else(|| h.one("other").map(other));
            stmt(l, Sk::With { guards, b, e, name })
        }
        "return_stmt" => returned(h),
        "loop_stmt" => looped(h),
        n => panic!("line {l}: {n} is no statement"),
    }
}

fn conditional(h: &Np) -> Arc<S> {
    let l = h.l;
    let condition = h.one("condition");
    if let Some(condition) = condition.filter(|c| c.one("one_case").is_some()) {
        let bs: Vec<&Np> = h.all(&["block", "if_stmt"]).collect();
        return chosen(l, condition, block(bs[0]), &|| bs.get(1).map_or(vec![], |x| otherwise(x)));
    }
    let e = h.c.get(4).map(|x| otherwise(node_of(x)));
    let c = condition.map_or_else(|| expr(node_of(&h.c[1])), |c| expr(c.the("expr")));
    let a = block(node_of(&h.c[2]));
    stmt(l, Sk::If { c, a, e, when: h.n == "when_stmt" })
}

type Rows = (Vec<Vec<Deep>>, Body, usize);

fn arms(h: &Np, act: &dyn Fn(&Np) -> Body) -> Vec<Rows> {
    let (mut all, mut rows) = (vec![], vec![]);
    for y in h.c.iter().filter_map(X::node).filter(|y| y.n != "expr") {
        if y.n == "row" {
            rows.push(y.all(&["pattern"]).map(pattern).collect());
        } else {
            all.push((std::mem::take(&mut rows), act(y), y.l));
        }
    }
    all
}

fn returned(h: &Np) -> Arc<S> {
    let mut parts = None;
    match &h.c[1] {
        x if x.is(&[";"]) => {}
        X::N(t) if t.n == "tail" => {
            return with_tail(t, &|v, end| stmt(h.l, Sk::Return { v: Some(v), end, err: None, parts: None }));
        }
        // A name alone gives the part of that name.
        x => {
            let part = |n: Name, e: Option<&Np>| (n, e.map_or_else(|| made(h.l, K::Id(n)), expr));
            let mut all = vec![part(x.s(), h.one("expr"))];
            all.extend(h.all(&["given"]).map(|g| part(g.c[0].s(), g.one("expr"))));
            parts = Some(all);
        }
    }
    stmt(h.l, Sk::Return { v: None, end: End::None, err: None, parts })
}

fn looped(h: &Np) -> Arc<S> {
    let c = &h.c;
    let at = c.iter().position(|x| x.is(&["while", "for", "loop"])).unwrap();
    let kind = c[at].t();
    let first = h.one("expr").map(expr);
    let bs = h.list("block");
    let named = |x: &X| match x {
        x if x.is(&["_"]) => Bind::Skip,
        x => Bind::Name { n: x.s(), mutable: false, l: x.tok().unwrap().l },
    };
    let numbered = kind == "for" && c[at + 2].is(&[","]);
    let n = numbered.then(|| c[at + 1].s());
    let v = (kind == "for").then(|| named(&c[at + if numbered { 3 } else { 1 }]));
    let clauses = h.all(&["bounded", "invariant", "decreases"]).map(|y| (y.c[0].t(), expr(node_of(&y.c[1])))).collect();
    let c = if kind == "while" { first } else { None };
    let mut left: Vec<Ep> = vec![];
    if let Some(c) = &c {
        c.visit(&mut |x| {
            let K::Call(f, _) = &x.k else { return };
            let K::Fld(p, _) = &f.k else { return };
            let mut root = p;
            while let K::Fld(y, _) = &root.k {
                root = y;
            }
            if root.id().is_some() {
                left.push(made(x.l, K::Call(made(x.l, K::Fld(fresh(p), "left")), vec![])));
            }
        });
    }
    let (mut on, mut lanes) = (None, None);
    for e in h.all(&["expr"]).into_iter().filter(|_| kind == "for").map(expr) {
        match &e.k {
            K::Id(n) if *n == "lanes" => lanes = Some(None),
            K::Call(f, a) if f.id() == Some("lanes") && a.len() == 1 => lanes = Some(Some(a[0].1.clone())),
            _ => on = Some(e),
        }
    }
    let src = (kind == "for").then(|| source(h.the("source")));
    let down = h.c.iter().any(|x| x.is(&["backwards"]));
    let label = h.c[0].is(&["IDENT"]).then(|| h.c[0].s());
    let e = h.one("other").map(other);
    stmt(h.l, Sk::Loop(Loop { kind, label, clauses, b: block(&bs[0]), e, c, on, lanes, v, n, src, down, left }))
}

/// The same place once more, as expressions of their own.
fn fresh(p: &Ep) -> Ep {
    match &p.k {
        K::Fld(x, n) => made(p.l, K::Fld(fresh(x), *n)),
        K::Id(n) => made(p.l, K::Id(*n)),
        _ => unreachable!("a place of names"),
    }
}

/// The variables that a body only folds into, each by one operation: `total += e`, `most = most.max(e)`.
pub fn folds(b: &Body) -> std::collections::BTreeMap<Name, Name> {
    let (mut found, mut times) = (std::collections::BTreeMap::<Name, Name>::new(), std::collections::BTreeMap::<Name, i32>::new());
    let mut odd = std::collections::BTreeSet::new();
    let of = |e: &Ep| match &e.k {
        K::Un("*", a) => a.id(),
        _ => e.id(),
    };
    each(b, &mut |s| {
        for e in s.exprs() {
            e.visit(&mut |x| x.id().into_iter().for_each(|n| *times.entry(n).or_default() += 1));
        }
        let Sk::Assign { p, op, v, end } = &s.k else { return };
        let (Some(n), true) = (of(p), end.is_none()) else { return };
        let (op, seen) = match (&**op, &v.k) {
            ("+=" | "+%=" | "+|=" | "-=" | "-%=" | "*=" | "*%=" | "&=" | "|=" | "^=", _) => (op.trim_end_matches('='), 1),
            ("=", K::Call(f, a)) if a.len() == 1 => match &f.k {
                K::Fld(x, m) if of(x) == Some(n) && ["min", "max"].contains(m) => (&**m, 2),
                // A function of the program, whose order counts.
                K::Fld(x, m) if of(x) == Some(n) => (*m, 2),
                _ => return,
            },
            ("=", K::Call(f, a)) if a.len() == 2 && of(&a[0].1) == Some(n) => match f.id() {
                Some(m) => (m, 2),
                _ => return,
            },
            ("=", K::Call(f, a)) if a.len() == 3 && f.id() == Some("fma") && of(&a[2].1) == Some(n) => ("+", 2),
            _ => return,
        };
        // To take away is to add the opposite.
        let op = crate::base::name::name(match op { "-" => "+", "-%" => "+%", o => o });
        *times.entry(n).or_default() -= seen;
        if *found.entry(n).or_insert(op) != op {
            odd.insert(n);
        }
    });
    found.retain(|n, _| times[n] == 0 && !odd.contains(n));
    found
}

impl End {
    pub fn is_none(&self) -> bool {
        matches!(self, End::None)
    }
    fn expr(&self) -> Option<&Ep> {
        if let End::Val(e) = self { Some(e) } else { None }
    }
    fn body(&self) -> Option<&Body> {
        if let End::Block(_, b) | End::Arm(_, b) = self { Some(b) } else { None }
    }
}

impl S {
    /// The expressions that stand in it directly, the ones of a value behind `else` included.
    pub fn exprs(&self) -> Vec<&Ep> {
        match &self.k {
            Sk::Let { v, end, .. } => v.iter().chain(end.expr()).collect(),
            Sk::Assign { p, v, end, .. } => [p, v].into_iter().chain(end.expr()).collect(),
            Sk::Expr { e, end } => [e].into_iter().chain(end.expr()).collect(),
            Sk::Assert(e) | Sk::If { c: e, .. } | Sk::Match { e, .. } => vec![e],
            Sk::With { guards, .. } => guards.iter().map(|g| &g.1).collect(),
            Sk::Return { v, end, err, parts } => {
                let parts = parts.iter().flatten().map(|p| &p.1);
                v.iter().chain(end.expr()).chain(err).chain(parts).collect()
            }
            Sk::Loop(l) => {
                let clauses = l.clauses.iter().map(|c| &c.1);
                clauses.chain(&l.c).chain(&l.on).chain(l.lanes.iter().flatten()).chain(&l.src).collect()
            }
            Sk::Defer { .. } | Sk::Block(_) | Sk::Jump { .. } | Sk::Repeated { .. } => vec![],
        }
    }
    /// The blocks that stand in it directly.
    pub fn bodies(&self) -> Vec<&Body> {
        match &self.k {
            Sk::Let { end, .. } | Sk::Assign { end, .. } | Sk::Expr { end, .. } | Sk::Return { end, .. } => {
                end.body().into_iter().collect()
            }
            Sk::Defer { b, .. } | Sk::Block(b) => vec![b],
            Sk::If { a, e, .. } => [a].into_iter().chain(e).collect(),
            Sk::Match { arms, .. } => arms.iter().map(|a| &a.b).collect(),
            Sk::With { b, e, .. } => [b].into_iter().chain(e).collect(),
            Sk::Loop(l) => [&l.b].into_iter().chain(&l.e).collect(),
            Sk::Repeated { b, e, .. } => [b].into_iter().chain(e.iter().map(|e| &e.1)).collect(),
            Sk::Assert(_) | Sk::Jump { .. } => vec![],
        }
    }
    /// Walks this statement and all below it.
    pub fn visit<'a>(&'a self, f: &mut dyn FnMut(&'a S)) {
        f(self);
        self.bodies().into_iter().flatten().for_each(|s| s.visit(f));
    }
}

/// All statements of a block and below.
pub fn each<'a>(b: &'a Body, f: &mut dyn FnMut(&'a S)) {
    b.iter().for_each(|s| s.visit(f));
}

/// All expressions of a block and below.
pub fn each_expr<'a>(b: &'a Body, f: &mut dyn FnMut(&'a Ep)) {
    each(b, &mut |s| s.exprs().into_iter().for_each(|e| e.visit(f)));
}
