//! Walks over bodies: the text of an expression, the places that a body changes, the arrays that it indexes.
use crate::vc::fast::HashMap;
use super::prog::*;
use std::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};
pub type Path = Vec<Str>;

/// The key of a `when` condition: its text apart from a negation and whole parentheses,
/// so the same condition, and its negation, are one bool everywhere.
pub fn when_key(e: &E) -> (String, bool) {
    let mut t = txt(e);
    let mut neg = false;
    loop {
        if let Some(r) = t.strip_prefix('!') {
            neg = !neg;
            t = r.trim_start().to_string();
        } else if t.starts_with('(') && t.ends_with(')') && {
            let mut depth = 0i32;
            let mut whole = true;
            for (i, c) in t.chars().enumerate() {
                match c {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 && i + 1 < t.len() {
                            whole = false;
                        }
                    }
                    _ => {}
                }
            }
            whole && depth == 0
        } {
            t = t[1..t.len() - 1].to_string();
        } else {
            break;
        }
    }
    (t, neg)
}
pub fn txt(e: &E) -> String {
    match &e.k {
        K::Lit(_, s, _) => s.to_string(),
        K::Id(n) => n.to_string(),
        K::Dot(n) => format!(".{n}"),
        K::Fld(a, n) => format!("{}.{n}", txt(a)),
        K::Idx(a, i) => format!("{}[{}]", txt(a), txt(i)),
        K::Rng(o, a, b) => format!("{} {o} {}", txt(a), txt(b)),
        K::Bin(o, a, b) => format!("({} {o} {})", txt(a), txt(b)),
        K::Un(o, a) => format!("{o}{}", txt(a)),
        K::Call(c) => format!("{}({})", txt(&c.f), c.a.iter().map(|x| txt(&x.1)).collect::<Vec<_>>().join(", ")),
        K::Quant(f, v, r, b) => {
            format!("{} {} in {}: {}", if *f { "forall" } else { "exists" }, v.join(","), txt(r), txt(b))
        }
        K::Sum(n, r, b) => format!("sum_of({n} in {}: {})", txt(r), txt(b)),
        K::As(a, t) => format!("{} as {t}", txt(a)),
        K::Gen(a, _) | K::Try(a) => txt(a),
        K::Arr(_) => "arr".into(),
        K::Rep(..) => "rep".into(),
        K::Idxn(..) => "idxn".into(),
        K::Uninit => "uninit".into(),
        K::Orelse(..) => "orelse".into(),
        K::Lend(..) => "lend".into(),
    }
}
pub fn path(e: &E) -> Option<Path> {
    let on = |a: &E, s: &str| {
        path(a).map(|mut p| {
            p.push(s.into());
            p
        })
    };
    match &e.k {
        K::Id(n) => Some(vec![n.clone()]),
        K::Un(o, a) if matches!(&**o, "*" | "&mut" | "&") => path(a),
        K::Fld(a, n) => on(a, n),
        K::Idx(a, _) => on(a, "[]"),
        K::Call(Call { recv: Some(r), .. }) => path(r),
        K::Gen(a, _) | K::Try(a) => path(a),
        _ => None,
    }
}
pub fn cut(p: &[Str]) -> Path {
    match p.iter().position(|x| &**x == "[]") {
        Some(i) => p[..=i].to_vec(),
        None => p.to_vec(),
    }
}
pub enum At<'a> {
    E(&'a Ex),
    S(&'a S),
}
pub fn walk_e(e: &Ex, f: &mut dyn FnMut(At)) {
    f(At::E(e));
    let mut v: Vec<&Ex> = vec![];
    match &e.k {
        K::Arr(x) => v.extend(x),
        K::Rep(a, b)
        | K::Bin(_, a, b)
        | K::Rng(_, a, b)
        | K::Idx(a, b)
        | K::Orelse(a, b)
        | K::Quant(_, _, a, b)
        | K::Sum(_, a, b) => v.extend([a, b]),
        K::Un(_, a) | K::As(a, _) | K::Gen(a, _) | K::Fld(a, _) | K::Try(a) => v.push(a),
        K::Idxn(a, x) => {
            v.push(a);
            v.extend(x)
        }
        K::Lend(a, b, c) => v.extend([a, b, c]),
        K::Call(c) => {
            v.push(&c.f);
            v.extend(c.a.iter().map(|x| &x.1))
        }
        _ => {}
    }
    for x in v {
        walk_e(x, f);
    }
}
fn walk_end(e: &End, f: &mut dyn FnMut(At)) {
    match e {
        End::None => {}
        End::Val(x) => walk_e(x, f),
        End::Block(_, b) => walk(b, f),
    }
}
pub fn walk(b: &[S], f: &mut dyn FnMut(At)) {
    for s in b {
        f(At::S(s));
        match &s.k {
            Sk::Let(_, _, v, e) => {
                if let Some(v) = v {
                    walk_e(v, f)
                }
                walk_end(e, f)
            }
            Sk::Assign(p, _, v, e) => {
                walk_e(p, f);
                walk_e(v, f);
                walk_end(e, f)
            }
            Sk::Expr(x, e) => {
                walk_e(x, f);
                walk_end(e, f)
            }
            Sk::Assert(e) => walk_e(e, f),
            Sk::Defer(b, _) | Sk::Block(b) => walk(b, f),
            Sk::Return(v, e, r, p) => {
                for x in v.iter().chain(r) {
                    walk_e(x, f)
                }
                walk_end(e, f);
                for (_, x) in p.iter().flatten() {
                    walk_e(x, f)
                }
            }
            Sk::Break(_) | Sk::Continue(_) => {}
            Sk::If(c, a, e) => {
                walk_e(c, f);
                walk(a, f);
                if let Some(e) = e {
                    walk(e, f)
                }
            }
            Sk::When(_, a, e) => {
                walk(a, f);
                if let Some(e) = e {
                    walk(e, f)
                }
            }
            Sk::Match(e, arms) => {
                walk_e(e, f);
                for a in arms {
                    walk(&a.1, f)
                }
            }
            Sk::With(g, b, e) => {
                for (_, x) in g {
                    walk_e(x, f)
                }
                walk(b, f);
                if let Some(e) = e {
                    walk(e, f)
                }
            }
            Sk::Loop(l) => {
                for (_, x) in &l.cl {
                    walk_e(x, f)
                }
                walk(&l.b, f);
                if let Some(e) = &l.e {
                    walk(e, f)
                }
                for x in l.c.iter().chain(&l.src) {
                    walk_e(x, f)
                }
            }
        }
    }
}
/// the arrays read or written at an index
pub fn idxs_e(e: &Ex, o: &mut Vec<Ex>) {
    walk_e(e, &mut |x| {
        if let At::E(e) = x {
            if let K::Idx(_, i) = &e.k {
                if !matches!(i.k, K::Rng(..)) {
                    o.push(e.clone());
                }
            }
        }
    });
}
pub fn idxs(b: &[S]) -> Vec<Ex> {
    let mut o = vec![];
    walk(b, &mut |x| {
        if let At::E(e) = x {
            if let K::Idx(_, i) = &e.k {
                if !matches!(i.k, K::Rng(..)) {
                    o.push(e.clone());
                }
            }
        }
    });
    o
}
pub const SIZES: [(&str, &[&str]); 6] = [
    ("pages", &["len", "count"]),
    ("unwritten", &["len", "count"]),
    ("offsets", &["blocks"]),
    ("view", &["extents"]),
    ("block", &["size", "unit"]),
    ("scene", &["rooms", "places", "triangles"]),
];
pub fn sizes(n: &str) -> &'static [&'static str] {
    SIZES.iter().find(|x| x.0 == n).map_or(&[], |x| x.1)
}
/// the reference reaches contents whose size is fixed: the name of the type
pub fn content(t: &Ty) -> Option<Str> {
    if let Tk::R(_, x) | Tk::A(_, x) = &**t {
        inner(x)
    } else {
        None
    }
}
/// The type behind `content`, for a lookup by its declaration.
pub fn content_ty(t: &Ty) -> Option<Ty> {
    fn deep(t: &Ty) -> Option<Ty> {
        match &**t {
            Tk::S(_) | Tk::A(..) => Some(named("slice")),
            Tk::N(n, a, ..) => {
                if !sizes(n).is_empty() {
                    Some(t.clone())
                } else if matches!(&**n, "own" | "lent" | "common" | "secret") && !a.is_empty() && !matches!(*a[0], Tk::A(..)) {
                    deep(&a[0])
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    if let Tk::R(_, x) | Tk::A(_, x) = &**t { deep(x) } else { None }
}
fn inner(t: &Ty) -> Option<Str> {
    match &**t {
        Tk::S(_) | Tk::A(..) => Some("slice".into()),
        Tk::N(n, a, ..) => {
            if !sizes(n).is_empty() {
                Some(n.clone())
            } else if matches!(&**n, "own" | "lent" | "common" | "secret")
                && !a.is_empty()
                && !matches!(*a[0], Tk::A(..))
            {
                inner(&a[0])
            } else {
                None
            }
        }
        _ => None,
    }
}
pub fn is_mut(t: &Ty) -> bool {
    matches!(&**t, Tk::R(m, _) if matches!(&**m, "mut" | "out"))
}
fn mode(t: &Ty) -> &str {
    if let Tk::R(m, _) = &**t {
        m
    } else {
        "-"
    }
}
pub type Mods = BTreeMap<Path, Option<Ty>>;
pub type Set = BTreeMap<usize, BTreeSet<Path>>;
#[derive(Default)]
pub struct Sets {
    m: HashMap<usize, Rc<Set>>,
}
/// A `&mut`, or a value that holds one, that gets another name is written through that name.
fn handed<'a>(p: &Prog, e: &'a Ex) -> impl Iterator<Item = &'a Ex> {
    Some(e).filter(|e| e.ty.as_ref().is_some_and(|t| !targets(p, t, 0).is_empty())).into_iter()
}
impl Sets {
    pub fn local(p: &Prog, d: usize) -> bool {
        let d = p.d(d);
        d.body.is_some() && !d.public && d.imp.is_none() && !p.m(d.m).std
    }
    /// The places that a body changes.
    pub fn mods(&mut self, p: &Prog, b: &[S]) -> Mods {
        self.places(p, b, true)
    }
    /// The places that a body lends for writing.
    pub fn lent(&mut self, p: &Prog, b: &[S]) -> Mods {
        self.places(p, b, false)
    }
    fn places(&mut self, p: &Prog, b: &[S], assigned: bool) -> Mods {
        let mut v: Mods = BTreeMap::new();
        let el: BTreeSet<Path> = [vec!["[]".into()]].into();
        let all: BTreeSet<Path> = [vec![]].into();
        let mut put = |e: &E, more: &BTreeSet<Path>, set: bool| {
            if let Some(q) = path(e) {
                for m in more {
                    let mut k = q.clone();
                    k.extend(m.iter().cloned());
                    let t = if m.is_empty() { e.ty.clone() } else { None };
                    // Written through a borrow, or, said by its type, another borrow from now on.
                    let t = if set { t } else { t.map(|t| if let Tk::R(_, x) = &*t { x.clone() } else { t }) };
                    let old = v.entry(cut(&k)).or_insert(None);
                    if !matches!(old.as_deref(), Some(Tk::R(..))) {
                        *old = t;
                    }
                }
            }
        };
        walk(b, &mut |x| match x {
            At::S(S { k: Sk::Assign(x, _, y, _), .. }) => {
                if assigned {
                    put(x, &all, true);
                }
                handed(p, y).for_each(|y| put(y, &all, false));
            }
            At::S(S { k: Sk::Let(_, _, Some(x), _) | Sk::Match(x, _) | Sk::When(x, ..), .. }) => {
                handed(p, x).for_each(|x| put(x, &all, false));
            }
            At::S(S { k: Sk::Loop(Loop { kind, src: Some(s), .. }), .. })
                if &**kind == "for"
                    && !matches!(s.k, K::Rng(..))
                    && s.ty.as_ref().map_or(false, |t| mode(t) == "mut") =>
            {
                put(s, &el, false)
            }
            At::E(e) => match &e.k {
                K::Call(Call { fun: Some(g), a, recv, b, .. }) if p.d(*g).sig.is_some() => {
                    let ps = &p.d(*g).sig.as_ref().expect("signature").0;
                    let me = recv.is_some() && ps.first().map_or(false, |x| &*x.0 == "self");
                    let mm = if Self::local(p, *g) { Some(self.of(p, *g)) } else { None };
                    if me && mode(&ps[0].1) == "mut" {
                        let r = recv.as_ref().expect("receiver");
                        match mm.as_ref().and_then(|m| m.get(&0)) {
                            Some(m) => put(r, m, false),
                            None => put(r, if content(&ps[0].1).is_some() { &el } else { &all }, false),
                        }
                    }
                    let q = &ps[me as usize..];
                    for (i, (n, x)) in a.iter().enumerate() {
                        let t = match n {
                            Some(n) => q.iter().find(|y| y.0 == *n),
                            None => q.get(i),
                        }
                        .map(|y| &y.1);
                        if let Some(t) = t {
                            if is_mut(t) {
                                put(x, if content(&p.subst(t, b)).is_some() { &el } else { &all }, false)
                            }
                        }
                    }
                }
                K::Un(o, x) if matches!(&**o, "&mut" | "&out") => put(x, &all, false),
                // A `&mut` that becomes a part of a value is written through it.
                K::Call(Call { fun: None, a, .. }) => {
                    a.iter().flat_map(|x| handed(p, &x.1)).for_each(|x| put(x, &all, false));
                }
                K::Arr(a) => a.iter().flat_map(|x| handed(p, x)).for_each(|x| put(x, &all, false)),
                _ => {}
            },
            _ => {}
        });
        let ks: Vec<Path> = v.keys().filter(|p| v.keys().any(|q| p != &q && p.starts_with(q))).cloned().collect();
        for k in ks {
            v.remove(&k);
        }
        v
    }
    /// places behind the parameters that the body of a function changes
    pub fn of(&mut self, p: &Prog, d: usize) -> Rc<Set> {
        if let Some(r) = self.m.get(&d) {
            return r.clone();
        }
        let f = p.d(d);
        let ps = &f.sig.as_ref().expect("signature").0;
        let Some(b) = &f.body else { return Rc::default() };
        self.m.insert(d, Rc::new(ps.iter().enumerate().map(|(i, _)| (i, [vec![]].into())).collect()));
        let v = self.mods(p, b);
        let mut r: Set = ps
            .iter()
            .enumerate()
            .map(|(i, (n, _))| (i, v.keys().filter(|q| q[0] == *n).map(|q| q[1..].to_vec()).collect()))
            .collect();
        walk(b, &mut |x| {
            if let At::S(S { k: Sk::Let(_, _, Some(e), _), .. }) = x {
                if e.ty.as_ref().map_or(false, |t| mode(t) == "mut") {
                    if let Some(q) = path(e) {
                        for (i, (n, _)) in ps.iter().enumerate() {
                            if q[0] == *n {
                                r.get_mut(&i).expect("parameter").insert(cut(&q)[1..].to_vec());
                            }
                        }
                    }
                }
            }
        });
        let r = Rc::new(r);
        self.m.insert(d, r.clone());
        r
    }
}
/// lets, ifs, matches and returns only, a return on every way
pub fn flat(b: &[S]) -> bool {
    fn ok(b: &[S]) -> bool {
        b.iter().all(|x| match &x.k {
            Sk::Return(v, e, ..) => v.is_some() && matches!(e, End::None),
            Sk::Let(_, _, v, e) => v.is_some() && matches!(e, End::None),
            Sk::If(_, a, e) => ok(a) && e.as_ref().map_or(true, |e| ok(e)),
            Sk::Match(_, arms) => arms.iter().all(|a| ok(&a.1)),
            _ => false,
        })
    }
    fn ends(b: &[S]) -> bool {
        match b.last().map(|x| &x.k) {
            Some(Sk::Return(..)) => true,
            Some(Sk::If(_, a, Some(e))) => ends(a) && ends(e),
            Some(Sk::Match(_, arms)) => arms.iter().all(|a| ends(&a.1)),
            _ => false,
        }
    }
    ok(b) && ends(b)
}
/// Does the body call the function itself?
pub fn calls(b: &[S], f: usize) -> bool {
    let mut r = false;
    walk(b, &mut |x| r |= matches!(x, At::E(e) if matches!(&e.k, K::Call(c) if c.fun == Some(f))));
    r
}
pub fn has_loop(b: &[S]) -> bool {
    let mut r = false;
    walk(b, &mut |x| {
        if let At::S(S { k: Sk::Loop(_), .. }) = x {
            r = true
        }
    });
    r
}

/// The types that the `&mut` in a type reach.
pub fn targets(p: &Prog, t: &Ty, depth: usize) -> Vec<Ty> {
    let parts = |ts: Vec<Ty>| ts.iter().flat_map(|t| targets(p, t, depth + 1)).collect();
    match &**t {
        _ if depth > 4 => vec![],
        Tk::R(m, x) if matches!(&**m, "mut" | "out") => vec![x.clone()],
        Tk::S(x) | Tk::A(_, x) => targets(p, x, depth + 1),
        Tk::Tup(f) => parts(f.iter().map(|x| x.1.clone()).collect()),
        Tk::N(..) => parts(members(p, t)),
        _ => vec![],
    }
}
/// The types of the fields of a record or a union that lies open.
fn members(p: &Prog, t: &Ty) -> Vec<Ty> {
    let Some(d) = tdecl(t).map(|d| p.d(d)) else { return vec![] };
    if !matches!(&*d.kind, "record" | "union") {
        return vec![];
    }
    let b = d.gens.iter().map(|g| g.0.clone()).zip(targs(t).iter().cloned()).collect();
    let fields = d.fields.iter().chain(d.cases.iter().flat_map(|c| &c.1));
    fields.map(|f| p.subst(&f.1, &b)).collect()
}
pub fn same_type(a: &Ty, b: &Ty) -> bool {
    let (a, b) = (plain(a), plain(b));
    show(&a) == show(&b) && tdecl(&a) == tdecl(&b)
}
/// Has the type a part of the other one? Unknown insides count as one.
pub fn contains_type(p: &Prog, t: &Ty, r: &Ty, depth: usize) -> bool {
    let one = |x: &Ty| same_type(x, r) || contains_type(p, x, r, depth + 1);
    match &**t {
        _ if depth > 5 => true,
        Tk::R(_, x) | Tk::S(x) | Tk::A(_, x) | Tk::D(x) => {
            one(x) || matches!(&**r, Tk::S(y) | Tk::A(_, y) if same_type(x, y))
        }
        Tk::Tup(f) => f.iter().any(|x| one(&x.1)),
        Tk::N(n, a, ..) => {
            if is_int(n) || is_float(n) || matches!(&**n, "bool" | "unit") {
                return false;
            }
            let inside = members(p, t);
            a.iter().any(one) || inside.iter().any(one) || inside.is_empty() && a.is_empty()
        }
        Tk::C(_) => false,
        Tk::G(_) => false,
        _ => true,
    }
}
/// Reads the clause nothing that the types reach? The name of a source serves only on the way to another part.
pub fn apart_from(p: &Prog, e: &Ex, reached: &[Ty]) -> bool {
    let touched = |e: &Ex| {
        let one = |t: &Ty| reached.iter().any(|r| same_type(r, t) || contains_type(p, &deref(t), r, 0));
        e.ty.as_ref().is_none_or(|t| !matches!(&**t, Tk::Lit) && one(&deref(t)))
    };
    let all = |xs: &[&Ex]| xs.iter().all(|x| apart_from(p, x, reached));
    match &e.k {
        K::Lit(..) | K::Dot(_) => true,
        K::Id(_) => !touched(e),
        K::Fld(a, _) => !touched(e) && way(p, a, reached),
        K::Un(_, a) | K::As(a, _) => all(&[a]),
        K::Bin(_, a, b) | K::Rng(_, a, b) => all(&[a, b]),
        K::Quant(_, _, a, b) => all(&[a, b]),
        K::Call(c) if matches!(&c.f.k, K::Id(n) if &**n == "old") => c.a.iter().all(|x| apart_from(p, &x.1, reached)),
        _ => false,
    }
}
fn way(p: &Prog, e: &Ex, reached: &[Ty]) -> bool {
    match &e.k {
        K::Id(_) => true,
        K::Fld(a, _) | K::Un(_, a) => way(p, a, reached),
        K::Idx(a, i) => way(p, a, reached) && apart_from(p, i, reached),
        K::Call(c) if matches!(&c.f.k, K::Id(n) if &**n == "old") => c.a.iter().all(|x| way(p, &x.1, reached)),
        _ => false,
    }
}
/// Does `b` name the record `n` only where nobody else can reach its atomics afterwards: as the place of their operations,
/// to read a value out of it, and whole where it is handed on for good or for writing? `at` is one of these places.
/// Every other use, a borrow, a loan, passes that run at the same time, counts as another owner.
pub fn undivided(p: &Prog, b: &[S], n: &str, at: &Ex) -> bool {
    fn root(e: &Ex) -> &Ex {
        match &e.k {
            K::Fld(a, _) | K::Idx(a, _) => root(a),
            _ => e,
        }
    }
    let is = |e: &Ex| matches!(&e.k, K::Id(x) if **x == *n);
    let (mut bare, mut given, mut below, mut divided, mut found) = (0, 0, 0, false, false);
    walk(b, &mut |a| match a {
        At::E(e) => match &e.k {
            K::Id(_) => bare += is(e) as i32,
            K::Fld(a, _) | K::Idx(a, _) => {
                below += is(a) as i32;
                found |= e.l == at.l && txt(e) == txt(at);
            }
            K::Un(_, a) | K::Lend(a, ..) => divided |= is(root(a)) && !matches!(&e.k, K::Un(o, _) if matches!(&**o, "-" | "!" | "~")),
            K::Call(c) => {
                let d = c.fun.map(|f| p.d(f));
                if let Some(r) = c.recv.as_ref().filter(|r| is(root(r))) {
                    let own = d.and_then(|d| d.sig.as_ref()?.0.first().map(|x| !matches!(&*x.1, Tk::R(..)) || is_mut(&x.1)));
                    divided |= own != Some(true) && d.is_none_or(|d| &*d.owner != "atomic");
                }
            }
            _ => {}
        },
        At::S(s) => match &s.k {
            Sk::Return(v, _, r, more) => {
                let all = v.iter().chain(r).chain(more.iter().flatten().map(|x| &x.1));
                given += all.map(|x| if let K::Arr(x) = &x.k { x.iter().filter(|x| is(x)).count() } else { is(x) as usize }).sum::<usize>() as i32
            }
            Sk::Loop(l) if l.meets != Meets::None => walk(&l.b, &mut |a| {
                if let At::E(e) = a {
                    divided |= is(e)
                }
            }),
            _ => {}
        },
    });
    found && !divided && bare == below + given
}
