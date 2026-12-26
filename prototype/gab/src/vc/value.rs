//! Values of a run with unknowns, and the state at one place of a body.
use crate::vc::fast::HashMap;
use super::{prog::*, term::*, run::Vc};
use std::{
    cell::{OnceCell, Cell, RefCell},
    collections::BTreeMap,
    rc::Rc,
};
pub type R<X> = Result<X, String>;
pub type Ft = Rc<Vec<(Str, Option<Ty>)>>;
#[derive(Clone, PartialEq)]
pub enum Step {
    F(Str),
    I(T),
    /// The part of an array from there on, of that length.
    S(T, T),
    /// The part of `unwritten` memory that holds values: what `filled` and `filled_mut` give.
    W,
    /// A field of a case of a union: the case and the field.
    P(Str, Str),
}
#[derive(Clone)]
pub enum Val {
    T(T),
    Obj(T, Option<Ty>),
    Rec(Rc<Rec>),
    Uni(Rc<Uni>),
    Arr(Rc<Arr>),
    Ref(Str, Rc<Vec<Step>>),
}
/// Whether the invariants inside a value hold: by the way it was made, or since they were asked on a path. Values are
/// shared between paths, so what one path has asked counts only where its conditions stand.
#[derive(Clone)]
pub struct Clean {
    made: Cell<bool>,
    asked: RefCell<Option<Vec<T>>>,
}
impl Clean {
    pub fn new(made: bool) -> Clean {
        Clean { made: Cell::new(made), asked: RefCell::default() }
    }
    pub fn get(&self) -> bool {
        self.made.get()
    }
    pub fn set(&self, made: bool) {
        self.made.set(made);
    }
    pub fn here(&self, st: &St) -> bool {
        self.made.get() || self.asked.borrow().as_ref().is_some_and(|p| st.pc.starts_with(p))
    }
    pub fn asked(&self, st: &St) {
        *self.asked.borrow_mut() = Some(st.pc.clone());
    }
}
pub type Rg = Rc<dyn Fn(&mut Vc, &str) -> R<Val>>;
pub struct Rec {
    pub ty: Option<Ty>,
    pub ft: Ft,
    pub g: Rg,
    pub m: RefCell<BTreeMap<Str, Val>>,
    pub clean: Clean,
    pub base: Option<Rc<Rec>>,
    pub pick: Pick,
}
/// The two values this one was chosen from behind a branch, and the condition of the first.
pub type Pick = OnceCell<(T, Val, Val)>;
pub type Ug = Rc<dyn Fn(&mut Vc, &str, &str) -> R<Val>>;
pub struct Uni {
    pub ty: Option<Ty>,
    pub tag: T,
    pub g: Ug,
    pub m: RefCell<HashMap<(Str, Str), Val>>,
    /// No invariant inside is owed: every part holds what its type says.
    pub clean: Clean,
    pub pick: Pick,
}
pub type Ag = Rc<dyn Fn(&mut Vc, T) -> R<Val>>;
pub enum Of {
    Plain,
    Store(Rc<Arr>, T, Val),
    Choice(T, Rc<Arr>, Rc<Arr>),
}
pub struct Arr {
    pub ety: Option<Ty>,
    pub len: T,
    pub g: Ag,
    pub base: String,
    pub of: Of,
    pub m: RefCell<HashMap<T, Val>>,
    /// No invariant inside is owed: every element holds what its type says.
    pub clean: Clean,
    /// The indices whose elements are owed, where they can be named.
    pub dirty: RefCell<Vec<T>>,
    /// The whole array is owed, where the changed indices cannot be named.
    pub all: Cell<bool>,
}
/// Whether nothing inside a value is owed. A borrow is owed what it points to.
pub fn clean_top(v: &Val) -> bool {
    match v {
        Val::Rec(r) => r.clean.get(),
        Val::Uni(u) => u.clean.get(),
        Val::Arr(a) => a.clean.get(),
        Val::Ref(..) => false,
        _ => true,
    }
}
/// The same on this path, where some of it may have been asked.
pub fn clean_here(v: &Val, st: &St) -> bool {
    match v {
        Val::Rec(r) => r.clean.here(st),
        Val::Uni(u) => u.clean.here(st),
        Val::Arr(a) => a.clean.here(st),
        _ => clean_top(v),
    }
}
impl Rec {
    pub fn new(ty: Option<Ty>, ft: Ft, clean: bool, g: Rg) -> Rc<Rec> {
        Rc::new(Rec { ty, ft, g, m: RefCell::default(), clean: Clean::new(clean), base: None, pick: Pick::new() })
    }
    pub fn f(&self, vc: &mut Vc, n: &str) -> R<Val> {
        if let Some(v) = self.m.borrow().get(n) {
            return Ok(v.clone());
        }
        let v = (self.g)(vc, n)?;
        self.m.borrow_mut().insert(n.into(), v.clone());
        Ok(v)
    }
    pub fn has(&self, n: &str) -> bool {
        self.ft.iter().any(|x| *x.0 == *n)
    }
    pub fn t(&self, n: &str) -> Option<Ty> {
        self.ft.iter().find(|x| *x.0 == *n).and_then(|x| x.1.clone())
    }
    pub fn set(self: &Rc<Rec>, n: &str, v: Val) -> Rc<Rec> {
        let s = self.clone();
        let r = Rec {
            ty: self.ty.clone(),
            ft: self.ft.clone(),
            g: Rc::new(move |vc, n| s.f(vc, n)),
            m: RefCell::default(),
            clean: Clean::new(false),
            base: self.base.clone(),
            pick: Pick::new(),
        };
        r.m.borrow_mut().insert(n.into(), v);
        Rc::new(r)
    }
}
/// a record made of given values
pub fn made(ty: Option<Ty>, v: Vec<(Str, Val)>) -> Rc<Rec> {
    let clean = v.iter().all(|x| clean_top(&x.1));
    let ft = Rc::new(v.iter().map(|x| (x.0.clone(), None)).collect());
    let r = Rec::new(ty, ft, clean, Rc::new(|_, n| Err(format!("field {n}"))));
    r.m.borrow_mut().extend(v);
    r
}
impl Uni {
    pub fn new(ty: Option<Ty>, tag: T, g: Ug) -> Rc<Uni> {
        Rc::new(Uni { ty, tag, g, m: RefCell::default(), clean: Clean::new(true), pick: Pick::new() })
    }
    /// The same value with one part of one case another: owed where the new part is.
    pub fn store(self: &Rc<Uni>, c: &str, f: &str, v: Val) -> Rc<Uni> {
        let (s, w) = (self.clone(), v.clone());
        let cn: (Str, Str) = (c.into(), f.into());
        let u = Uni::new(
            self.ty.clone(),
            self.tag,
            Rc::new(move |vc, a, b| {
                if (a, b) == (&cn.0, &cn.1) { Ok(w.clone()) } else { s.p(vc, a, b) }
            }),
        );
        if !clean_top(&v) {
            u.clean.set(false);
        } else {
            u.clean.set(self.clean.get());
        }
        u
    }
    pub fn p(&self, vc: &mut Vc, c: &str, f: &str) -> R<Val> {
        let k: (Str, Str) = (c.into(), f.into());
        if let Some(v) = self.m.borrow().get(&k) {
            return Ok(v.clone());
        }
        let v = (self.g)(vc, c, f)?;
        self.m.borrow_mut().insert(k, v.clone());
        Ok(v)
    }
}
impl Arr {
    pub fn new(ety: Option<Ty>, len: T, base: Option<String>, g: Ag) -> Rc<Arr> {
        Self::of(ety, len, base, g, Of::Plain)
    }
    fn of(ety: Option<Ty>, len: T, base: Option<String>, g: Ag, of: Of) -> Rc<Arr> {
        Rc::new(Arr {
            ety,
            len,
            g,
            base: base.unwrap_or_else(|| format!("arr!{}", number())),
            of,
            m: RefCell::default(),
            clean: Clean::new(true),
            dirty: RefCell::default(),
            all: Cell::new(false),
        })
    }
    /// What is owed inside this array: the indices, or the whole where `all`.
    pub fn owed(&self, dirty: Vec<T>, all: bool) {
        if all || !dirty.is_empty() {
            self.clean.set(false);
        }
        self.all.set(all);
        self.dirty.borrow_mut().extend(dirty);
    }
    pub fn get(&self, vc: &mut Vc, i: T) -> R<Val> {
        if let Some(v) = self.m.borrow().get(&i) {
            return Ok(v.clone());
        }
        let v = (self.g)(vc, i)?;
        self.m.borrow_mut().insert(i, v.clone());
        Ok(v)
    }
    pub fn store(self: &Rc<Arr>, k: T, v: Val) -> Rc<Arr> {
        let (s, w) = (self.clone(), v.clone());
        let a = Self::of(
            self.ety.clone(),
            self.len,
            None,
            Rc::new(move |vc, i| {
                if i == k {
                    Ok(w.clone())
                } else {
                    let o = s.get(vc, i)?;
                    choose(vc, eq(i, k), &w, &o)
                }
            }),
            Of::Store(self.clone(), k, v.clone()),
        );
        if clean_top(&v) {
            a.clean.set(self.clean.get());
            a.all.set(self.all.get());
            a.dirty.borrow_mut().extend(self.dirty.borrow().iter().copied());
        } else {
            a.owed({
                let mut d = self.dirty.borrow().clone();
                d.push(k);
                d
            }, self.all.get());
        }
        a
    }
}
pub fn same(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::T(x), Val::T(y)) => x == y,
        (Val::Obj(x, _), Val::Obj(y, _)) => x == y,
        (Val::Rec(x), Val::Rec(y)) => Rc::ptr_eq(x, y),
        (Val::Uni(x), Val::Uni(y)) => Rc::ptr_eq(x, y),
        (Val::Arr(x), Val::Arr(y)) => Rc::ptr_eq(x, y),
        (Val::Ref(r, c), Val::Ref(s, d)) => r == s && c == d,
        _ => false,
    }
}
/// two values that one choice can join
pub fn alike(a: &Val, b: &Val) -> bool {
    same(a, b)
        || match (a, b) {
            (Val::T(x), Val::T(y)) => sort(*x) == sort(*y),
            (Val::Obj(..), Val::Obj(..)) | (Val::Arr(_), Val::Arr(_)) => true,
            (Val::Uni(x), Val::Uni(y)) => x.ty == y.ty,
            (Val::Rec(x), Val::Rec(y)) => {
                x.ft.len() == y.ft.len() && x.ft.iter().zip(y.ft.iter()).all(|(p, q)| p.0 == q.0)
            }
            _ => false,
        }
}
pub fn choose(vc: &mut Vc, c: T, a: &Val, b: &Val) -> R<Val> {
    if same(a, b) || is_true(c) {
        return Ok(a.clone());
    }
    if is_false(c) {
        return Ok(b.clone());
    }
    Ok(match (a, b) {
        (Val::T(x), Val::T(y)) if sort(*x) == sort(*y) => Val::T(ite(c, *x, *y)),
        (Val::Obj(x, t), Val::Obj(y, _)) => Val::Obj(ite(c, *x, *y), t.clone()),
        (Val::Rec(x), Val::Rec(y)) => {
            let (p, q) = (x.clone(), y.clone());
            let r = Rec {
                ty: x.ty.clone(),
                ft: x.ft.clone(),
                clean: Clean::new(x.clean.get() && y.clean.get()),
                base: x.base.clone(),
                pick: Pick::from((c, a.clone(), b.clone())),
                m: RefCell::default(),
                g: Rc::new(move |vc, n| {
                    let (a, b) = (p.f(vc, n)?, q.f(vc, n)?);
                    choose(vc, c, &a, &b)
                }),
            };
            Val::Rec(Rc::new(r))
        }
        (Val::Uni(x), Val::Uni(y)) => {
            let (p, q) = (x.clone(), y.clone());
            let u = Uni::new(
                x.ty.clone(),
                ite(c, x.tag, y.tag),
                Rc::new(move |vc, k, f| {
                    let (a, b) = (p.p(vc, k, f)?, q.p(vc, k, f)?);
                    choose(vc, c, &a, &b)
                }),
            );
            u.clean.set(x.clean.get() && y.clean.get());
            let _ = u.pick.set((c, a.clone(), b.clone()));
            Val::Uni(u)
        }
        (Val::Arr(x), Val::Arr(y)) => {
            let (p, q) = (x.clone(), y.clone());
            let a = Arr::of(
                x.ety.clone(),
                ite(c, x.len, y.len),
                None,
                Rc::new(move |vc, i| {
                    let (a, b) = (p.get(vc, i)?, q.get(vc, i)?);
                    choose(vc, c, &a, &b)
                }),
                Of::Choice(c, x.clone(), y.clone()),
            );
            let mut d = x.dirty.borrow().clone();
            d.extend(y.dirty.borrow().iter().copied());
            a.owed(d, x.all.get() || y.all.get());
            if x.clean.get() && y.clean.get() {
                a.clean.set(true);
                a.all.set(false);
            }
            Val::Arr(a)
        }
        (Val::T(_), Val::T(_)) => vc.unknown(),
        // A part a case has not is an unknown of no sort; the choice still holds the typed side's value on its way.
        (Val::T(x), Val::Obj(..)) => Val::T(ite(c, *x, fresh("v", sort(*x)))),
        (Val::Obj(..), Val::T(y)) => Val::T(ite(c, fresh("v", sort(*y)), *y)),
        _ if matches!(a, Val::T(_) | Val::Obj(..)) => b.clone(),
        _ => a.clone(),
    })
}
/// where names and numbers without a value are looked up
#[derive(Clone)]
pub struct Cx {
    pub gen: Rc<HashMap<Str, T>>,
    pub m: usize,
}
#[derive(Clone)]
pub struct St {
    pub env: BTreeMap<Str, Val>,
    pub rec: Option<Rc<Rec>>,
    pub ty: HashMap<Str, Option<Ty>>,
    pub cx: Cx,
    pub pc: Vec<T>,
    pub old: Option<Rc<St>>,
    pub res: Option<Val>,
    pub err: Option<Val>,
    pub clause: bool,
    pub guards: Vec<Str>,
    pub fns: HashMap<Str, usize>,
    pub tb: Bind,
    /// The bounds of the type parameters whose names a type in this state may carry.
    pub gb: HashMap<Str, Vec<Str>>,
}
impl St {
    pub fn new(m: usize) -> St {
        St {
            env: BTreeMap::new(),
            rec: None,
            ty: HashMap::default(),
            cx: Cx { gen: Rc::default(), m },
            pc: vec![],
            old: None,
            res: None,
            err: None,
            clause: false,
            guards: vec![],
            fns: HashMap::default(),
            tb: HashMap::default(),
            gb: HashMap::default(),
        }
    }
    pub fn clause(&self) -> St {
        let mut s = self.clone();
        s.clause = true;
        s
    }
    pub fn gen(&mut self, n: &str, v: T) {
        Rc::make_mut(&mut self.cx.gen).insert(n.into(), v);
    }
}
