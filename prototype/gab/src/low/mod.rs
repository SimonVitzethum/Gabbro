//! The checked program becomes GIR. A kernel is run here with what is known while it is compiled: records, slices,
//! borrows and functions are values of this module and leave no trace, calls are followed into their bodies, and only
//! numbers of the machine become nodes of the graph.
mod call;
mod stmt;
mod word;
use crate::emit::types::{case_types, const_int, const_of, field_types, size_align, subst, still, Bind};
use crate::vc::prog::*;
use back::gir::{self, Blk as GBlk, Edge, Gir, Op, Rnd, Sp, Term, B, N, T, X};
use std::collections::HashMap;
use std::sync::Arc;

pub type R<X> = Result<X, String>;

/// Memory: its space, what it belongs to, the byte.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Ptr { sp: Sp, r: u32, a: N }

#[derive(Clone)]
pub enum V {
    Unit,
    S(N),
    /// The fields of a record or a tuple.
    Rec(Vec<V>),
    /// An array in memory.
    Arr(Ptr, u64, Ty),
    Slice(Ptr, N, Ty),
    View { p: Ptr, ext: Vec<N>, step: Vec<N>, el: Ty },
    Ref(Pl),
    /// The numbers of the lane, of the group, of the subgroup, of the grid.
    Lane(u8),
    Fun(usize, Vec<(String, V)>, Bind),
    /// The place of a case among the cases, and the parts of every case.
    Case(N, Vec<Vec<V>>),
    /// Something of the language that lives in memory behind its address: an appender, offsets.
    Cell(Ptr, Ty),
}

/// A place: a variable with the way into it, or memory.
#[derive(Clone)]
pub enum Pl { Var(usize, Vec<usize>), Mem(Ptr, Ty) }

/// Where several ways meet: the ways that are there already, each with its variables and its result.
struct Join { depth: usize, ways: Vec<(B, usize, Vec<V>, V)> }
struct Lp { label: Option<String>, next: Join, out: Join }
struct Frame { scopes: Vec<HashMap<String, usize>>, bind: Bind, ret: Join, loops: Vec<Lp>, defers: Vec<(Blk, bool)>, decl: usize }

pub struct Low<'a> {
    p: &'a Prog,
    g: Gir,
    cur: Option<B>,
    slots: Vec<V>,
    fr: Vec<Frame>,
    /// Whether the last operation failed.
    fail: Option<N>,
    lens: HashMap<String, V>,
    dims: Vec<N>,
    /// Every group has all its lanes.
    full: bool,
    group_arr: bool,
    entry: B,
    calls: Vec<usize>,
}

fn un(why: impl Into<String>) -> String { why.into() }
pub fn name_of(t: &Ty) -> String { ntype(&plain(t)).to_string() }
pub fn bare(t: &Ty) -> Ty {
    let mut t = plain(t);
    loop {
        let n = ntype(&t).to_string();
        if matches!(n.as_str(), "atomic" | "secret" | "le" | "inverted" | "smooth" | "flat" | "exposed" | "flushed" | "cleared") && !targs(&t).is_empty() { t = plain(&targs(&t)[0]); continue; }
        return t;
    }
}
fn behind(t: &Ty) -> Ty { let mut t = plain(t); while let Tk::R(_, x) = &*t { t = plain(x); } t }

/// Every kernel of the program that this way can translate, and why it cannot translate another one.
pub fn kernel(p: &Prog, decl: usize, bind: &Bind, name: &str, params: &[(String, Ty)], block: (u64, u64, u64)) -> R<Gir> {
    let mut g = Gir::new(name);
    g.group = [block.0 as u32, block.1 as u32, block.2 as u32];
    let entry = g.block();
    let mut l = Low { p, g, cur: Some(entry), slots: vec![], fr: vec![], fail: None, lens: HashMap::new(), dims: vec![], full: false, group_arr: false, entry, calls: vec![] };
    l.push_frame(decl, bind.clone());
    let mut at = 0u32;
    for (n, t) in params {
        let v = l.param(n, t, &mut at)?;
        l.bind(n, v);
    }
    l.g.args = at;
    for (k, n) in ["lane", "group", "subgroup", "grid"].iter().enumerate() { l.bind(n, V::Lane(k as u8)); }
    l.premises(decl);
    l.extents();
    l.grid(decl)?;
    let body = p.d(decl).body.clone().ok_or("no body")?;
    l.block(&body)?;
    l.leave(V::Unit, false)?;
    let j = std::mem::replace(&mut l.fr.last_mut().unwrap().ret, Join { depth: 0, ways: vec![] });
    l.seal(j)?;
    if let Some(b) = l.cur { l.g.b[b].t = Term::Ret; }
    Ok(l.g)
}

/// A function of the processor: its arguments lie in a block as those of a kernel do, and behind them the place for its
/// result.
pub fn host(p: &Prog, decl: usize, bind: &Bind, name: &str, params: &[(String, Ty)], result: &Ty) -> R<Gir> {
    let mut g = Gir::new(name);
    g.group = [1, 1, 1];
    let entry = g.block();
    let mut l = Low { p, g, cur: Some(entry), slots: vec![], fr: vec![], fail: None, lens: HashMap::new(), dims: vec![], full: false, group_arr: false, entry, calls: vec![] };
    l.push_frame(decl, bind.clone());
    let mut at = 0u32;
    for (n, t) in params {
        let v = l.param(n, t, &mut at)?;
        l.bind(n, v);
    }
    at = at.next_multiple_of(8);
    let out = l.g.mk(Op::Arg(at), T::I64, &[]);
    l.g.tighten(out, (1, 1 << 48));
    l.g.args = at + 8;
    let out = Ptr { sp: Sp::Global, r: l.region("result", false), a: out };
    l.premises(decl);
    l.extents();
    l.calls.push(decl);
    let body = p.d(decl).body.clone().ok_or("no body")?;
    l.block(&body)?;
    l.leave(V::Unit, false)?;
    let j = std::mem::replace(&mut l.fr.last_mut().unwrap().ret, Join { depth: 0, ways: vec![] });
    let V::Rec(mut x) = l.seal(j)? else { return Err(un("a function that never ends")) };
    let v = x.pop().unwrap();
    if !matches!(x[0], V::S(f) if l.g.c(f) == Some(0)) { return Err(un("a function that fails")); }
    let v = l.held(v)?;
    l.store(out, result, &v)?;
    if let Some(b) = l.cur { l.g.b[b].t = Term::Ret; }
    Ok(l.g)
}

impl<'a> Low<'a> {
    fn push_frame(&mut self, decl: usize, bind: Bind) {
        let depth = self.slots.len();
        self.fr.push(Frame { scopes: vec![HashMap::new()], bind, ret: Join { depth, ways: vec![] }, loops: vec![], defers: vec![], decl });
    }
    fn f(&mut self) -> &mut Frame { self.fr.last_mut().unwrap() }
    fn ty(&self, t: &Option<Ty>) -> Ty { match t { Some(t) => self.sub(t), None => Arc::new(Tk::N("unit".into(), vec![], None, None)) } }
    fn sub(&self, t: &Ty) -> Ty { subst(self.p, t, &self.fr.last().unwrap().bind) }
    fn bind(&mut self, n: &str, v: V) -> usize {
        let k = self.slots.len();
        self.slots.push(v);
        self.f().scopes.last_mut().unwrap().insert(n.to_string(), k);
        k
    }
    fn find(&self, n: &str) -> Option<usize> { self.fr.last().unwrap().scopes.iter().rev().find_map(|s| s.get(n).copied()) }
    fn cur(&self) -> R<B> { self.cur.ok_or_else(|| un("a value where nothing runs")) }
    fn eff(&mut self, op: Op, ty: T, a: &[N]) -> R<N> { let b = self.cur()?; Ok(self.g.effect(b, op, ty, a)) }

    /// The machine type of a scalar.
    fn t(&self, t: &Ty) -> Option<T> {
        let t = bare(t);
        let n = ntype(&t);
        Some(match n {
            "bool" => T::B,
            "f16" => T::F16,
            "f32" => T::F32,
            "f64" => T::F64,
            "usize" | "isize" | "int" => T::I64,
            _ if is_int(n) => match width(n) { 8 => T::I8, 16 => T::I16, 32 => T::I32, 64 => T::I64, _ => return None },
            _ => return tdecl(&t).and_then(|d| self.p.d(d).ty.clone()).and_then(|t| self.t(&t)),
        })
    }
    fn signed(&self, t: &Ty) -> bool { let t = bare(t); let n = ntype(&t); n.starts_with('i') && is_int(n) }
    fn size(&self, t: &Ty) -> R<(u64, u64)> { size_align(self.p, &bare(t), 0).ok_or_else(|| un(format!("the size of {}", show(t)))) }

    /// Whether a parameter is a number that stands in the block of the arguments itself.
    pub fn is_word(p: &Prog, bind: &Bind, t: &Ty) -> bool {
        let l = Low { p, g: Gir::new(""), cur: None, slots: vec![], fr: vec![Frame { scopes: vec![], bind: bind.clone(), ret: Join { depth: 0, ways: vec![] }, loops: vec![], defers: vec![], decl: 0 }], fail: None, lens: HashMap::new(), dims: vec![], full: false, group_arr: false, entry: 0, calls: vec![] };
        l.t(&plain(t)).is_some()
    }

    fn param(&mut self, name: &str, t: &Ty, at: &mut u32) -> R<V> {
        let pt = plain(t);
        let (shared, inner) = match &*pt { Tk::R(m, x) => (m.contains("shared") || m.contains("mut") || m.contains("out"), plain(x)), _ => (true, pt.clone()) };
        let word = |l: &mut Low, at: &mut u32, ty: T| { *at = at.next_multiple_of(ty.bytes()); let n = l.g.mk(Op::Arg(*at), ty, &[]); *at += ty.bytes(); n };
        if let (Some(ty), false) = (self.t(&pt), matches!(&*pt, Tk::R(..))) {
            let n = word(self, at, if ty == T::B { T::I8 } else { ty });
            if let Tk::N(_, _, _, Some(r)) = &**t {
                let (lo, hi) = (const_int(self.p, &r.lo, &mut vec![]), const_int(self.p, &r.hi, &mut vec![]));
                if let (Some(lo), Some(hi)) = (lo, hi) { if lo >= 0 && hi >= lo { self.g.tighten(n, (lo as u64, (hi - (&*r.op == "..<") as i128) as u64)); } }
            }
            return Ok(V::S(if ty == T::B { let z = self.g.k(T::I8, 0); let e = self.g.eq(n, z); self.g.not(e) } else { n }));
        }
        let el = match &*inner { Tk::S(x) | Tk::A(_, x) => plain(x), _ => targs(&inner).first().cloned().unwrap_or(inner.clone()) };
        let r = self.region(name, !shared && still(self.p, &el, 0));
        let a = word(self, at, T::I64);
        self.g.tighten(a, (1, 1 << 48));
        // The type of what lies there says at which multiples it begins.
        if let Some((_, al)) = size_align(self.p, &bare(&el), 0) { if al.is_power_of_two() && self.t(&el).is_none() { self.g.set_low_zero(a, al.trailing_zeros() as u8); } }
        let p = Ptr { sp: Sp::Global, r, a };
        Ok(match &*inner {
            Tk::S(x) => {
                let len = word(self, at, T::I64);
                let s = self.size(x)?.0.max(1);
                self.g.tighten(len, (0, (1 << 47) / s));
                V::Slice(p, len, plain(x))
            }
            Tk::N(n, a, ..) if &**n == "view" => {
                // The place and the extents stand in a cell that nobody writes.
                let d = a.get(1).and_then(|x| const_of(self.p, &show(x))).ok_or("the extents of a view")? as usize;
                let el = plain(&a[0]);
                let cell = Ptr { r: self.region("", true), ..p };
                let mut w = vec![];
                for k in 0..=2 * d { w.push(self.load_word(cell, 8 * k as u64, T::I64)?); }
                let s = self.size(&el)?.0.max(1);
                for x in &w[1..] { self.g.tighten(*x, (0, (1 << 47) / s)); }
                // Elements lie next to each other along the last extent.
                let mut step = w[1 + d..].to_vec();
                step[d - 1] = self.g.i64(1);
                V::View { p: Ptr { a: w[0], ..p }, ext: w[1..=d].to_vec(), step, el }
            }
            Tk::A(n, x) => { let n = crate::emit::types::array_len(self.p, n).ok_or("the length of an array")?; V::Arr(p, n, plain(x)) }
            Tk::N(n, ..) if matches!(&**n, "appender" | "offsets") => V::Cell(p, inner.clone()),
            _ if self.t(&inner).is_some() || field_types(self.p, &inner).is_some() => V::Ref(Pl::Mem(p, inner.clone())),
            _ => return Err(un(format!("a parameter of type {}", show(t)))),
        })
    }
    fn region(&mut self, name: &str, still: bool) -> u32 { self.g.reg.push(gir::Reg { name: name.into(), still }); self.g.reg.len() as u32 - 1 }

    /// How large the slices are at most that the kernel gets: every index was checked against their length.
    fn extents(&mut self) {
        for v in self.slots.clone() {
            let V::Slice(p, len, t) = v else { continue };
            let (Op::Arg(at), Ok((size, _))) = (self.g.op(p.a), self.size(&t)) else { continue };
            if let Some(most) = self.g.rng[len as usize].1.checked_mul(size) { self.g.extents.push((p.r, at, most)); }
        }
    }

    /// The number that a parameter is, or the length of one.
    fn named(&self, e: &Ex) -> Option<N> {
        match &e.k {
            K::Id(n) => self.find(n).and_then(|s| if let V::S(n) = &self.slots[s] { Some(*n) } else { None }),
            K::Fld(x, f) if &**f == "len" => if let K::Id(n) = &x.k { self.find(n).and_then(|s| if let V::Slice(_, n, _) = &self.slots[s] { Some(*n) } else { None }) } else { None },
            _ => None,
        }
    }

    /// What the premises say of the greatest value of a parameter.
    fn premises(&mut self, decl: usize) {
        fn parts(e: &Ex, o: &mut Vec<(String, Ex, Ex)>) { if let K::Bin(op, a, b) = &e.k { if &**op == "&&" { parts(a, o); parts(b, o); } else { o.push((op.to_string(), a.clone(), b.clone())); } } }
        let mut all = vec![];
        for (k, e) in &self.p.d(decl).cl { if &**k == "requires" { parts(e, &mut all); } }
        // `x.len % 64 == 0` says how many twos a length is a multiple of.
        for (op, a, b) in &all {
            let (K::Bin(o, x, by), "==") = (&a.k, op.as_str()) else { continue };
            let mut number = |l: &mut Self, e: &Ex| { let mark = l.g.b[l.entry].i.len(); let v = l.expr(e); l.g.b[l.entry].i.truncate(mark); match v { Ok(V::S(n)) => l.g.c(n), _ => None } };
            if &**o != "%" || number(self, b) != Some(0) { continue; }
            let (Some(k), Some(n)) = (number(self, by), self.named(x)) else { continue };
            if k != 0 && k.trailing_zeros() > self.g.low_zero(n) && matches!(self.g.op(n), Op::Arg(_)) { self.g.set_low_zero(n, k.trailing_zeros() as u8); }
        }
        for _ in 0..2 {
            for (op, a, b) in &all {
                for (op, a, b) in [(op.as_str(), a, b), (match op.as_str() { "<=" => ">=", "<" => ">", ">=" => "<=", ">" => "<", o => o }, b, a)] {
                    let mark = (self.g.b[self.entry].i.len(), self.slots.len());
                    let Some(n) = self.named(a) else { continue };
                    let hi = match self.expr(b) { Ok(V::S(m)) if !self.g.ty(m).float() => self.g.rng[m as usize], _ => { self.g.b[self.entry].i.truncate(mark.0); continue } };
                    if self.g.b[self.entry].i.len() != mark.0 { self.g.b[self.entry].i.truncate(mark.0); continue; }
                    let old = self.g.rng[n as usize];
                    let new = match op { "<=" => (0, hi.1), "<" => (0, hi.1.saturating_sub(1)), ">=" => (hi.0, u64::MAX), ">" => (hi.0.saturating_add(1), u64::MAX), "==" => hi, _ => continue };
                    if matches!(self.g.op(n), Op::Arg(_)) && new.0.max(old.0) <= new.1.min(old.1) { self.g.tighten(n, new); }
                }
            }
        }
    }

    // ---- where ways meet

    fn go(&mut self, j: &mut Join, v: V) {
        // The block gives its variables away; its edge is filled in when the ways are known.
        if let Some(b) = self.cur.take() { j.ways.push((b, 0, self.slots[..j.depth.min(self.slots.len())].to_vec(), v)); self.g.b[b].t = Term::Jump(Edge { to: usize::MAX, a: vec![] }); }
    }
    /// Continues where all ways of `j` meet.
    fn seal(&mut self, j: Join) -> R<V> {
        self.slots.truncate(j.depth);
        if j.ways.is_empty() { self.cur = None; return Ok(V::Unit); }
        let b = self.g.block();
        let mut args: Vec<Vec<N>> = vec![vec![]; j.ways.len()];
        let mut out = vec![];
        for k in 0..j.depth {
            let vs: Vec<&V> = j.ways.iter().map(|w| &w.2[k]).collect();
            // A variable that no way agrees on is one that ended.
            out.push(self.merge(b, &vs, &mut args).unwrap_or(V::Unit));
        }
        let vs: Vec<&V> = j.ways.iter().map(|w| &w.3).collect();
        let r = self.merge(b, &vs, &mut args)?;
        for (w, a) in j.ways.iter().zip(args) {
            let e = Edge { to: b, a };
            match (&mut self.g.b[w.0].t, w.1) { (Term::Jump(x), _) => *x = e, (Term::Br(_, x, _), 0) => *x = e, (Term::Br(_, _, x), _) => *x = e, _ => unreachable!() }
        }
        self.slots = out;
        self.cur = Some(b);
        Ok(r)
    }
    fn meet(&mut self, b: B, ns: Vec<N>, args: &mut [Vec<N>]) -> R<N> {
        if ns.iter().all(|n| *n == ns[0]) { return Ok(ns[0]); }
        let t = self.g.ty(ns[0]);
        if ns.iter().any(|n| self.g.ty(*n) != t) { return Err(un("a value of two types")); }
        let p = self.g.param(b, t);
        let r = ns.iter().map(|n| self.g.rng[*n as usize]).reduce(|a, b| (a.0.min(b.0), a.1.max(b.1))).unwrap();
        self.g.rng[p as usize] = r;
        for (a, n) in args.iter_mut().zip(&ns) { a.push(*n); }
        Ok(p)
    }
    fn merge(&mut self, b: B, vs: &[&V], args: &mut [Vec<N>]) -> R<V> {
        macro_rules! all { ($p:pat => $e:expr) => { vs.iter().map(|v| if let $p = v { Ok($e) } else { Err(un("a value of two forms")) }).collect::<R<Vec<_>>>()? }; }
        let ptr = |l: &mut Low, ps: Vec<Ptr>, args: &mut [Vec<N>]| -> R<Ptr> {
            if ps.iter().any(|p| p.sp != ps[0].sp || p.r != ps[0].r) { return Err(un("a borrow of two objects")); }
            Ok(Ptr { a: l.meet(b, ps.iter().map(|p| p.a).collect(), args)?, ..ps[0] })
        };
        let list = |l: &mut Low, xs: Vec<Vec<V>>, args: &mut [Vec<N>]| -> R<Vec<V>> {
            if xs.iter().any(|x| x.len() != xs[0].len()) { return Err(un("a value of two shapes")); }
            (0..xs[0].len()).map(|k| l.merge(b, &xs.iter().map(|x| &x[k]).collect::<Vec<_>>(), args)).collect()
        };
        Ok(match vs[0] {
            V::Unit => V::Unit,
            V::S(_) => { let ns = all!(V::S(n) => *n); V::S(self.meet(b, ns, args)?) }
            V::Rec(_) => { let xs = all!(V::Rec(x) => x.clone()); V::Rec(list(self, xs, args)?) }
            V::Arr(_, n, t) => { let ps = all!(V::Arr(p, ..) => *p); V::Arr(ptr(self, ps, args)?, *n, t.clone()) }
            V::Cell(_, t) => { let ps = all!(V::Cell(p, ..) => *p); V::Cell(ptr(self, ps, args)?, t.clone()) }
            V::Slice(_, _, t) => { let ps = all!(V::Slice(p, ..) => *p); let ns = all!(V::Slice(_, n, _) => *n); let p = ptr(self, ps, args)?; V::Slice(p, self.meet(b, ns, args)?, t.clone()) }
            V::View { el, .. } => {
                let ps = all!(V::View { p, .. } => *p);
                let e = all!(V::View { ext, .. } => ext.iter().map(|n| V::S(*n)).collect::<Vec<_>>());
                let s = all!(V::View { step, .. } => step.iter().map(|n| V::S(*n)).collect::<Vec<_>>());
                let nums = |v: Vec<V>| v.into_iter().map(|v| if let V::S(n) = v { n } else { unreachable!() }).collect();
                let p = ptr(self, ps, args)?;
                V::View { p, ext: nums(list(self, e, args)?), step: nums(list(self, s, args)?), el: el.clone() }
            }
            V::Ref(Pl::Mem(_, t)) => { let ps = all!(V::Ref(Pl::Mem(p, _)) => *p); V::Ref(Pl::Mem(ptr(self, ps, args)?, t.clone())) }
            V::Ref(Pl::Var(s, w)) => { for v in vs { if !matches!(v, V::Ref(Pl::Var(s2, w2)) if s == s2 && w == w2) { return Err(un("a borrow of two variables")); } } vs[0].clone() }
            V::Lane(k) => V::Lane(*k),
            V::Fun(d, env, bd) => {
                let es = all!(V::Fun(d2, e, _) => { if d2 != d { return Err(un("a value of two functions")); } e.iter().map(|x| x.1.clone()).collect::<Vec<_>>() });
                let e = list(self, es, args)?;
                V::Fun(*d, env.iter().map(|x| x.0.clone()).zip(e).collect(), bd.clone())
            }
            V::Case(_, cs) => {
                let ns = all!(V::Case(n, _) => *n);
                let n = self.meet(b, ns, args)?;
                let mut o = vec![];
                for k in 0..cs.len() { let xs = all!(V::Case(_, c) => c[k].clone()); o.push(list(self, xs, args)?); }
                V::Case(n, o)
            }
        })
    }

    /// Runs one of two ways, and goes on with what they give.
    fn either(&mut self, c: N, a: impl FnOnce(&mut Self) -> R<V>, b: impl FnOnce(&mut Self) -> R<V>) -> R<V> {
        if let Some(k) = self.g.c(c) { return if k != 0 { a(self) } else { b(self) }; }
        let from = self.cur()?;
        let slots = self.slots.clone();
        let mut j = Join { depth: slots.len(), ways: vec![] };
        let (x, y) = (self.g.block(), self.g.block());
        self.g.b[from].t = Term::Br(c, Edge { to: x, a: vec![] }, Edge { to: y, a: vec![] });
        self.cur = Some(x);
        let v = a(self)?;
        self.go(&mut j, v);
        self.slots = slots;
        self.cur = Some(y);
        let v = b(self)?;
        self.go(&mut j, v);
        self.seal(j)
    }

    // ---- memory

    fn load_word(&mut self, p: Ptr, off: u64, t: T) -> R<N> {
        let k = self.g.i64(off);
        let a = self.g.addx(X::U, p.a, k);
        if t == T::B { let v = self.eff(Op::Load { sp: p.sp, r: p.r }, T::I8, &[a])?; self.g.tighten(v, (0, 1)); return Ok(self.g.trunc(v, T::B)); }
        self.eff(Op::Load { sp: p.sp, r: p.r }, t, &[a])
    }
    fn at(&mut self, p: Ptr, off: u64) -> Ptr { let k = self.g.i64(off); Ptr { a: self.g.addx(X::U, p.a, k), ..p } }
    /// Element `i` of objects of type `t`.
    fn index(&mut self, p: Ptr, i: N, t: &Ty) -> R<Ptr> {
        let s = self.size(t)?.0;
        let i = self.g.zext(i, T::I64);
        let k = self.g.i64(s);
        let o = self.g.mulx(X::U, i, k);
        Ok(Ptr { a: self.g.addx(X::U, p.a, o), ..p })
    }
    fn fields(&self, t: &Ty) -> Option<Vec<(String, Ty, u64)>> {
        let mut at = 0u64;
        let mut o = vec![];
        for (n, f) in field_types(self.p, t)? { let (s, a) = size_align(self.p, &plain(&f), 0)?; at = at.next_multiple_of(a.max(1)); o.push((n, f, at)); at += s; }
        Some(o)
    }
    fn load(&mut self, p: Ptr, t: &Ty) -> R<V> {
        let t = bare(t);
        if let Some(m) = self.t(&t) { return Ok(V::S(self.load_word(p, 0, m)?)); }
        if let Tk::A(n, x) = &*t { let n = crate::emit::types::array_len(self.p, n).ok_or("the length of an array")?; return Ok(V::Arr(p, n, plain(x))); }
        if let Some(fs) = self.fields(&t) { let mut o = vec![]; for (_, f, k) in fs { let q = self.at(p, k); o.push(self.load(q, &f)?); } return Ok(V::Rec(o)); }
        Err(un(format!("a value of type {} in memory", show(&t))))
    }
    fn store(&mut self, p: Ptr, t: &Ty, v: &V) -> R<()> {
        let t = bare(t);
        match v {
            V::S(n) => { let n = if self.g.ty(*n) == T::B { self.g.zext(*n, T::I8) } else { *n }; self.eff(Op::Store { sp: p.sp, r: p.r }, T::None, &[p.a, n])?; Ok(()) }
            V::Rec(vs) => { let fs = self.fields(&t).ok_or("the fields of a record")?; for ((_, f, k), v) in fs.iter().zip(vs) { let q = self.at(p, *k); self.store(q, f, v)?; } Ok(()) }
            V::Arr(q, n, x) => {
                if p == *q { return Ok(()); }
                if *n > 16 { let (q, hi) = (*q, self.g.i64(*n)); return self.count_up(hi, |l, i| { let a = l.index(q, i, x)?; let w = l.load(a, x)?; let b = l.index(p, i, x)?; l.store(b, x, &w) }); }
                let s = self.size(x)?.0;
                for k in 0..*n { let (a, b) = (self.at(*q, k * s), self.at(p, k * s)); let w = self.load(a, x)?; self.store(b, x, &w)?; }
                Ok(())
            }
            V::Unit => Ok(()),
            _ => Err(un(format!("a value of type {} into memory", show(&t)))),
        }
    }
    /// Room in the frame of the lane.
    fn room(&mut self, size: u64, align: u64) -> Ptr {
        let at = self.g.frame.next_multiple_of(align.max(4) as u32);
        self.g.frame = at + size.next_multiple_of(4) as u32;
        let r = self.region("", false);
        Ptr { sp: Sp::Private, r, a: self.g.mk(Op::Frame(at), T::I64, &[]) }
    }
    /// A copy that nobody else holds, for a new variable.
    fn own(&mut self, v: V, fresh: bool) -> R<V> {
        Ok(match v {
            V::Arr(p, n, t) if !fresh => { let v = V::Arr(p, n, t.clone()); let (s, a) = self.size(&t)?; let q = self.room(s * n, a); self.store(q, &Arc::new(Tk::A(n.to_string().into(), t.clone())), &v)?; V::Arr(q, n, t) }
            V::Rec(vs) => V::Rec(vs.into_iter().map(|v| self.own(v, fresh)).collect::<R<_>>()?),
            v => v,
        })
    }

    fn read(&mut self, p: &Pl) -> R<V> {
        match p {
            Pl::Var(s, w) => { let mut v = &self.slots[*s]; for k in w { match v { V::Rec(x) => v = &x[*k], _ => return Err(un("a part of a value without parts")) } } Ok(v.clone()) }
            Pl::Mem(p, t) => self.load(*p, t),
        }
    }
    fn write(&mut self, p: &Pl, v: V) -> R<()> {
        match p {
            Pl::Var(s, w) => {
                let old = self.read(p)?;
                if let (V::Arr(q, n, t), V::Arr(..)) = (&old, &v) { let t: Ty = Arc::new(Tk::A(n.to_string().into(), t.clone())); return self.store(*q, &t, &v); }
                let mut x = &mut self.slots[*s];
                for k in w { match x { V::Rec(y) => x = &mut y[*k], _ => return Err(un("a part of a value without parts")) } }
                *x = v;
                Ok(())
            }
            Pl::Mem(q, t) => self.store(*q, t, &v),
        }
    }
}

/// The type of a literal comes from the other side.
pub fn literal(e: &Ex) -> bool { match &e.k { K::Lit(..) => true, K::Un(o, a) if &**o == "-" => literal(a), _ => false } }
