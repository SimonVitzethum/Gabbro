//! Unknown values: a name for each part of a value of a type, with what its type says of it.
use super::*;

impl Vc {
    pub(super) fn num(&mut self, s: &str, cx: &Cx) -> R<T> {
        let s = s.trim();
        if let Some(b) = crate::vc::big::Big::parse(s) {
            return Ok(crate::vc::term::num(b));
        }
        if let Some(t) = cx.gen.get(s) {
            return Ok(*t);
        }
        let Some(Some(e)) = self.p.text_of(s) else { return bad(format!("length {s}")) };
        let p = self.p.clone();
        if let K::Fld(a, c) = &e.k {
            if let K::Id(m) = &a.k {
                for qi in 0..p.mods_len() {
                    let q = p.m(qi);
                    if q.name.rsplit('.').next() == Some(m) {
                        if let Some(d) = q.d.get(c) {
                            let v = self.ent(*d)?;
                            return self.t(&v);
                        }
                    }
                }
            }
        }
        for q in [cx.m, p.d(self.d).m].into_iter().chain(0..p.mods_len()) {
            if let K::Id(n) = &e.k {
                if p.find(q, n).is_none() {
                    continue;
                }
            }
            let mut t2 = St::new(q);
            t2.cx.gen = cx.gen.clone();
            t2.clause = true;
            let v = self.ev(&e, &mut t2)?;
            return self.t(&v);
        }
        bad(format!("length {s}"))
    }
    pub(super) fn t(&mut self, v: &Val) -> R<T> {
        if let Val::T(t) = v {
            Ok(*t)
        } else {
            bad("no number")
        }
    }
    pub(super) fn int(&mut self, v: &Val) -> R<T> {
        match v {
            Val::T(t) if sort(*t) == Sort::Int => Ok(*t),
            _ => bad("no number"),
        }
    }
    /// The bounds as written for a type parameter in the place the checker stands, if they are known there.
    pub(super) fn bounds_of(&self, g: &str) -> Option<Vec<Str>> {
        let p = &self.p;
        let d = p.d(self.d);
        let own = |gens: &Vec<(Str, Vec<Str>)>| gens.iter().find(|x| &*x.0 == g).map(|x| x.1.clone());
        if let Some(b) = own(&d.gens) {
            return Some(b);
        }
        if let Some(i) = d.imp {
            if let Some((_, f)) = p.d(i).fns.iter().find(|x| x.0 == d.name) {
                if let Some(b) = own(&p.d(*f).gens) {
                    return Some(b);
                }
            }
        }
        if !d.owner.is_empty() {
            for m in [d.m, p.core_idx()] {
                if let Some(dd) = p.m(m).d.get(&d.owner) {
                    if let Some(b) = own(&p.d(*dd).gens) {
                        return Some(b);
                    }
                }
            }
        }
        // One name with one bound everywhere: the parameter of a type whose method is read here.
        let mut seen: Option<Vec<Str>> = None;
        for qi in 0..p.decls_len() {
            if let Some(b) = own(&p.d(qi).gens) {
                if seen.as_ref().is_some_and(|s| *s != b) {
                    return None;
                }
                seen = Some(b);
            }
        }
        seen
    }
    /// The ends of a type parameter: the smallest and largest number of the type, and its width, as terms.
    /// `kind` says which types the bounds admit: 0 every integer type, 1 the register words, 2 the unsigned
    /// ones, 3 the signed ones; what follows for every one of them is a fact.
    pub(super) fn end_facts(&mut self, g: &str, bs: &[Str]) -> (T, T, T) {
        let kind = int_kind(bs).unwrap_or(0);
        let (mn, mx, wd) = (
            app(&format!("bits.smallest:{g}"), vec![], Sort::Int),
            app(&format!("bits.largest:{g}"), vec![], Sort::Int),
            app(&format!("bits.width:{g}"), vec![], Sort::Int),
        );
        for (k, v) in [(0, mn), (1, mx), (2, wd)] {
            self.entry.entry(v).or_insert_with(|| Entry::Ends(g.into(), k));
        }
        let neg = mul(int(-1), mn);
        let f = match kind {
            1 => and(vec![
                eq(mn, int(0)),
                le(int(255), mx),
                le(mx, sub(pow2(64), int(1))),
                le(int(8), wd),
                le(wd, int(64)),
                eq(mx, sub(word::shift_left(int(1), wd, 64), int(1))),
            ]),
            2 => and(vec![
                eq(mn, int(0)),
                le(int(1), mx),
                le(mx, sub(pow2(128), int(1))),
                le(int(1), wd),
                le(wd, int(128)),
            ]),
            3 => and(vec![
                le(mul(int(-1), pow2(127)), mn),
                le(mn, int(-2)),
                le(int(1), mx),
                le(mx, sub(pow2(127), int(1))),
                le(int(2), wd),
                le(wd, int(128)),
                eq(mx, sub(neg, int(1))),
            ]),
            _ => and(vec![
                le(mul(int(-1), pow2(127)), mn),
                le(mn, int(0)),
                le(int(1), mx),
                le(mx, sub(pow2(128), int(1))),
                le(int(1), wd),
                le(wd, int(128)),
                or(vec![eq(mn, int(0)), eq(mx, sub(neg, int(1)))]),
            ]),
        };
        self.fact(f);
        (mn, mx, wd)
    }
    /// The ends of the type a parameter stands for in this state: numbers for a concrete type,
    /// the terms of `end_facts` for a parameter that stays one.
    pub(super) fn ends_of(&mut self, ty: &Option<Ty>, st: &St) -> Option<(T, T, T)> {
        let mut t = ty.clone()?;
        loop {
            match &*t {
                Tk::G(g) => match st.tb.get(g).filter(|x| **x != t) {
                    Some(x) => t = x.clone(),
                    None => break,
                },
                Tk::R(_, x) => t = x.clone(),
                _ => break,
            }
        }
        match &*t {
            Tk::N(n, ..) if is_int(n) => {
                let (lo, hi) = word::limits(width(n), n.starts_with('i'));
                Some((lo, hi, int(width(n) as i64)))
            }
            Tk::G(g) => self.sym_ends(&Some(t), st),
            _ => None,
        }
    }
    /// The ends of a type parameter, with what its bounds admit; `None` where the bounds are no integer ones.
    pub(super) fn sym_ends(&mut self, ty: &Option<Ty>, st: &St) -> Option<(T, T, T)> {
        let mut t = ty.clone()?;
        loop {
            match &*t {
                Tk::G(g) => match st.tb.get(g).filter(|x| **x != t) {
                    Some(x) => t = x.clone(),
                    None => break,
                },
                Tk::R(_, x) => t = x.clone(),
                _ => break,
            }
        }
        let Tk::G(g) = &*t else { return None };
        let g = g.clone();
        let bs = st.gb.get(&g).cloned().or_else(|| self.bounds_of(&g));
        match bs {
            Some(bs) if int_kind(&bs).is_some() => Some(self.end_facts(&g, &bs)),
            Some(_) => None,
            // An exact operation on a parameter: its bounds are the integer ones where they are not read here.
            None => Some(self.end_facts(&g, &[Str::from("integer")])),
        }
    }
    /// `r` brought into the ends of a parameter, as `%` and `+|` leave it there.
    pub(super) fn wrap_sym(&self, r: T, mn: T, mx: T) -> T {
        let span = add(sub(mx, mn), int(1));
        add(rem(sub(r, mn), span), mn)
    }
    pub(super) fn clamp_sym(&self, r: T, mn: T, mx: T) -> T {
        ite(lt(mx, r), mx, ite(lt(r, mn), mn, r))
    }
    /// the values of a number type
    pub(super) fn rng(&mut self, t: &Ty, v: T, cx: &Cx) -> R<T> {
        if let Tk::G(g) = &**t {
            let bs = self.bounds_of(g);
            if bs.as_ref().is_none_or(|bs| int_kind(bs).is_some()) {
                let (mn, mx, _) = self.end_facts(g, bs.as_deref().unwrap_or(&[Str::from("integer")]));
                return Ok(and(vec![le(mn, v), le(v, mx)]));
            }
        }
        let n = ntype(t);
        let w = width(n);
        let mut r = if n.starts_with('u') {
            vec![le(int(0), v), lt(v, pow2(w))]
        } else {
            vec![le(mul(int(-1), pow2(w - 1)), v), lt(v, pow2(w - 1))]
        };
        if let Tk::N(_, _, _, Some(x)) = &**t {
            let mut t2 = St::new(x.m);
            t2.clause = true;
            t2.cx.gen = self.top.cx.gen.clone();
            for (k, g) in cx.gen.iter() {
                t2.gen(k, *g);
            }
            for (k, b) in &x.bnd {
                if let Some(b) = b {
                    if let Ok(g) = self.cv(b, cx) {
                        t2.gen(k, g);
                    }
                }
            }
            let (a, b) = (self.ev(&x.lo, &mut t2)?, self.ev(&x.hi, &mut t2)?);
            let (a, b) = (self.int(&a)?, self.int(&b)?);
            r.push(le(a, v));
            r.push(if &*x.op == "..<" { lt(v, b) } else { le(v, b) });
        }
        Ok(and(r))
    }
    /// the number that a constant argument stands for
    pub fn cv(&mut self, b: &Ty, cx: &Cx) -> R<T> {
        match &**b {
            Tk::C(s) if !s.starts_with('.') => self.num(s, cx),
            Tk::G(g) => cx.gen.get(g).copied().ok_or_else(|| "constant".into()),
            _ => bad(format!("constant {}", show(b))),
        }
    }
    pub fn fresh(&mut self, ty: &Option<Ty>, cx: &Cx) -> Val {
        let n = format!("v!{}", number());
        self.named(ty, &n, &[], cx)
    }
    pub fn named(&mut self, ty: &Option<Ty>, name: &str, idx: &[T], cx: &Cx) -> Val {
        match self.fr(ty, name, idx, cx) {
            Ok(v) => v,
            Err(_) => Val::Obj(app(name, idx.to_vec(), Sort::V), ty.clone()),
        }
    }
    pub(super) fn fr(&mut self, ty: &Option<Ty>, name: &str, idx: &[T], cx: &Cx) -> R<Val> {
        let leaf = |s: Sort, f: &str| app(&format!("{name}{f}"), idx.to_vec(), s);
        let Some(t) = ty else { return Ok(Val::Obj(leaf(Sort::V, ""), None)) };
        let array = |vc: &mut Vc, et: Option<Ty>, n: T| {
            let _ = vc;
            let (nm, ix, c, e2) = (name.to_string(), idx.to_vec(), cx.clone(), et.clone());
            let base = if idx.is_empty() {
                name.to_string()
            } else {
                format!("{name}|{}", idx.iter().map(|t| t.0.to_string()).collect::<Vec<_>>().join(","))
            };
            Val::Arr(Arr::new(
                et,
                n,
                Some(base),
                Rc::new(move |vc, i| {
                    let mut x = ix.clone();
                    x.push(i);
                    Ok(vc.named(&e2, &format!("{nm}[]"), &x, &c))
                }),
            ))
        };
        match &**t {
            Tk::G(g) => {
                let bs = self.bounds_of(g);
                if bs.as_ref().is_some_and(|bs| int_kind(bs).is_some()) {
                    let bs = bs.expect("bounds");
                    let (mn, mx, _) = self.end_facts(g, &bs);
                    let v = leaf(Sort::Int, "");
                    let r = and(vec![le(mn, v), le(v, mx)]);
                    self.wf(r, idx);
                    Ok(Val::T(v))
                } else {
                    Ok(Val::Obj(leaf(Sort::V, ""), ty.clone()))
                }
            }
            Tk::Lit => Ok(Val::T(leaf(Sort::Int, ""))),
            Tk::Any | Tk::C(_) | Tk::D(_) | Tk::X(..) => Ok(Val::Obj(leaf(Sort::V, ""), ty.clone())),
            Tk::R(_, x) => self.fr(&some(x), name, idx, cx),
            Tk::A(n, x) => {
                let n = self.num(n, cx)?;
                Ok(array(self, some(x), n))
            }
            Tk::S(x) => {
                let n = leaf(Sort::Int, "#len");
                self.wf(and(vec![le(int(0), n), lt(n, pow2(63))]), idx);
                Ok(array(self, some(x), n))
            }
            Tk::Tup(v) => {
                let ft: Ft = Rc::new(v.iter().map(|x| (x.0.clone(), some(&x.1))).collect());
                Ok(self.rec(ty.clone(), ft, name, idx, cx))
            }
            Tk::N(n, a, d, _) => {
                if &**n == "vec" && a.len() == 2 {
                    let k = show(&a[1]);
                    let n = self.num(if k == ".native" { "target.native_lanes" } else { &k }, cx)?;
                    return Ok(array(self, some(&a[0]), n));
                }
                if &**n == "bits_of" && !a.is_empty() {
                    if let Some(k) = self.cv(&a[0], cx).ok().and_then(small) {
                        return self.fr(&Some(crate::vc::prog::named(&format!("u{k}"))), name, idx, cx);
                    }
                }
                if is_int(n) {
                    let v = leaf(Sort::Int, "");
                    let r = self.rng(t, v, cx)?;
                    self.wf(r, idx);
                    return Ok(Val::T(v));
                }
                if &**n == "bool" {
                    return Ok(Val::T(leaf(Sort::Bool, "")));
                }
                if matches!(
                    &**n,
                    "le" | "be"
                        | "inverted"
                        | "smooth"
                        | "flat"
                        | "own"
                        | "lent"
                        | "common"
                        | "secret"
                        | "labeled"
                        | "atomic"
                ) && !a.is_empty()
                {
                    let r = self.fr(&some(&a[0]), name, idx, cx)?;
                    if let Val::Rec(q) = &r {
                        if &**n == "own" && a.len() > 1 && show(&a[1]) == ".block" {
                            let us = Some(crate::vc::prog::named("usize"));
                            let room = self.named(&us, &format!("{name}.room"), idx, cx);
                            let unit = self.named(&us, &format!("{name}.unit"), idx, cx);
                            return Ok(Val::Rec(Self::block_rec(q, room, unit)));
                        }
                    }
                    return Ok(r);
                }
                let p = self.p.clone();
                let Some(d) = *d else { return Ok(Val::Obj(leaf(Sort::V, ""), ty.clone())) };
                let dd = p.d(d);
                if dd.attrs.iter().any(|x| &**x == "opaque") || !matches!(&*dd.kind, "record" | "layout" | "union") {
                    return Ok(Val::Obj(leaf(Sort::V, ""), ty.clone()));
                }
                let given: Bind = dd.gens.iter().map(|g| g.0.clone()).zip(a.iter().cloned()).collect();
                let mut g2 = Cx { gen: cx.gen.clone(), m: dd.m };
                // `Matrix[C, K]` inside of `Matrix[R, C]`: a name of the place that is one of the type too gets another.
                let mut other = Bind::default();
                for (x, b) in &given {
                    if let Ok(v) = self.cv(b, cx) {
                        Rc::make_mut(&mut g2.gen).insert(x.clone(), v);
                    }
                    if let Some(v) = cx.gen.get(x).filter(|_| !matches!(&**b, Tk::G(g) if g == x)) {
                        let n: Str = format!("{x}'").into();
                        other.insert(x.clone(), Arc::new(Tk::G(n.clone())));
                        Rc::make_mut(&mut g2.gen).insert(n, *v);
                    }
                }
                let bd: Bind = given.iter().map(|(x, b)| (x.clone(), p.subst(b, &other))).collect();
                if &*dd.kind == "union" {
                    let tag = leaf(Sort::Int, "#tag");
                    self.wf(and(vec![le(int(0), tag), lt(tag, int(dd.cases.len() as i64))]), idx);
                    let (nm, ix) = (name.to_string(), idx.to_vec());
                    return Ok(Val::Uni(Uni::new(
                        ty.clone(),
                        tag,
                        Rc::new(move |vc, c, f| {
                            let p = vc.p.clone();
                            let t = p.d(d)
                                .cases
                                .iter()
                                .find(|x| *x.0 == *c)
                                .and_then(|x| x.1.iter().find(|y| *y.0 == *f))
                                .map(|y| p.subst(&y.1, &bd));
                            Ok(vc.named(&t, &format!("{nm}.{c}.{f}"), &ix, &g2))
                        }),
                    )));
                }
                let ft: Ft = Rc::new(dd.fields.iter().map(|x| (x.0.clone(), Some(p.subst(&x.1, &bd)))).collect());
                let r = self.rec(ty.clone(), ft, name, idx, &g2);
                if self.deep < 2 {
                    self.deep += 1;
                    let v = if let Val::Rec(q) = &r { self.invs(q, &g2) } else { Ok(vec![]) };
                    self.deep -= 1;
                    for g in v? {
                        self.wf(g, idx);
                    }
                }
                Ok(r)
            }
        }
    }
    pub(super) fn rec(&mut self, ty: Option<Ty>, ft: Ft, name: &str, idx: &[T], cx: &Cx) -> Val {
        let (nm, ix, c, f2) = (name.to_string(), idx.to_vec(), cx.clone(), ft.clone());
        Val::Rec(Rec::new(
            ty,
            ft,
            true,
            Rc::new(move |vc, n| {
                let Some(t) = f2.iter().find(|x| *x.0 == *n) else { return bad(format!("field {n}")) };
                Ok(vc.named(&t.1, &format!("{nm}.{n}"), &ix, &c))
            }),
        ))
    }
    pub(super) fn block_rec(r: &Rc<Rec>, room: Val, unit: Val) -> Rc<Rec> {
        let mut ft = (*r.ft).clone();
        let us = Some(crate::vc::prog::named("usize"));
        ft.push(("room".into(), us.clone()));
        ft.push(("unit".into(), us));
        let b = r.clone();
        Rc::new(Rec {
            ty: r.ty.clone(),
            ft: Rc::new(ft),
            g: Rc::new(move |vc, n| match n {
                "room" => Ok(room.clone()),
                "unit" => Ok(unit.clone()),
                _ => b.f(vc, n),
            }),
            m: RefCell::default(),
            clean: r.clean.clone(),
            base: Some(r.clone()),
            pick: Pick::new(),
        })
    }
    /// a fact about a value that depends on indices holds for all of them
    pub(super) fn wf(&mut self, f: T, idx: &[T]) {
        let mut m = HashMap::default();
        let mut vs = vec![];
        for &i in idx {
            if val(i).is_none() && !m.contains_key(&i) {
                let v = self.qvar(vs.len(), sort(i));
                m.insert(i, v);
                vs.push(v);
            }
        }
        if !vs.is_empty() {
            let g = replace(f, &mut m);
            let q = forall(vs, g);
            self.so.fact(q);
        }
        self.fact(f);
    }
    pub(super) fn qvar(&mut self, i: usize, s: Sort) -> T {
        index(i, s)
    }
    /// The record with what its borrows reach here: in its invariant a name is a field and never a variable of the body
    /// that made it.
    pub fn reached(&mut self, r: &Rc<Rec>, st: &St) -> R<Rc<Rec>> {
        let fields: Vec<(Str, Val)> = r.m.borrow().iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        if !fields.iter().any(|x| matches!(x.1, Val::Ref(..))) {
            return Ok(r.clone());
        }
        let mut m = std::collections::BTreeMap::new();
        for (k, v) in fields {
            m.insert(k, self.val(v, st)?);
        }
        let (ty, ft, g, base) = (r.ty.clone(), r.ft.clone(), r.g.clone(), r.base.clone());
        Ok(Rc::new(Rec { ty, ft, g, m: RefCell::new(m), clean: r.clean.clone(), base, pick: Pick::new() }))
    }
    pub fn invs(&mut self, r: &Rc<Rec>, cx: &Cx) -> R<Vec<T>> {
        let p = self.p.clone();
        let Some(t) = &r.ty else { return Ok(vec![]) };
        let Some(d) = tdecl(t) else { return Ok(vec![]) };
        let d = p.d(d);
        if d.inv.is_empty() {
            return Ok(vec![]);
        }
        let mut t2 = St::new(d.m);
        t2.clause = true;
        t2.cx.gen = self.top.cx.gen.clone();
        for (k, g) in cx.gen.iter() {
            t2.gen(k, *g);
        }
        t2.gb = d.gens.iter().map(|(g, bs)| (g.clone(), bs.clone())).collect();
        let c = self.top.cx.clone();
        for (g, b) in d.gens.iter().zip(targs(t)) {
            if let Ok(v) = self.cv(b, &c) {
                t2.gen(&g.0, v);
            }
        }
        t2.rec = Some(r.clone());
        let mut o = vec![];
        for x in &d.inv {
            let v = self.ev(x, &mut t2)?;
            o.push(self.t(&v)?);
        }
        Ok(o)
    }
    /// The same value, bit for bit: the equality of all that is known here.
    pub fn eq(&mut self, a: &Val, b: &Val, dep: u32) -> R<T> {
        self.equal(a, b, dep, false)
    }
    /// `==` of a program, by which a NaN is equal to nothing and both zeros are equal (6.3).
    pub fn eq_said(&mut self, a: &Val, b: &Val) -> R<T> {
        self.equal(a, b, 0, true)
    }
    fn equal(&mut self, a: &Val, b: &Val, dep: u32, said: bool) -> R<T> {
        if !said && same(a, b) {
            return Ok(tru(true));
        }
        let p = self.p.clone();
        Ok(match (a, b) {
            (Val::T(x), Val::T(y)) if sort(*x) == sort(*y) => eq(*x, *y),
            (Val::Obj(x, t), Val::Obj(y, u)) if said && (may_be_nan(t) || may_be_nan(u)) => {
                if [t, u].iter().any(|t| t.as_ref().is_some_and(|t| ntype(t) == "vec")) {
                    app("f:vec==", vec![T(x.0.min(y.0)), T(x.0.max(y.0))], Sort::Bool)
                } else {
                    let ((n, a), (m, b)) = (ordered(*x), ordered(*y));
                    and(vec![not(n), not(m), eq(a, b)])
                }
            }
            (Val::Obj(x, _), Val::Obj(y, _)) => eq(*x, *y),
            (Val::Uni(x), Val::Uni(y)) => {
                let mut r = vec![eq(x.tag, y.tag)];
                if dep < 2 {
                    if let Some(d) = x.ty.as_ref().and_then(tdecl) {
                        for (i, (c, fs)) in p.d(d).cases.iter().enumerate() {
                            for (f, _) in fs {
                                let (u, v) = (x.p(self, c, f)?, y.p(self, c, f)?);
                                let e = self.equal(&u, &v, dep + 1, said)?;
                                r.push(imp(eq(x.tag, int(i as i64)), e));
                            }
                        }
                    }
                }
                and(r)
            }
            (Val::Rec(x), Val::Rec(y)) if dep < 4 => {
                let mut r = vec![];
                for (n, _) in x.ft.iter() {
                    let (u, v) = (x.f(self, n)?, y.f(self, n)?);
                    r.push(self.equal(&u, &v, dep + 1, said)?);
                }
                and(r)
            }
            (Val::Arr(x), Val::Arr(y)) => {
                let i = bound(Sort::Int);
                self.bound.push(i);
                let g = (|| {
                    let (u, v) = (x.get(self, i)?, y.get(self, i)?);
                    self.equal(&u, &v, dep + 1, said)
                })();
                self.bound.pop();
                and(vec![eq(x.len, y.len), forall(vec![i], imp(between(int(0), i, x.len), g?))])
            }
            _ => fresh("eq", Sort::Bool),
        })
    }
    /// A function of which only the type of its result is known. The type is part of its name: what holds for the
    /// results of one type would else be taken for those of another.
    pub(super) fn uf(&mut self, name: &str, vals: &[Val], ty: &Option<Ty>, cx: &Cx) -> Val {
        let mut n = format!("f:{name}");
        if let Some(t) = int_of(ty) {
            n += &format!(":{t}");
        }
        let mut ts = vec![];
        for v in vals {
            match v {
                Val::T(t) | Val::Obj(t, _) => ts.push(*t),
                _ => {
                    self.keep.push(v.clone());
                    n += &format!("@{}", ptr(v));
                }
            }
        }
        self.named(ty, &n, &ts, cx)
    }
    /// the owned objects that hang on a value, or the longest way through owners: a number of its own, with its parts said
    pub(super) fn hangs(&mut self, v: &Val, far: bool, deep: u32) -> R<T> {
        if matches!(v, Val::T(_)) {
            return Ok(int(0));
        }
        self.keep.push(v.clone());
        let r = cst(&format!("{}@{}", if far { "depth_of" } else { "objects_of" }, ptr(v)), Sort::Int);
        self.fact(le(int(0), r));
        if deep == 0 {
            return Ok(r);
        }
        // Behind a branch the count is the count of the value the branch chose.
        let pick = match v {
            Val::Rec(q) => q.pick.get().cloned(),
            Val::Uni(u) => u.pick.get().cloned(),
            _ => None,
        };
        if let Some((c, a, b)) = pick {
            let (a, b) = (self.hangs(&a, far, deep)?, self.hangs(&b, far, deep)?);
            self.fact(eq(r, ite(c, a, b)));
        }
        let p = self.p.clone();
        let own = |t: &Option<Ty>| t.as_ref().map_or(false, |t| ntype(t) == "own");
        let tot = |vc: &mut Vc, parts: Vec<(Val, bool)>| -> R<T> {
            let mut s = int(0);
            for (x, o) in parts {
                let mut n = vc.hangs(&x, far, deep - 1)?;
                if o {
                    n = add(n, int(1));
                }
                s = if far { ite(le(s, n), n, s) } else { add(s, n) };
            }
            Ok(s)
        };
        match v {
            Val::Uni(u) => {
                let Some(d) = u.ty.as_ref().and_then(tdecl) else { return Ok(r) };
                let mut all = int(0);
                for (i, (c, fs)) in p.d(d).cases.iter().enumerate() {
                    let mut parts = vec![];
                    for (f, _) in fs {
                        let t = self.case_ty(&u.ty, c, f);
                        parts.push((u.p(self, c, f)?, own(&t)));
                    }
                    let s = tot(self, parts)?;
                    all = ite(eq(u.tag, int(i as i64)), s, all);
                }
                self.fact(eq(r, all));
            }
            Val::Rec(q) => {
                let mut parts = vec![];
                for (n, t) in q.ft.iter() {
                    parts.push((q.f(self, n)?, own(t)));
                }
                let s = tot(self, parts)?;
                self.fact(eq(r, s));
            }
            _ => {}
        }
        Ok(r)
    }
}

/// Which integer types a bound admits, by the name it is written with: 0 every integer type,
/// 1 the register words, 2 the unsigned ones, 3 the signed ones.
pub(super) fn int_kind(bs: &[Str]) -> Option<u8> {
    let has = |n: &str| bs.iter().any(|b| &**b == n);
    if has("register_word") {
        Some(1)
    } else if has("unsigned") {
        Some(2)
    } else if has("signed") {
        Some(3)
    } else if has("integer") || has("word") || has("wide[integer]") {
        Some(0)
    } else {
        None
    }
}

/// A float, a vector or a parameter that may stand for one.
pub fn may_be_nan(t: &Option<Ty>) -> bool {
    t.as_ref().is_some_and(|t| match &*deref(t) {
        Tk::N(n, ..) => is_float(n) || &**n == "vec",
        Tk::G(_) => true,
        _ => false,
    })
}

/// A float that the program computes: the bits of a NaN are those that the hardware chose this time.
pub(super) fn computed(v: Val) -> Val {
    match v {
        Val::Obj(c, t) if may_be_nan(&t) => {
            let nan = if t.as_ref().is_some_and(|t| ntype(t) == "vec") { app("f:nans", vec![c], Sort::Bool) } else { ordered(c).0 };
            Val::Obj(ite(nan, app("f:chosen", vec![c, fresh("v", Sort::V)], Sort::V), c), t)
        }
        v => v,
    }
}

/// Whether a float is a NaN, and its place in the order of the others, in which both zeros have one place. Equal values
/// have equal places, and not the other way round.
pub(super) fn ordered(x: T) -> (T, T) {
    if let (Op::Ite, [_, chosen, c]) = (&node(x).op, &node(x).a[..]) {
        if matches!(&node(*chosen).op, Op::App(n) if &**n == "f:chosen") && node(*chosen).a[0] == *c {
            return ordered(*c);
        }
    }
    if let Op::Const(n) = &node(x).op {
        let place = match n.strip_prefix("flt:").and_then(|n| n.split_once(':')) {
            Some(("f32", v)) => v.parse::<f32>().ok().map(|v| v.to_bits() as i64),
            Some(("f64", v)) => v.parse::<f64>().ok().map(|v| v.to_bits() as i64),
            _ => None,
        };
        if n.starts_with("flt:") {
            let place = place.map_or_else(|| app("f:place", vec![x], Sort::Int), int);
            return (tru(false), place);
        }
    }
    (app("f:nan", vec![x], Sort::Bool), app("f:place", vec![x], Sort::Int))
}
