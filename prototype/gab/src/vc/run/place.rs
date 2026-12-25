//! Names and places: what a variable, a field, an element is in a state.
use super::*;

/// The expression a body returns where it says no more than which part of an argument it is:
/// one return, behind guards that fail and call nothing before it.
fn returned_place(d: &Decl) -> Option<&Ex> {
    let b = d.body.as_ref()?;
    let (last, guards) = b.split_last()?;
    let Sk::Return(Some(e), End::None, None, _) = &last.k else { return None };
    let guard = |s: &S| match &s.k {
        Sk::If(c, a, None) => {
            let mut call = false;
            walk_e(c, &mut |x| {
                if let At::E(e) = x {
                    call |= matches!(e.k, K::Call(_));
                }
            });
            !call && matches!(&a[..], [S { k: Sk::Return(None, _, Some(_), _), .. }])
        }
        _ => false,
    };
    guards.iter().all(guard).then_some(e)
}

/// Does the body of the function say no more than which part of an argument the result borrows for writing?
fn names_place(p: &Prog, f: usize) -> bool {
    let d = p.d(f);
    d.sig.as_ref().is_some_and(|s| is_mut(&s.1))
        && (d.known() == ("unwritten", "filled_mut") || returned_place(d).is_some())
}

impl Vc {
    pub(super) fn look(&mut self, n: &str, st: &St) -> R<Val> {
        if let Some(v) = st.env.get(n) {
            let v = v.clone();
            return self.val(v, st);
        }
        if let Some(r) = &st.rec {
            if r.has(n) {
                return r.f(self, n);
            }
        }
        if let Some(t) = st.cx.gen.get(n) {
            return Ok(Val::T(*t));
        }
        if n == "result" {
            if let Some(v) = &st.res {
                return Ok(v.clone());
            }
        }
        if n == "error" {
            if let Some(v) = &st.err {
                return Ok(v.clone());
            }
        }
        let p = self.p.clone();
        if let Some(Ent::D(d)) = p.find(st.cx.m, n) {
            return self.ent(d);
        }
        if n.len() == 1 && n.chars().all(|c| c.is_uppercase()) {
            return Ok(Val::Obj(fresh("generic", Sort::V), None));
        }
        bad(format!("name {n}"))
    }
    pub fn val(&mut self, mut v: Val, st: &St) -> R<Val> {
        while let Val::Ref(r, c) = &v {
            v = self.getp(st, &r.clone(), &c.clone())?;
        }
        Ok(v)
    }
    pub(super) fn ent(&mut self, d: usize) -> R<Val> {
        let p = self.p.clone();
        // Planted for `store-fuzz`: a lookup that finds a declaration and reads it
        // without either read being written down.
        let d = if crate::vc::prog::PLANT.load(std::sync::atomic::Ordering::Relaxed) == 2 {
            p.decl_raw(d)
        } else {
            p.d(d)
        };
        match &*d.kind {
            "const" => {
                if let Some(x) = &d.val {
                    let mut t2 = St::new(d.m);
                    t2.clause = true;
                    return self.ev(x, &mut t2);
                }
                let cx = self.top.cx.clone();
                Ok(self.named(&d.ty, &format!("const:{}.{}", p.m(d.m).name, d.name), &[], &cx))
            }
            "fn" => Ok(obj(&format!("fn:{}", d.name), None)),
            "static" | "declare" | "role" => Ok(obj(&format!("ent:{}", d.name), None)),
            _ => bad(format!("entity {}", d.name)),
        }
    }
    pub(super) fn getp(&mut self, st: &St, root: &str, ch: &[Step]) -> R<Val> {
        let (root, ch) = self.behind(st, root, ch)?;
        let mut v = self.look(&root, st)?;
        for s in &ch {
            v = self.sub(&v, s)?;
        }
        Ok(v)
    }
    /// The place itself, behind every borrow on the way to it.
    pub(super) fn behind(&mut self, st: &St, root: &str, ch: &[Step]) -> R<(Str, Vec<Step>)> {
        let (mut r, mut c): (Str, Vec<Step>) = (root.into(), ch.to_vec());
        'next: for _ in 0..64 {
            let Some(mut v) = st.env.get(&r).cloned() else { return Ok((r, c)) };
            let mut i = 0;
            loop {
                if let Val::Ref(to, way) = &v {
                    let mut n = (**way).clone();
                    n.extend_from_slice(&c[i..]);
                    (r, c) = (to.clone(), n);
                    continue 'next;
                }
                if i == c.len() {
                    return Ok((r, c));
                }
                v = self.sub(&v, &c[i])?;
                i += 1;
            }
        }
        bad("borrows of borrows")
    }
    /// The type of a payload, with the arguments of the union in it.
    pub(super) fn case_ty(&self, ty: &Option<Ty>, c: &str, f: &str) -> Option<Ty> {
        let ty = ty.as_ref()?;
        let d = self.p.d(tdecl(ty)?);
        let t = &d.cases.iter().find(|x| &*x.0 == c)?.1.iter().find(|y| &*y.0 == f)?.1;
        let arg = d.gens.iter().position(|g| ntype(t) == &*g.0 || matches!(&**t, Tk::G(x) if *x == g.0));
        arg.and_then(|k| targs(ty).get(k).cloned()).or_else(|| Some(t.clone()))
    }
    /// The type that a place has of itself, whatever the borrow says through which it is written.
    fn type_of_place(&mut self, st: &St, r: &str, c: &[Step]) -> R<Option<Ty>> {
        let Some((last, way)) = c.split_last() else { return Ok(st.ty.get(r).cloned().flatten().map(|t| deref(&t))) };
        let v = self.getp(st, r, way)?;
        Ok(match (&v, last) {
            (Val::Rec(x), Step::F(f)) => x.t(f).map(|t| deref(&t)),
            (Val::Arr(a), Step::I(_)) => a.ety.as_ref().map(deref),
            (Val::Uni(u), Step::P(c, f)) => {
                self.case_ty(&u.ty, c, f).map(|t| deref(&t))
            }
            _ => None,
        })
    }
    /// What was written through a borrow lies in the range of the place.
    pub(super) fn stays_in_range(&mut self, st: &mut St, (r, c): (&str, &[Step]), t: &Option<Ty>, l: i64) -> R<()> {
        let (r, c) = self.behind(st, r, c)?;
        let own = self.type_of_place(st, &r, &c)?;
        if let (Some(own), Some(t)) = (&own, t) {
            if self.sym_ends(&Some(own.clone()), st).is_none()
                && (!matches!(&**own, Tk::N(_, _, _, Some(_))) || matches!(&*deref(t), Tk::N(n, ..) if matches!(ntype(own), x if x != &**n)))
            {
                return Ok(());
            }
            let v = self.getp(st, &r, &c)?;
            let v = self.val(v, st)?;
            self.coerce(st, &Some(own.clone()), &v, l, "what is written through the borrow")?;
        }
        Ok(())
    }
    /// The value for another state, where the names behind its borrows mean something else.
    pub(super) fn detached(&mut self, v: &Val, st: &St, depth: usize) -> R<Val> {
        let p = self.p.clone();
        let v = self.val(v.clone(), st)?;
        Ok(match &v {
            _ if depth > 3 => v,
            Val::Rec(r) => {
                let mut o = r.clone();
                let mut clean = r.clean.get();
                for (n, t) in r.ft.iter() {
                    if t.as_ref().is_some_and(|t| targets(&p, t, 0).is_empty()) {
                        continue;
                    }
                    let x = r.f(self, n)?;
                    if matches!(x, Val::Ref(..) | Val::Rec(_) | Val::Uni(_)) {
                        let x = self.detached(&x, st, depth + 1)?;
                        clean &= clean_top(&x);
                        o = o.set(n, x);
                    }
                }
                o.clean.set(clean);
                Val::Rec(o)
            }
            Val::Uni(u) if u.ty.as_ref().is_some_and(|t| !targets(&p, t, 0).is_empty()) => {
                let (from, st) = (u.clone(), Rc::new(st.clone()));
                let w = Uni::new(
                    u.ty.clone(),
                    u.tag,
                    Rc::new(move |vc, c, n| {
                        let x = from.p(vc, c, n)?;
                        vc.detached(&x, &st, 1)
                    }),
                );
                if !u.clean.get() {
                    w.clean.set(false);
                }
                Val::Uni(w)
            }
            _ => v,
        })
    }
    pub(super) fn sub(&mut self, v: &Val, s: &Step) -> R<Val> {
        match (v, s) {
            (Val::Arr(a), Step::I(i)) => a.get(self, *i),
            (Val::Arr(a), Step::S(lo, n)) => {
                let (a, lo) = (a.clone(), *lo);
                let d = a.dirty.borrow().iter().map(|k| sub(*k, lo)).collect();
                let (cl, al) = (a.clean.get(), a.all.get());
                let r = Arr::new(a.ety.clone(), *n, None, Rc::new(move |vc, i| a.get(vc, add(lo, i))));
                r.owed(d, al);
                if cl {
                    r.clean.set(true);
                    r.all.set(false);
                }
                Ok(Val::Arr(r))
            }
            (Val::Rec(r), Step::F(f)) if r.has(f) => r.f(self, f),
            (Val::Uni(u), Step::P(c, f)) => u.p(self, c, f),
            (Val::Obj(..), Step::W) => self.filled(v),
            _ => Ok(self.unknown()),
        }
    }
    pub(super) fn setp(&mut self, st: &mut St, root: &str, ch: &[Step], new: Val) -> R<()> {
        let (root, ch) = self.behind(st, root, ch)?;
        let Some(v) = st.env.get(&root).cloned() else { return Ok(()) };
        let n = self.put(&v, &ch, new)?;
        st.env.insert(root, n);
        Ok(())
    }
    /// The borrow in a part of a value is another one from now on.
    pub(super) fn set_borrow(&mut self, st: &mut St, root: &str, ch: &[Step], new: Val) -> R<()> {
        let Some((last, way)) = ch.split_last() else {
            st.env.insert(root.into(), new);
            return Ok(());
        };
        let (root, mut way) = self.behind(st, root, way)?;
        way.push(last.clone());
        let Some(v) = st.env.get(&root).cloned() else { return Ok(()) };
        let n = self.put(&v, &way, new)?;
        st.env.insert(root, n);
        Ok(())
    }
    pub(super) fn put(&mut self, v: &Val, ch: &[Step], new: Val) -> R<Val> {
        let Some(s) = ch.first() else { return Ok(new) };
        // A part of a part, and an element of one, is a part or an element of the whole.
        if let (Step::S(lo, _), Some(next)) = (s, ch.get(1)) {
            let next = match next {
                Step::I(i) => Step::I(add(*lo, *i)),
                Step::S(i, n) => Step::S(add(*lo, *i), *n),
                Step::F(_) | Step::W | Step::P(..) => return Ok(v.clone()),
            };
            let way: Vec<Step> = std::iter::once(next).chain(ch[2..].iter().cloned()).collect();
            return self.put(v, &way, new);
        }
        Ok(match (v, s) {
            (Val::Arr(a), Step::S(lo, n)) => {
                let Val::Arr(new) = new else { return Ok(v.clone()) };
                let (old, lo, n) = (a.clone(), *lo, *n);
                let mut d = old.dirty.borrow().clone();
                d.extend(new.dirty.borrow().iter().map(|k| add(lo, *k)));
                let (cl, al) = (old.clean.get() && new.clean.get(), old.all.get() || new.all.get());
                let get = move |vc: &mut Vc, i: T| {
                    let (x, y) = (new.get(vc, sub(i, lo))?, old.get(vc, i)?);
                    choose(vc, between(lo, i, add(lo, n)), &x, &y)
                };
                let r = Arr::new(a.ety.clone(), a.len, None, Rc::new(get));
                r.owed(d, al);
                if cl {
                    r.clean.set(true);
                    r.all.set(false);
                }
                Val::Arr(r)
            }
            (Val::Uni(u), Step::P(c, f)) => {
                let o = u.p(self, c, f)?;
                let n = self.put(&o, &ch[1..], new)?;
                Val::Uni(u.store(c, f, n))
            }
            (Val::Arr(a), Step::I(i)) => {
                let o = a.get(self, *i)?;
                let n = self.put(&o, &ch[1..], new)?;
                Val::Arr(a.store(*i, n))
            }
            (Val::Rec(r), Step::F(f)) => {
                let o = r.f(self, f)?;
                let n = self.put(&o, &ch[1..], new)?;
                Val::Rec(r.set(f, n))
            }
            (Val::Obj(t, ty), Step::W) => {
                // Memory that holds as many values as before, and these.
                let old = self.filled(v)?;
                let new = self.put(&old, &ch[1..], new)?;
                let (Val::Arr(old), Val::Arr(_)) = (&old, &new) else { return Ok(v.clone()) };
                let now = Val::Obj(fresh("filled", sort(*t)), ty.clone());
                let after = self.filled(&now)?;
                let Val::Arr(a) = &after else { return Ok(v.clone()) };
                self.fact(eq(a.len, old.len));
                let same = self.eq(&after, &new, 0)?;
                self.fact(same);
                now
            }
            _ => v.clone(),
        })
    }
    /// The values that `unwritten` memory holds.
    fn filled(&mut self, v: &Val) -> R<Val> {
        let p = self.p.clone();
        let Val::Obj(_, Some(t)) = v else { return Ok(self.unknown()) };
        let mut t = deref(t);
        while ntype(&t) == "own" {
            t = targs(&t)[0].clone();
        }
        let Some(f) = p.method(&t, "filled") else { return Ok(self.unknown()) };
        let mut b = Bind::default();
        let Some(sg) = &p.d(f).sig else { return Ok(self.unknown()) };
        p.unify(&deref(&sg.0[0].1), &t, &mut b);
        let st = self.top.clone();
        self.pure(f, &[v.clone()], &Some(p.subst(&sg.1, &b)), &st, Some(&b))
    }
    /// The place that a call names whose body says no more than where it lies: writing there is writing in the argument.
    pub(super) fn named_place(&mut self, f: usize, vals: &[Val], at: &[Option<(Str, Vec<Step>)>], b: &Bind, st: &St)
        -> R<Option<(Str, Vec<Step>)>> {
        let p = self.p.clone();
        let d = p.d(f);
        let Some(sg) = &d.sig else { return Ok(None) };
        if !names_place(&p, f) || self.depth > 5 {
            return Ok(None);
        }
        if d.known() == ("unwritten", "filled_mut") {
            let Some(Some((r, c))) = at.first().cloned() else { return Ok(None) };
            if !matches!(self.getp(st, &r, &c)?, Val::Obj(_, Some(_))) {
                return Ok(None);
            }
            let mut c = c;
            c.push(Step::W);
            return Ok(Some((r, c)));
        }
        let Some(e) = returned_place(d) else { return Ok(None) };
        let e = if let K::Un(o, x) = &e.k { if &**o == "&mut" { x } else { e } } else { e };
        let mut inner = self.callst(f, vals, b, st);
        self.depth += 1;
        let way = self.place(e, &mut inner);
        self.depth -= 1;
        let Some((r, c)) = way? else { return Ok(None) };
        let Some(i) = sg.0.iter().position(|x| x.0 == r) else { return Ok(None) };
        let Some(Some((root, mut way))) = at.get(i).cloned() else { return Ok(None) };
        way.extend(c);
        Ok(Some((root, way)))
    }
    /// root and steps of a place, its indices evaluated and decided
    pub(super) fn place(&mut self, e: &Ex, st: &mut St) -> R<Option<(Str, Vec<Step>)>> {
        Ok(match &e.k {
            K::Id(n) => {
                if st.env.contains_key(n) || st.rec.as_ref().map_or(false, |r| r.has(n)) {
                    Some((n.clone(), vec![]))
                } else {
                    None
                }
            }
            K::Un(o, x) if &**o == "*" => self.place(x, st)?,
            K::Fld(a, f) => self.place(a, st)?.map(|mut p| {
                p.1.push(Step::F(f.clone()));
                p
            }),
            K::Idx(a, x) => {
                let Some(mut p) = self.place(a, st)? else { return Ok(None) };
                let v = self.getp(st, &p.0, &p.1)?;
                if let K::Rng(..) = &x.k {
                    let (Val::Arr(v), (lo, hi)) = (&v, self.part(x, st)?) else { return Ok(None) };
                    let inside = and(vec![le(int(0), lo), le(lo, hi), le(hi, v.len)]);
                    self.ob(st, "index", e.l, inside, format!("{} part", txt(e)));
                    p.1.push(Step::S(lo, sub(hi, lo)));
                    return Ok(Some(p));
                }
                let i = self.ev(x, st)?;
                let (Val::Arr(v), Val::T(i)) = (&v, &i) else { return Ok(None) };
                self.ob(st, "index", e.l, between(int(0), *i, v.len), txt(e));
                p.1.push(Step::I(*i));
                Some(p)
            }
            K::Call(c) if c.fun.is_some_and(|f| names_place(&self.p, f)) => match self.ev(e, st)? {
                Val::Ref(r, c) => Some((r, (*c).clone())),
                _ => None,
            },
            _ => None,
        })
    }
}
