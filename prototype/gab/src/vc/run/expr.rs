//! Expressions: the value of each, and what must hold for it to have one.
use super::*;
use super::value::{computed, may_be_nan, ordered};

/// The type that a parameter stands for in the call that is looked at.
pub(super) fn instance(t: &Option<Ty>, st: &St) -> Option<Ty> {
    match t.as_deref() {
        Some(Tk::G(g)) => st.tb.get(g).or(t.as_ref()).cloned(),
        _ => t.clone(),
    }
}

impl Vc {
    /// The type of a value that a generic body makes, for the call that is looked at.
    pub(super) fn made_type(&self, t: &Option<Ty>, st: &St) -> Option<Ty> {
        t.as_ref().map(|t| self.p.subst(t, &st.tb))
    }
    pub(super) fn evt(&mut self, e: &Ex, st: &mut St) -> R<T> {
        let v = self.ev(e, st)?;
        let v = self.val(v, st)?;
        self.int(&v)
    }
    pub(super) fn evb(&mut self, e: &Ex, st: &mut St) -> R<T> {
        let v = self.ev(e, st)?;
        let v = self.val(v, st)?;
        Ok(match v {
            Val::T(t) if sort(t) == Sort::Bool => t,
            _ => fresh("b", Sort::Bool),
        })
    }
    pub(super) fn evv(&mut self, e: &Ex, st: &mut St) -> R<Val> {
        let v = self.ev(e, st)?;
        self.val(v, st)
    }
    /// An array that a callee has written from the front on is read there and nowhere else.
    fn written_part(&mut self, a: &Ex, x: &Ex, e: &Ex, st: &mut St) -> R<()> {
        let Some((n, prefix)) = super::written::expr_prefix(a) else { return Ok(()) };
        let Some(w) = self.front_at(st, &n, &prefix) else { return Ok(()) };
        if st.clause {
            return Ok(());
        }
        let some = if let K::Rng(..) = &x.k {
            let (lo, hi) = self.part(x, &mut st.clause())?;
            or(vec![le(hi, lo), le(hi, w)])
        } else {
            lt(self.at_int(x, st)?, w)
        };
        self.ob(st, "unwritten", e.l, some, txt(e));
        Ok(())
    }
    pub(super) fn part(&mut self, r: &Ex, st: &mut St) -> R<(T, T)> {
        let K::Rng(o, a, b) = &r.k else { return bad("range") };
        let (lo, hi) = (self.evt(a, st)?, self.evt(b, st)?);
        Ok((lo, if &**o == "..<" { hi } else { add(hi, int(1)) }))
    }
    pub fn ev(&mut self, e: &Ex, st: &mut St) -> R<Val> {
        if let K::Call(c) = &e.k {
            if matches!(&*txt(&c.f), "matrix.rows" | "matrix.columns" | "matrix.inner") {
                return Ok(Val::T(int(std::env::var("SHAPE").ok().and_then(|x| x.parse().ok()).unwrap_or(16))));
            }
            if txt(&c.f) == "target.has" {
                let (key, _) = when_key(e);
                return Ok(Val::T(cst(&format!("when!{key}"), Sort::Bool)));
            }
        }
        let p = self.p.clone();
        let cx = st.cx.clone();
        Ok(match &e.k {
            K::Lit(k, s, n) => match &**k {
                "INT" => {
                    if e.ty.as_ref().map_or(false, |t| is_float(ntype(t))) {
                        float_of(s, &e.ty)
                    } else {
                        Val::T(crate::vc::term::num(crate::vc::big::Big::parse(s).ok_or("number")?))
                    }
                }
                "CHAR" => Val::T(crate::vc::term::num(crate::vc::big::Big::parse(s).ok_or("character")?)),
                "FLOAT" => float_of(s, &e.ty),
                "STRING" => {
                    let (s, u8_) = (format!("str:{s}"), Some(crate::vc::prog::named("u8")));
                    Val::Arr(Arr::new(
                        u8_.clone(),
                        int(*n),
                        None,
                        Rc::new(move |vc, i| Ok(vc.named(&u8_, &s, &[i], &cx))),
                    ))
                }
                _ => Val::T(tru(&**s == "true")),
            },
            K::Id(n) => {
                // a parameter that is a case, `S: Side`
                let case = st.tb.get(n).cloned().filter(|_| !st.env.contains_key(n));
                match case.as_deref() {
                    Some(Tk::C(c)) if c.starts_with('.') => self.unit(&e.ty, &c[1..])?,
                    _ => self.look(n, st)?,
                }
            }
            K::Dot(n) => self.unit(&e.ty, n)?,
            K::Uninit => self.fresh(&self.made_type(&e.ty, st), &cx),
            K::Arr(x) => {
                let mut v = vec![];
                for y in x {
                    v.push(self.part_value(y, st)?);
                }
                let ty = self.made_type(&e.ty, st);
                let et = match ty.as_deref() {
                    Some(Tk::A(_, t)) => some(t),
                    _ => vec_of(&ty).map(|x| x.0),
                };
                let n = v.len();
                if n == 0 {
                    return Ok(Val::Arr(Arr::new(et, int(0), None, Rc::new(|vc, _| Ok(vc.unknown())))));
                }
                let dirty: Vec<T> = v
                    .iter()
                    .enumerate()
                    .filter(|x| !clean_top(x.1))
                    .map(|x| int(x.0 as i64))
                    .collect();
                let table = table(&v);
                let a = Arr::new(
                    et,
                    int(n as i64),
                    None,
                    Rc::new(move |vc, i| {
                        if let Some(k) = small(i) {
                            if k >= 0 && (k as usize) < v.len() {
                                return Ok(v[k as usize].clone());
                            }
                        }
                        if let Some((name, low, high)) = &table {
                            let x = app(name, vec![i], Sort::Int);
                            vc.wf(and(vec![le(int(*low), x), le(x, int(*high))]), &[i]);
                            return Ok(Val::T(x));
                        }
                        let mut r = v[v.len() - 1].clone();
                        for j in (0..v.len() - 1).rev() {
                            r = choose(vc, eq(i, int(j as i64)), &v[j], &r)?;
                        }
                        Ok(r)
                    }),
                );
                a.owed(dirty, false);
                let r = Val::Arr(a);
                self.check_inv(&r, st, e.l, "array")?;
                r
            }
            K::Rep(a, n) => {
                let v = self.evv(a, st)?;
                let n = self.evt(n, st)?;
                let ty = self.made_type(&e.ty, st);
                let et = match ty.as_deref() {
                    Some(Tk::A(_, t)) => some(t),
                    _ => vec_of(&ty).map(|x| x.0),
                };
                let cl = clean_top(&v);
                let a = Arr::new(et, n, None, Rc::new(move |_, _| Ok(v.clone())));
                if !cl {
                    a.owed(vec![], true);
                }
                let r = Val::Arr(a);
                self.check_inv(&r, st, e.l, "array")?;
                r
            }
            K::Un(o, x) => match &**o {
                "!" => Val::T(not(self.evb(x, st)?)),
                "-" => {
                    let v = self.evv(x, st)?;
                    if let Val::T(t) = v {
                        let r = mul(int(-1), t);
                        let hint = if int_of(&e.ty).is_none() { x.ty.clone() } else { e.ty.clone() };
                        self.fit_with(st, &hint, e, r, "overflow")?;
                        Val::T(r)
                    } else {
                        Val::Obj(fresh("v", Sort::V), e.ty.clone())
                    }
                }
                "~" => {
                    let v = self.evv(x, st)?;
                    match (v, int_of(&instance(&e.ty, st))) {
                        (Val::T(t), Some(n)) => Val::T(word::complement(t, width(&n), n.starts_with('i'))),
                        _ => self.fresh(&e.ty, &cx),
                    }
                }
                "&mut" | "&out" => {
                    self.lanes(x, st, true, e.l);
                    if let Some((r, c)) = self.place(x, st)? {
                        Val::Ref(r, Rc::new(c))
                    } else {
                        self.ev(x, st)?
                    }
                }
                _ => self.ev(x, st)?,
            },
            K::As(a, _) => {
                let v = self.evv(a, st)?;
                let it = int_of(&instance(&e.ty, st));
                let ve = vec_of(&e.ty);
                match (&v, &ve) {
                    (Val::Arr(w), Some((et, _))) => {
                        if int_of(&some(et)).is_some() || self.sym_ends(&some(et), st).is_some() {
                            let j = fresh("j", Sort::Int);
                            if let Val::T(x) = w.get(self, j)? {
                                let n = st.pc.len();
                                st.pc.push(between(int(0), j, w.len));
                                if !st.clause {
                                    let g = self.rng(et, x, &cx)?;
                                    self.ob(st, "conversion", e.l, g, txt(e));
                                }
                                st.pc.truncate(n);
                                let w2 = w.clone();
                                let a = Arr::new(
                                    some(et),
                                    w.len,
                                    None,
                                    Rc::new(move |vc, i| w2.get(vc, i)),
                                );
                                a.owed(w.dirty.borrow().clone(), w.all.get());
                                if w.clean.get() {
                                    a.clean.set(true);
                                    a.all.set(false);
                                }
                                return Ok(Val::Arr(a));
                            }
                        }
                        return Ok(v);
                    }
                    (Val::Arr(_), _) if matches!(e.ty.as_deref(), Some(Tk::A(..))) => return Ok(v),
                    _ => {}
                }
                if let (Val::T(x), Some(p), Some(_)) =
                    (&v, e.ty.as_ref().and_then(|t| digits(ntype(t))), int_of(&a.ty).filter(|_| !st.clause))
                {
                    self.ob(st, "conversion", e.l, held_by(*x, p), txt(e));
                }
                let sym = self.sym_ends(&e.ty, st);
                let has_it = it.is_some();
                match (v, it) {
                    (Val::Uni(u), _) if has_it || sym.is_some() => {
                        let Some(d) = u.ty.as_ref().and_then(tdecl) else { return Ok(self.fresh(&e.ty, &cx)) };
                        let codes = &p.d(d).codes;
                        let exact = |n: i128| crate::vc::term::num(crate::vc::big::Big::from128(n));
                        let last = codes.last().map_or(0, |c| *c);
                        let all = codes.iter().enumerate().rev().skip(1);
                        let t = all.fold(exact(last), |r, (i, c)| ite(eq(u.tag, int(i as i64)), exact(*c), r));
                        if !st.clause {
                            self.fit(st, e, t, "conversion")?;
                        }
                        Val::T(t)
                    }
                    (Val::T(t), _) if sort(t) == Sort::Int && (has_it || sym.is_some()) => {
                        if !st.clause {
                            self.fit(st, e, t, "conversion")?;
                        }
                        Val::T(t)
                    }
                    _ => self.fresh(&e.ty, &cx),
                }
            }
            K::Bin(o, a, b) => self.bin(e, o, a, b, st)?,
            K::Rng(..) => return bad("range"),
            K::Gen(a, _) => self.ev(a, st)?,
            K::Idx(a, _) if is_group(&a.ty) => {
                self.gmem(e, st, false)?;
                self.fresh(&e.ty, &cx)
            }
            K::Idx(a, x) => {
                self.written_part(a, x, e, st)?;
                let mut v = self.evv(a, st)?;
                if vec_of(&a.ty).is_some() {
                    v = Val::Arr(self.lanes_of(&v, &a.ty, &cx));
                }
                if let K::Rng(..) = &x.k {
                    let (lo, hi) = self.part(x, st)?;
                    let Val::Arr(v) = v else { return Ok(self.fresh(&e.ty, &cx)) };
                    self.ob(
                        st,
                        "index",
                        e.l,
                        and(vec![le(int(0), lo), le(lo, hi), le(hi, v.len)]),
                        format!("{} part", txt(e)),
                    );
                    self.passed(e, st, false, e.l);
                    let d = v.dirty.borrow().iter().map(|k| sub(*k, lo)).collect();
                    let (cl, al) = (v.clean.get(), v.all.get());
                    let a = Arr::new(
                        v.ety.clone(),
                        sub(hi, lo),
                        None,
                        Rc::new(move |vc, i| v.get(vc, add(lo, i))),
                    );
                    a.owed(d, al);
                    if cl {
                        a.clean.set(true);
                        a.all.set(false);
                    }
                    return Ok(Val::Arr(a));
                }
                let i = self.evv(x, st)?;
                match (&v, &i) {
                    (Val::Arr(w), Val::T(i)) => {
                        self.ob(st, "index", e.l, between(int(0), *i, w.len), txt(e));
                        self.lanes(e, st, false, e.l);
                        w.get(self, *i)?
                    }
                    (Val::Obj(_, Some(t)), _) if ntype(t) == "space" => v,
                    _ => self.fresh(&e.ty, &cx),
                }
            }
            K::Idxn(a, x) => {
                let v = self.evv(a, st)?;
                let t = a.ty.as_ref().map(deref);
                if let Some(t) = &t {
                    if ntype(t) == "tile" {
                        for (x, n) in x.iter().zip(&targs(t)[1..]) {
                            let i = self.evt(x, st)?;
                            let n = self.cv(n, &cx)?;
                            self.ob(st, "index", e.l, between(int(0), i, n), txt(x));
                        }
                        return Ok(self.fresh(&e.ty, &cx));
                    }
                }
                self.passed(e, st, false, e.l);
                let ex = self.extents(&v, &cx)?;
                let mut rs = vec![];
                for (n, x) in x.iter().enumerate() {
                    let Val::T(m) = ex.get(self, int(n as i64))? else { return bad("extents") };
                    if let K::Rng(..) = &x.k {
                        let (lo, hi) = self.part(x, st)?;
                        self.ob(st, "index", e.l, and(vec![le(int(0), lo), le(lo, hi), le(hi, m)]), txt(x));
                        rs.push(sub(hi, lo));
                    } else {
                        let i = self.evt(x, st)?;
                        self.ob(st, "index", e.l, between(int(0), i, m), txt(x));
                        rs.push(int(1));
                    }
                }
                let r = self.fresh(&e.ty, &cx);
                if x.iter().any(|x| matches!(x.k, K::Rng(..))) {
                    let e2 = self.extents(&r, &cx)?;
                    for (n, x) in rs.iter().enumerate() {
                        let y = e2.get(self, int(n as i64))?;
                        let y = self.int(&y)?;
                        self.fact(eq(y, *x));
                    }
                }
                r
            }
            K::Fld(a, f) => {
                match a.ty.as_deref() {
                    Some(Tk::X(k, n)) if &**k == "mod" => {
                        let m = p.m(p.mod_by_name(n).ok_or("module")?);
                        // Which scheduler a program has is what its module declares; a library is for both.
                        if &**f == "by_priority" && &*m.name == "gabbro.thread" {
                            let here = p.d(self.d).m;
                            let declared = p.m(here).d.values().filter(|d| &*p.d(**d).kind == "declare");
                            let mut of = declared.filter_map(|d| p.d(*d).uses.first());
                            let t = of.find(|t| t.contains("driver[thread.") && t.contains("Scheduler]"));
                            if t.is_some() || !p.m(here).std {
                                return Ok(Val::T(tru(t.is_some_and(|t| t.contains("PriorityScheduler")))));
                            }
                        }
                        match m.d.get(f) {
                            Some(d) if matches!(&*p.d(*d).kind, "const" | "static" | "declare") => return self.ent(*d),
                            _ => return bad(f.to_string()),
                        }
                    }
                    Some(Tk::X(k, _)) if &**k == "ctor" => return self.unit(&e.ty, f),
                    Some(Tk::X(k, n)) if &**k == "type" => {
                        let t = st.tb.get(n).cloned();
                        if let Some(t) = &t {
                            for (tn, c, x, m) in p.implconst_all() {
                                if **tn == *ntype(t) && c == f {
                                    return self.ev(x, &mut St::new(*m));
                                }
                            }
                        }
                        let s = t.as_ref().map(show).unwrap_or_else(|| n.to_string());
                        return Ok(self.named(&e.ty, &format!("const:{s}.{f}"), &[], &cx));
                    }
                    Some(Tk::X(k, _)) if &**k == "plat" => {
                        return Ok(self.named(&e.ty, &format!("role:{f}"), &[], &cx))
                    }
                    None => {
                        if let K::Id(n) = &a.k {
                            if !st.env.contains_key(n) {
                                for qi in 0..p.mods_len() {
                                    let q = p.m(qi);
                                    if q.name.rsplit('.').next() == Some(n) {
                                        if let Some(d) = q.d.get(f) {
                                            if &*p.d(*d).kind == "const" {
                                                return self.ent(*d);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
                let v = self.evv(a, st)?;
                self.field(&v, f, &e.ty, &cx, &a.ty)?
            }
            K::Quant(all, ns, r, b) => {
                let mut ar = None;
                let (lo, hi) = if let K::Rng(..) = &r.k {
                    self.part(r, st)?
                } else {
                    let Val::Arr(a) = self.evv(r, st)? else { return bad("quantifier") };
                    let n = a.len;
                    ar = Some(a);
                    (int(0), n)
                };
                if let (true, Some(l), Some(h)) = (ns.len() == 1 && ar.is_none(), small(lo), small(hi)) {
                    if h - l <= 64 {
                        let mut o = vec![];
                        for i in l..h {
                            let mut t2 = st.clause();
                            t2.env.insert(ns[0].clone(), Val::T(int(i)));
                            o.push(self.evb(b, &mut t2)?);
                        }
                        return Ok(Val::T(if *all { and(o) } else { or(o) }));
                    }
                }
                let qs: Vec<T> = ns.iter().map(|_| bound(Sort::Int)).collect();
                let mut t2 = st.clause();
                let k = self.bound.len();
                self.bound.extend(&qs);
                let r = (|| {
                    for (n, q) in ns.iter().zip(&qs) {
                        let v = match &ar {
                            None => Val::T(*q),
                            Some(a) => a.get(self, *q)?,
                        };
                        t2.env.insert(n.clone(), v);
                    }
                    self.evb(b, &mut t2)
                })();
                self.bound.truncate(k);
                let dom = and(qs.iter().map(|q| between(lo, *q, hi)).collect());
                let b = r?;
                Val::T(if *all { forall(qs, imp(dom, b)) } else { exists(qs, and(vec![dom, b])) })
            }
            K::Sum(n, r, b) => self.sum(n, r, b, st)?,
            K::Orelse(a, b) => {
                let v = self.evv(a, st)?;
                let w = self.evv(b, st)?;
                choose(self, fresh("ok", Sort::Bool), &v, &w)?
            }
            K::Try(a) => {
                let v = self.ev(a, st)?;
                if let Some((mut f, mut x)) = self.fail.take() {
                    let own = self.p.d(self.d).sig.as_ref().and_then(|s| s.2.clone());
                    let has = match &x {
                        Val::Rec(r) => r.ty.as_ref().and_then(tdecl),
                        Val::Uni(u) => u.ty.as_ref().and_then(tdecl),
                        _ => None,
                    };
                    // `?` may have made the error of the function out of this one, by its `caused_by` or a case.
                    if let Some(t) = own.filter(|t| tdecl(t) != has) {
                        x = self.fresh(&Some(t), &cx);
                    }
                    self.leave(&mut f, e.l, None, Some(x))?;
                }
                v
            }
            K::Lend(a, b, _) => {
                let v = self.evv(a, st)?;
                self.ev(b, st)?;
                self.fail = Some((st.clone(), Val::Rec(made(None, vec![("value".into(), v.clone())]))));
                let Val::Obj(_, Some(_)) = &v else { return Ok(v) };
                let r = self.fresh(&e.ty, &cx);
                if let Val::Obj(..) = &r {
                    let us = Some(crate::vc::prog::named("usize"));
                    let (x, y) = (self.field(&v, "count", &us, &cx, &None)?, self.field(&r, "count", &us, &cx, &None)?);
                    if let (Val::T(x), Val::T(y)) = (x, y) {
                        self.fact(eq(x, y));
                    }
                }
                r
            }
            K::Call(c) => self.call(e, c, st)?,
        })
    }
    pub(super) fn unit(&mut self, ty: &Option<Ty>, c: &str) -> R<Val> {
        let ty = ty.as_ref().map(deref);
        if let Some(d) = ty.as_ref().and_then(tdecl) {
            let p = self.p.clone();
            if &*p.d(d).kind == "union" {
                let i = p.d(d).cases.iter().position(|x| *x.0 == *c).ok_or("case")?;
                return Ok(Val::Uni(Uni::new(ty, int(i as i64), Rc::new(|vc, _, _| Ok(vc.unknown())))));
            }
        }
        Ok(obj(&format!("case:{c}"), ty))
    }
    pub(super) fn extents(&mut self, v: &Val, cx: &Cx) -> R<Rc<Arr>> {
        let Val::Obj(_, Some(t)) = v else { return bad("extents") };
        let mut t = t.clone();
        while matches!(ntype(&t), "own" | "lent" | "common") && !targs(&t).is_empty() {
            t = targs(&t)[0].clone();
        }
        if ntype(&t) != "view" {
            return bad(format!("extents of {}", show(&t)));
        }
        let ty = Arc::new(Tk::A(show(&targs(&t)[1]).into(), crate::vc::prog::named("usize")));
        if let Val::Arr(a) = self.field(v, "extents", &Some(ty), cx, &None)? {
            Ok(a)
        } else {
            bad("extents")
        }
    }
    pub fn field(&mut self, v: &Val, n: &str, ty: &Option<Ty>, cx: &Cx, bt: &Option<Ty>) -> R<Val> {
        let p = self.p.clone();
        if let Val::Rec(r) = v {
            if r.has(n) {
                return r.f(self, n);
            }
        }
        if let Val::Arr(a) = v {
            if n == "len" || n == "count" {
                return Ok(Val::T(a.len));
            }
        }
        let t0 = match v {
            Val::Obj(_, t) => t.clone(),
            Val::Rec(r) => r.ty.clone(),
            Val::Uni(u) => u.ty.clone(),
            _ => None,
        }
        .map(|t| deref(&t));
        if let Some(g) = t0.as_ref().and_then(|t| p.method(t, n)) {
            let d = p.d(g);
            if d.body.is_some() && !p.m(d.m).std {
                for (k, c) in &d.cl {
                    if &**k == "ensures" {
                        if let K::Bin(o, a, b) = &c.k {
                            if &**o == "==" && matches!(&a.k, K::Id(x) if &**x == "result") {
                                let mut q = self.callst(g, &[v.clone()], &HashMap::default(), &St::new(cx.m));
                                return self.ev(b, &mut q);
                            }
                        }
                    }
                }
            }
        }
        if matches!(v, Val::Obj(..) | Val::Arr(_)) {
            let mut t = match v {
                Val::Obj(_, Some(t)) => some(t),
                _ => bt.clone(),
            }
            .map(|t| deref(&t));
            let mut f = None;
            for _ in 0..4 {
                let Some(x) = &t else { break };
                if n == "len" && ntype(x) == "lent" && targs(x).first().map_or(false, |y| ntype(y) == "pages") {
                    t = targs(x).first().cloned();
                    continue;
                }
                if let Some(d) = p.method(x, n) {
                    f = Some(d);
                    break;
                }
                let a = targs(x).first().cloned();
                if a.is_none() {
                    break;
                }
                t = a;
            }
            if let Some(f) = f {
                let mut st = St::new(cx.m);
                st.cx = cx.clone();
                let r = self.pure(f, &[v.clone()], ty, &st, None)?;
                let o = &p.d(f).owner;
                if sizes(o).contains(&n) || &**o == "unwritten" {
                    match &r {
                        Val::T(t) if sort(*t) == Sort::Int => self.fact(and(vec![le(int(0), *t), lt(*t, pow2(63))])),
                        Val::Arr(a) => {
                            for k in 0..4 {
                                if let Val::T(t) = a.get(self, int(k))? {
                                    self.fact(and(vec![le(int(0), t), lt(t, pow2(63))]));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                return Ok(r);
            }
        }
        // A `@field` function stands for its body, or for what its header says, as in a call with ( ).
        if let (Some(g), Val::Rec(_) | Val::Uni(_)) = (t0.as_ref().and_then(|t| p.method(t, n)), v) {
            let given = t0.as_ref().map(|t| targs(t).to_vec()).unwrap_or_default();
            let b: Bind = p.d(g).gens.iter().map(|g| g.0.clone()).zip(given).collect();
            let mut st = St::new(cx.m);
            st.cx = cx.clone();
            return self.pure(g, &[v.clone()], ty, &st, Some(&b));
        }
        Ok(if let Val::Obj(..) = v { self.uf(&format!("fld.{n}"), &[v.clone()], ty, cx) } else { self.fresh(ty, cx) })
    }
    /// the clauses of a function, with those of the interface that it implements
    pub fn clauses(&self, f: usize, kind: &str) -> Vec<Ex> {
        let d = self.p.d(f);
        let mut v: Vec<Ex> = d.cl.iter().filter(|c| &*c.0 == kind).map(|c| c.1.clone()).collect();
        if let Some(i) = d.imp {
            if v.is_empty() || kind != "requires" {
                if let Some((_, g)) = self.p.d(i).fns.iter().find(|x| x.0 == d.name) {
                    v.extend(self.p.d(*g).cl.iter().filter(|c| &*c.0 == kind).map(|c| c.1.clone()));
                }
            }
        }
        v
    }
    /// the state in which the clauses of a function are read
    pub fn callst(&mut self, f: usize, vals: &[Val], b: &Bind, st: &St) -> St {
        let p = self.p.clone();
        let d = p.d(f);
        let mut t2 = St::new(d.m);
        t2.clause = true;
        t2.tb = b.iter().map(|(k, x)| (k.clone(), p.subst(x, &st.tb))).collect();
        if let Some(s) = &d.sig {
            for ((n, t), v) in s.0.iter().zip(vals) {
                t2.env.insert(n.clone(), v.clone());
                t2.ty.insert(n.clone(), some(t));
            }
        }
        let mut gs = d.gens.clone();
        if let Some(i) = d.imp {
            if let Some((_, g)) = p.d(i).fns.iter().find(|x| x.0 == d.name) {
                gs.extend(p.d(*g).gens.iter().cloned());
            }
        }
        t2.gb = gs.iter().map(|(g, bs)| (g.clone(), bs.clone())).collect();
        for (g, bs) in gs {
            if let Some(x) = b.get(&g) {
                if let Tk::C(n) = &**x {
                    if let Some(Ent::D(q)) = p.find(p.d(self.d).m, n.rsplit('.').next().unwrap_or(n)) {
                        if &*p.d(q).kind == "fn" {
                            t2.fns.insert(g.clone(), q);
                        }
                    }
                }
                if let Ok(v) = self.cv(x, &st.cx) {
                    t2.gen(&g, v);
                }
            }
            // A function written as an argument stands inside this one, so its numbers are those of this one.
            if d.name.starts_with("literal_") && !b.contains_key(&g) {
                if let Some(v) = self.top.cx.gen.get(&g).copied() {
                    t2.gen(&g, v);
                }
            }
            // One function of an implementation names another of the same: the same type, so the same number.
            let own = p.d(self.d);
            if own.imp.is_some() && own.imp == d.imp && own.owner == d.owner && own.gens.iter().any(|x| x.0 == g) {
                if let (false, Some(v)) = (t2.cx.gen.contains_key(&g), self.top.cx.gen.get(&g).copied()) {
                    t2.gen(&g, v);
                }
            }
            if !t2.cx.gen.contains_key(&g) && bs.first().map_or(false, |b| is_int(b)) {
                let v = cst(&format!("forall:{g}"), Sort::Int);
                t2.gen(&g, v);
                self.fact(between(int(0), v, pow2(64)));
            }
        }
        t2
    }
    pub(super) fn fun(&mut self, b: &[S], st: &mut St) -> R<Val> {
        let Some(x) = b.first() else { return bad("end") };
        match &x.k {
            Sk::Return(Some(v), ..) => self.evv(v, st),
            Sk::Let(bd, _, Some(v), _) => {
                let v = self.evv(v, st)?;
                self.bind(bd, v, st, &None)?;
                self.fun(&b[1..], st)
            }
            Sk::If(c, a, e) => {
                self.fun_if(c, a, e.as_ref(), &b[1..], st)
            }
            Sk::Match(e, arms) => {
                let v0 = self.evv(e, st)?;
                if let Val::T(_) = &v0 {
                    let p = self.p.clone();
                    let mut r: Option<Val> = None;
                    for (ps, bb) in arms.iter().rev() {
                        let mut cs = vec![];
                        for q in ps {
                            match q {
                                Pat::Any => cs.push(tru(true)),
                                Pat::Val(bs) if bs.len() == 1 => {
                                    let mut s = St::new(p.d(self.d).m);
                                    let x = self.ev(&bs[0], &mut s)?;
                                    cs.push(self.eq(&v0, &x, 0)?)
                                }
                                _ => cs.push(fresh("arm", Sort::Bool)),
                            }
                        }
                        let x = self.fun_then(bb, &b[1..], &mut st.clone())?;
                        let c = or(cs);
                        r = Some(match r {
                            None => x,
                            Some(y) => choose(self, c, &x, &y)?,
                        });
                    }
                    return r.ok_or_else(|| "match".into());
                }
                // A part of a case that the value has not: any value.
                let Val::Uni(v) = v0 else { return Ok(self.unknown()) };
                let p = self.p.clone();
                let Some(d) = v.ty.as_ref().and_then(tdecl) else { return Ok(self.unknown()) };
                let d = p.d(d);
                let mut r: Option<Val> = None;
                for (ps, bb) in arms.iter().rev() {
                    let mut a = st.clone();
                    let mut c = tru(true);
                    if let Pat::Case(n, bs) = &ps[0] {
                        c = or(ps
                            .iter()
                            .filter_map(|q| {
                                if let Pat::Case(n, _) = q {
                                    d.cases.iter().position(|x| x.0 == *n).map(|i| eq(v.tag, int(i as i64)))
                                } else {
                                    None
                                }
                            })
                            .collect());
                        let fs = &d.cases.iter().find(|x| x.0 == *n).ok_or("case")?.1;
                        let mut parts = vec![];
                        for (j, (w, bd)) in bs.iter().enumerate() {
                            let f = Self::part_name(w, bd, fs, j)?;
                            let x = v.p(self, n, &f)?;
                            parts.push(x.clone());
                            self.bind(bd, x, &mut a, &None)?;
                        }
                        // What the case without a code holds is none of the named codes.
                        if d.open.is_some() && d.cases.iter().position(|x| x.0 == *n) == d.open {
                            for x in &parts {
                                if let Val::T(t) = x {
                                    for (j, c) in d.codes.iter().enumerate() {
                                        if Some(j) != d.open {
                                            a.pc.push(not(eq(*t, crate::vc::term::num(crate::vc::big::Big::from128(*c)))));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let z = self.fun_then(bb, &b[1..], &a)?;
                    r = Some(match r {
                        None => z,
                        Some(r) => choose(self, c, &z, &r)?,
                    });
                }
                r.ok_or_else(|| "match".into())
            }
            _ => bad("statement"),
        }
    }
    pub(super) fn part_name(w: &Option<Str>, bd: &Bd, fs: &[(Str, Ty)], j: usize) -> R<Str> {
        if let Some(w) = w {
            return Ok(w.clone());
        }
        if let Bd::V(n) = bd {
            if fs.iter().any(|x| x.0 == *n) {
                return Ok(n.clone());
            }
        }
        fs.get(j).map(|x| x.0.clone()).ok_or_else(|| "part".into())
    }
    fn fun_if(&mut self, c: &Ex, a: &Blk, e: Option<&Blk>, rest: &[S], st: &mut St) -> R<Val> {
        let c = self.evb(c, st)?;
        let r1 = self.fun_then(a, rest, st)?;
        let em: Blk = Arc::default();
        let r2 = self.fun_then(e.unwrap_or(&em), rest, st)?;
        choose(self, c, &r1, &r2)
    }
    pub(super) fn fun_then(&mut self, a: &[S], rest: &[S], st: &St) -> R<Val> {
        let mut s = st.clone();
        if ends_here(a) || rest.is_empty() {
            return self.fun(a, &mut s);
        }
        if a.is_empty() {
            return self.fun(rest, &mut s);
        }
        // A branch that goes on: its lets are done here, and what a last `if` leaves open goes on behind it too.
        for (i, x) in a.iter().enumerate() {
            match &x.k {
                Sk::Let(bd, _, Some(v), _) => {
                    let v = self.evv(v, &mut s)?;
                    self.bind(bd, v, &mut s, &None)?;
                }
                Sk::If(c, y, e) if i + 1 == a.len() => return self.fun_if(c, y, e.as_ref(), rest, &mut s),
                _ => return bad("branch"),
            }
        }
        self.fun(rest, &mut s)
    }
    /// A recursive function is what one step of its body says; the calls inside are numbers of their own.
    fn once(&mut self, f: usize, vals: &[Val], b: &Bind, st: &St, r: &Val) -> R<()> {
        let p = self.p.clone();
        let (Some(body), Val::T(r)) = (&p.d(f).body, r) else { return Ok(()) };
        if !flat(body) || !crate::vc::walk::calls(body, f) {
            return Ok(());
        }
        self.taken.push(f);
        let step = (|| -> R<()> {
            let mut s = self.callst(f, vals, b, st);
            let mut known = vec![];
            for x in self.clauses(f, "requires") {
                known.push(not(self.evb(&x, &mut s)?));
            }
            if let Val::T(v) = self.fun(body, &mut s)? {
                known.push(eq(*r, v));
                self.fact(or(known));
            }
            Ok(())
        })();
        self.taken.pop();
        step
    }
    pub fn pure(&mut self, f: usize, vals: &[Val], ty: &Option<Ty>, st: &St, b: Option<&Bind>) -> R<Val> {
        let p = self.p.clone();
        let e = HashMap::default();
        let b = b.unwrap_or(&e);
        let mut f = f;
        if p.d(f).known() == ("lent", "len") {
            if let Some(Val::Obj(_, Some(t))) = vals.first() {
                let t = deref(t);
                if targs(&t).first().map_or(false, |y| ntype(y) == "pages") {
                    if let Some(g) = p.method(&named("pages"), "len") {
                        f = g;
                    }
                }
            }
        }
        let d = p.d(f);
        if d.body.is_none() && !vals.is_empty() {
            let t = match &vals[0] {
                Val::Obj(_, t) => t.clone(),
                Val::Rec(r) => r.ty.clone(),
                Val::Uni(u) => u.ty.clone(),
                _ => None,
            };
            if let Some(g) = t.as_ref().and_then(|t| p.method(&deref(t), &d.name)) {
                if p.d(g).imp.is_some() && p.d(g).body.is_some() {
                    f = g;
                }
            }
        }
        let d = p.d(f);
        if let Some(body) = &d.body {
            if flat(body) && self.depth < 6 && !crate::vc::walk::calls(body, f) {
                self.depth += 1;
                let mut s = self.callst(f, vals, b, st);
                let r = self.fun(body, &mut s);
                self.depth -= 1;
                return r;
            }
        }
        // A function of the library whose only clause says what its result is stands for that.
        if let ([(kind, c)], None) = (&d.cl[..], &d.body) {
            if let ("ensures", K::Bin(o, r, v)) = (&**kind, &c.k) {
                if &**o == "==" && matches!(&r.k, K::Id(x) if &**x == "result") && !vals.is_empty() {
                    let mut s = self.callst(f, vals, b, st);
                    return self.ev(v, &mut s);
                }
            }
        }
        let r = self.uf(&format!("{}.{}.{}", p.m(d.m).name, d.owner, d.name), vals, ty, &st.cx);
        let k = (
            f,
            vals.iter()
                .map(|v| match v {
                    Val::T(t) | Val::Obj(t, _) => format!("t{}", t.0),
                    _ => format!("@{}", ptr(v)),
                })
                .collect::<Vec<_>>()
                .join(","),
        );
        if self.depth < 4 && !self.taken.contains(&f) && self.ufs.insert(k) {
            self.once(f, vals, b, st, &r)?;
            self.depth += 1;
            let mut t2 = self.callst(f, vals, b, st);
            t2.res = Some(r.clone());
            let o = Rc::new(t2.clone());
            t2.old = Some(o);
            let _ = (|| -> R<()> {
                let mut pre = vec![];
                for x in self.clauses(f, "requires") {
                    pre.push(not(self.evb(&x, &mut t2)?));
                }
                for x in self.clauses(f, "ensures") {
                    let g = self.evb(&x, &mut t2)?;
                    let mut v = pre.clone();
                    v.push(g);
                    self.fact(or(v));
                }
                Ok(())
            })();
            self.depth -= 1;
        }
        Ok(r)
    }
    pub(super) fn bin(&mut self, e: &Ex, op: &str, x: &Ex, y: &Ex, st: &mut St) -> R<Val> {
        self.whole(x, st)?;
        self.whole(y, st)?;
        let cx = st.cx.clone();
        if matches!(op, "&&" | "||" | "==>") {
            let a = self.evb(x, st)?;
            let g = if op == "||" { not(a) } else { a };
            let n = st.pc.len();
            st.pc.push(g);
            let b = self.evb(y, st)?;
            let new: Vec<T> = st.pc.drain(n..).skip(1).collect();
            for z in new {
                let i = imp(g, z);
                if !is_true(i) {
                    st.pc.push(i);
                }
            }
            return Ok(Val::T(match op {
                "&&" => and(vec![a, b]),
                "||" => or(vec![a, b]),
                _ => imp(a, b),
            }));
        }
        fn retype(e: &Ex, ty: Option<Ty>) -> Ex {
            match &e.k {
                K::Un(o, a) => Arc::new(E { k: K::Un(o.clone(), a.clone()), l: e.l, ty, steps: e.steps }),
                K::Bin(o, a, b) => Arc::new(E { k: K::Bin(o.clone(), a.clone(), b.clone()), l: e.l, ty, steps: e.steps }),
                _ => e.clone(),
            }
        }
        let (x, y) = if matches!(op, "<" | "<=" | ">" | ">=" | "==" | "!=") {
            let x2 = if int_of(&x.ty).is_none() && int_of(&y.ty).is_some() { retype(x, y.ty.clone()) } else { x.clone() };
            let y2 = if int_of(&y.ty).is_none() && int_of(&x.ty).is_some() { retype(y, x.ty.clone()) } else { y.clone() };
            (x2, y2)
        } else { (x.clone(), y.clone()) };
        let (a, b) = (self.evv(&x, st)?, self.evv(&y, st)?);
        // A number beside a value of a type parameter is of that type, so every admitted type has to hold it.
        let literal = |e: &Ex| matches!(&e.k, K::Lit(..)) || matches!(&e.k, K::Un(o, a) if &**o == "-" && matches!(a.k, K::Lit(..)));
        if op.starts_with("<<") || op.starts_with(">>") {
            // The count of a shift is a number of its own.
        } else if literal(&y) && !literal(&x) && self.sym_ends(&x.ty, st).is_some() {
            self.coerce(st, &x.ty, &b, e.l, &txt(&y))?;
        } else if literal(&x) && !literal(&y) && self.sym_ends(&y.ty, st).is_some() {
            self.coerce(st, &y.ty, &a, e.l, &txt(&x))?;
        }
        if op == "==" || op == "!=" {
            let q = self.eq_said(&a, &b)?;
            return Ok(Val::T(if op == "==" { q } else { not(q) }));
        }
        if matches!(op, "<" | "<=" | ">" | ">=") {
            return Ok(match (&a, &b) {
                (Val::T(a), Val::T(b)) => Val::T(match op {
                    "<" => lt(*a, *b),
                    "<=" => le(*a, *b),
                    ">" => lt(*b, *a),
                    _ => le(*b, *a),
                }),
                (Val::Obj(a, t), Val::Obj(b, _)) if may_be_nan(t) => {
                    let ((n, a), (m, b)) = (ordered(*a), ordered(*b));
                    let q = match op {
                        "<" => lt(a, b),
                        "<=" => le(a, b),
                        ">" => lt(b, a),
                        _ => le(b, a),
                    };
                    Val::T(and(vec![not(n), not(m), q]))
                }
                _ => self.uf(&format!("cmp{op}"), &[a, b], &Some(crate::vc::prog::named("bool")), &cx),
            });
        }
        if let (Some((et, _)), true, 0) =
            (vec_of(&e.ty), matches!(a, Val::Arr(_)) || matches!(b, Val::Arr(_)), self.depth)
        {
            let (va, vb) = (self.lanes_of(&a, &e.ty, &cx), self.lanes_of(&b, &e.ty, &cx));
            let j = fresh("j", Sort::Int);
            let n0 = st.pc.len();
            st.pc.push(between(int(0), j, va.len));
            let e2 = Arc::new(E { steps: 0, k: K::Bin(op.into(), x.clone(), y.clone()), l: e.l, ty: some(&et) });
            self.depth += 1;
            let r = (|| {
                let (p, q) = (va.get(self, j)?, vb.get(self, j)?);
                self.lane(op, &p, &q, &e2, st, None)
            })();
            self.depth -= 1;
            st.pc.truncate(n0);
            r?;
            let (op, len, s0): (Str, T, St) = (op.into(), va.len, st.clone());
            let cl = va.clean.get() && vb.clean.get();
            let a = Arr::new(
                some(&et),
                len,
                None,
                Rc::new(move |vc, i| {
                    vc.q += 1;
                    vc.depth += 1;
                    let f = vc.fail.take();
                    let mut s = s0.clone();
                    let r = (|| {
                        let (p, q) = (va.get(vc, i)?, vb.get(vc, i)?);
                        vc.lane(&op, &p, &q, &e2, &mut s, None)
                    })();
                    vc.fail = f;
                    vc.q -= 1;
                    vc.depth -= 1;
                    r
                }),
            );
            if !cl {
                a.owed(vec![], true);
            }
            return Ok(Val::Arr(a));
        }
        let hint = if int_of(&e.ty).is_none() {
            // A shift takes the type of the value it moves, not of its count, where that type is
            // written; a literal moved value takes the count's type, as the text gives it none.
            let moved = int_of(&x.ty).is_some() || matches!(x.ty.as_deref(), Some(Tk::G(_)));
            if (matches!(op, "<<" | ">>" | "<<%") && moved) || int_of(&x.ty).is_some() { x.ty.clone() } else { y.ty.clone() }
        } else { None };
        self.lane(op, &a, &b, e, st, hint)
    }
    pub(super) fn lanes_of(&mut self, v: &Val, t: &Option<Ty>, cx: &Cx) -> Rc<Arr> {
        if let Val::Arr(a) = v {
            return a.clone();
        }
        let v = v.clone();
        let n = match self.fresh(t, cx) {
            Val::Arr(a) => a.len,
            _ => fresh("n", Sort::Int),
        };
        let cl = clean_top(&v);
        let a = Arr::new(vec_of(t).map(|x| x.0), n, None, Rc::new(move |_, _| Ok(v.clone())));
        if !cl {
            a.owed(vec![], true);
        }
        a
    }
    pub(super) fn lane(&mut self, op: &str, a: &Val, b: &Val, e: &Ex, st: &mut St, hint: Option<Ty>) -> R<Val> {
        let cx = st.cx.clone();
        let it = int_of(&instance(&e.ty, st)).or_else(|| hint.as_ref().and_then(|t| int_of(&instance(&Some(t.clone()), st))));
        let lit = matches!(e.ty.as_deref(), Some(Tk::Lit));
        // A parameter that stays one: its ends are the terms of `end_facts`, its width the third of them.
        let sym = if it.is_some() || lit {
            None
        } else {
            self.sym_ends(&e.ty, st).or_else(|| self.sym_ends(&hint, st))
        };
        let l = e.l;
        let (x, y) = match (a, b) {
            (Val::T(x), Val::T(y))
                if sort(*x) == Sort::Int && sort(*y) == Sort::Int && (it.is_some() || lit || st.clause || sym.is_some()) =>
            {
                (*x, *y)
            }
            (Val::T(x), Val::T(y)) if sort(*x) == Sort::Bool && sort(*y) == Sort::Bool => match op {
                "&" => return Ok(Val::T(and(vec![*x, *y]))),
                "|" => return Ok(Val::T(or(vec![*x, *y]))),
                _ => return Ok(Val::T(or(vec![and(vec![*x, not(*y)]), and(vec![not(*x), *y])]))),
            },
            _ => {
                // An integer result over whole values: their number terms, so the operation is a
                // term (a remainder and a product), not an opaque application. A whole value
                // whose own type the program leaves open (the result of a started task) takes
                // the type of this operation.
                let ity: Option<Ty> = int_of(&e.ty)
                    .or_else(|| int_of(&hint))
                    .map(|n| crate::vc::prog::named(&n));
                let num = |vc: &mut Vc, v: &Val| -> Option<T> {
                    match v {
                        Val::T(t) if sort(*t) == Sort::Int => Some(*t),
                        Val::Obj(c, t) => {
                            let t2 = if int_of(t).is_some() { t.clone() } else { ity.clone() };
                            match t2 {
                                Some(tt) => match vc.named(&Some(tt), &format!("num{}", c.0), &[*c], &cx) {
                                    Val::T(x) => Some(x),
                                    _ => None,
                                },
                                None => None,
                            }
                        }
                        _ => None,
                    }
                };
                let whole = if ity.is_some() {
                    match (num(self, a), num(self, b)) {
                        (Some(x), Some(y)) => Some((x, y)),
                        _ => None,
                    }
                } else {
                    None
                };
                match whole {
                    Some(p) => p,
                    None => {
                        let v = self.uf(&format!("op{op}"), &[a.clone(), b.clone()], &e.ty, &cx);
                        return Ok(if self.runs || !st.clause { computed(v) } else { v });
                    }
                }
            }
        };
        let w = it.as_ref().map(|n| width(n));
        let sg = it.as_ref().map_or(false, |n| n.starts_with('i'));
        let wide = Some(crate::vc::prog::named("u128"));
        let ty = if it.is_some() {
            instance(&e.ty, st).as_ref().map(plain)
        } else if sym.is_some() {
            e.ty.clone().or(hint.clone()).map(|t| plain(&t))
        } else {
            wide
        };
        let base = |o: &str| match o {
            "+" => add(x, y),
            "-" => sub(x, y),
            _ => mul(x, y),
        };
        if op == "<<%" {
            if let Some(w) = w {
                self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, int(w as i64))]), txt(e));
            } else if let Some(ends) = sym {
                self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, ends.2)]), txt(e));
            }
        }
        Ok(Val::T(match op {
            "+" | "-" | "*" | "<<" => {
                let r = if op == "<<" {
                    if let Some(ends) = sym {
                        if !(self.wide() && crate::vc::term::small(y).is_some_and(|k| (0..=1023).contains(&k))) {
                            self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, ends.2)]), txt(e));
                        }
                        // Under the count just refused or known, a shift by at most the widest type.
                        word::shift_left(x, y, 128)
                    } else {
                        // A meaning has no width: a count that the text gives is a power of two there.
                        if let Some(w) = w.filter(|_| !(self.wide() && crate::vc::term::small(y).is_some_and(|k| (0..=1023).contains(&k)))) {
                            self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, int(w as i64))]), txt(e));
                        }
                        let w = w.unwrap_or(128);
                        let r = word::shift_left(x, y, w);
                        if st.clause && val(y).is_none() {
                            // In a clause a shift is the power of two for every count: up to the widest type.
                            word::shift_left(x, y, 128)
                        } else {
                            r
                        }
                    }
                } else {
                    base(op)
                };
                if it.is_some() || sym.is_some() {
                    let fit_ty = if int_of(&e.ty).is_some() { e.ty.clone() } else { hint.clone() };
                    self.fit_with(st, &fit_ty, e, r, "overflow")?;
                }
                r
            }
            "/" | "%" => {
                self.ob(st, "division", l, not(eq(y, int(0))), txt(e));
                if let Some(ends) = sym {
                    // A non-negative type divided by a positive constant needs no sign case:
                    // the plain remainder already stands between 0 and the constant.
                    if val(ends.0).is_some_and(|z| z.is_zero())
                        && val(y).is_some_and(|k| !k.is_neg() && !k.is_zero())
                    {
                        let r = if op == "/" { div(x, y) } else { rem(x, y) };
                        if op == "%" {
                            self.fact(and(vec![le(int(0), r), lt(r, y)]));
                        }
                        return Ok(Val::T(r));
                    }
                    if op == "/" {
                        self.ob(
                            st,
                            "division",
                            l,
                            not(and(vec![eq(x, ends.0), eq(y, int(-1))])),
                            txt(e),
                        );
                    }
                    // Towards zero, for a signed parameter as for an unsigned one.
                    let below = lt(y, int(0));
                    let (q, r) = word::toward_zero(x, ite(below, mul(int(-1), y), y));
                    return Ok(Val::T(if op == "/" { ite(below, mul(int(-1), q), q) } else { r }));
                }
                if let (true, Some(w)) = (sg, w) {
                    self.ob(
                        st,
                        "division",
                        l,
                        not(and(vec![eq(x, mul(int(-1), pow2(w - 1))), eq(y, int(-1))])),
                        txt(e),
                    );
                    if self.prove(st, lt(int(0), y)) == Ans::Proved {
                        let (q, r) = word::toward_zero(x, y);
                        return Ok(Val::T(if op == "/" { q } else { r }));
                    }
                    // `a / -n == -(a / n)` and `a % -n == a % n`
                    let below = lt(y, int(0));
                    let (q, r) = word::toward_zero(x, ite(below, mul(int(-1), y), y));
                    return Ok(Val::T(if op == "/" { ite(below, mul(int(-1), q), q) } else { r }));
                }
                if op == "/" {
                    div(x, y)
                } else {
                    let r = rem(x, y);
                    if val(y).is_some_and(|k| !k.is_neg() && !k.is_zero()) {
                        self.fact(and(vec![le(int(0), r), lt(r, y)]));
                    }
                    r
                }
            }
            ">>" => {
                if let Some(ends) = sym {
                    self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, ends.2)]), txt(e));
                    // Arithmetic for a signed parameter, logical for an unsigned one: both are the
                    // downward division by the power of two, the count being refused or known below.
                    div(x, word::shift_left(int(1), y, 128))
                } else {
                    if let Some(w) = w {
                        self.ob(st, "shift", l, and(vec![le(int(0), y), lt(y, int(w as i64))]), txt(e));
                    }
                    word::shift(x, y, sg, |x, y| self.bits("shr", x, y, &ty, w.filter(|_| sg), &cx))
                }
            }
            "+%" | "-%" | "*%" if w.is_some() => {
                let w = w.expect("width");
                let r = base(&op[..1]);
                if op == "*%" && !sg && self.q == 0 && self.prove(st, between(int(0), r, pow2(w))) == Ans::Proved {
                    // it does not wrap, so it is the number
                    r
                } else if op == "*%" && val(x).is_none() && val(y).is_none() {
                    let (c, d) = (fixed(&st.pc, x), fixed(&st.pc, y));
                    if c.or(d).is_some() {
                        word::wrap(mul(c.unwrap_or(x), d.unwrap_or(y)), w, sg)
                    } else {
                        // a name for the result, the same for equal factors; `eval` computes it
                        let (p, q) = if x <= y { (a.clone(), b.clone()) } else { (b.clone(), a.clone()) };
                        return Ok(self.uf("mulw", &[p, q], &ty, &cx));
                    }
                } else {
                    word::wrap(r, w, sg)
                }
            }
            "+%" | "-%" | "*%" if sym.is_some() => {
                let ends = sym.expect("ends");
                self.wrap_sym(base(&op[..1]), ends.0, ends.1)
            }
            "+%" | "-%" | "*%" if lit => {
                let r = base(&op[..1]);
                if small(r).map_or(false, |r| (0..128).contains(&r)) {
                    r
                } else {
                    fresh("v", Sort::Int)
                }
            }
            "+|" | "-|" | "*|" if w.is_some() => {
                let w = w.expect("width");
                let r = base(&op[..1]);
                word::clamp(r, w, sg)
            }
            "+|" | "-|" | "*|" if sym.is_some() => {
                let ends = sym.expect("ends");
                self.clamp_sym(base(&op[..1]), ends.0, ends.1)
            }
            "+?" | "-?" | "*?" => {
                let r = base(&op[..1]);
                let t = e.ty.as_ref().map(plain).ok_or("type")?;
                let g = self.rng(&t, r, &cx)?;
                let mut f = st.clone();
                f.pc.push(not(g));
                let u = self.unknown();
                self.fail = Some((f, u));
                st.pc.push(g);
                r
            }
            "<<%" if w.is_some() => {
                let w = w.expect("width");
                word::wrap(word::shift_left(x, y, w), w, sg)
            }
            "<<%" if sym.is_some() => {
                let ends = sym.expect("ends");
                self.wrap_sym(word::shift_left(x, y, 128), ends.0, ends.1)
            }
            "&" | "|" | "^" if it.is_some() || sym.is_some() || op == "&" => {
                // Two numbers of the text: the operation on their bits, computed.
                if let (Some(a), Some(b)) = (val(x).and_then(|v| v.i128()), val(y).and_then(|v| v.i128())) {
                    let r = match op { "&" => a & b, "|" => a | b, _ => a ^ b };
                    return Ok(Val::T(crate::vc::term::num(crate::vc::big::Big::from128(r))));
                }
                let (name, signed) = (if op == "&" { "and".into() } else { format!("w{op}") }, w.filter(|_| sg));
                let full = format!("f:{name}");
                word::bitwise(&full, x, y, signed, |x, y| self.bits(&name, x, y, &ty, signed, &cx))
            }
            _ if it.is_some() => return Ok(self.uf(&format!("w{op}"), &[a.clone(), b.clone()], &ty, &cx)),
            _ => fresh("v", Sort::Int),
        }))
    }
    /// A bit operation of two words, which `eval` computes. It has one name for all widths, so its range is said only
    /// where both words are in theirs.
    pub(super) fn bits(&mut self, op: &str, x: T, y: T, ty: &Option<Ty>, signed: Option<usize>, cx: &Cx) -> T {
        // The order of the two words is no difference.
        let (x, y) = if matches!(op, "and" | "w|" | "w^") && y < x { (y, x) } else { (x, y) };
        let r = app(&format!("f:{op}"), vec![x, y], Sort::Int);
        let ty = signed.map_or(ty.clone(), |w| Some(crate::vc::prog::named(&format!("u{w}"))));
        let Some(ty) = ty.map(|t| plain(&t)) else {
            return r;
        };
        let mut within = |v: T| self.rng(&ty, v, cx).unwrap_or(tru(true));
        let (p, q, inside) = (within(x), within(y), within(r));
        self.fact(imp(and(vec![p, q]), inside));
        // what every search for a bound of an index needs
        let words = and(vec![le(int(0), x), le(int(0), y)]);
        match op {
            "and" => self.fact(imp(words, and(vec![le(int(0), r), le(r, x), le(r, y)]))),
            "shr" => self.fact(imp(le(int(0), x), and(vec![le(int(0), r), le(r, x)]))),
            _ => {}
        }
        r
    }
    pub(super) fn fit(&mut self, st: &mut St, e: &Ex, v: T, kind: &'static str) -> R<()> {
        self.fit_with(st, &e.ty, e, v, kind)
    }
    pub(super) fn fit_with(&mut self, st: &mut St, ty: &Option<Ty>, e: &Ex, v: T, kind: &'static str) -> R<()> {
        if st.clause {
            return Ok(());
        }
        let cx = st.cx.clone();
        if let Some(ends) = self.sym_ends(ty, st).or_else(|| self.sym_ends(&e.ty, st)) {
            let g = and(vec![le(ends.0, v), le(v, ends.1)]);
            self.ob(st, kind, e.l, g, txt(e));
            return Ok(());
        }
        if int_of(ty).is_none() && int_of(&e.ty).is_none() {
            return Ok(());
        }
        let t = ty.as_ref().or(e.ty.as_ref()).map(|t| if matches!(e.k, K::As(..)) { t.clone() } else { plain(t) }).expect("type");
        let g = self.rng(&t, v, &cx)?;
        self.ob(st, kind, e.l, g, txt(e));
        Ok(())
    }
    pub(super) fn coerce(&mut self, st: &mut St, t: &Option<Ty>, v: &Val, l: i64, what: &str) -> R<()> {
        let Some(mut t) = t.clone() else { return Ok(()) };
        while matches!(ntype(&t), "le" | "be") {
            t = targs(&t)[0].clone();
        }
        if let Val::T(x) = v {
            if sort(*x) == Sort::Int && !st.clause {
                if let Some(ends) = self.sym_ends(&Some(t.clone()), st) {
                    let g = and(vec![le(ends.0, *x), le(*x, ends.1)]);
                    self.ob(st, "range", l, g, what.into());
                } else if let Tk::N(_, _, _, Some(_)) = &*t {
                    let g = self.rng(&t, *x, &st.cx.clone())?;
                    self.ob(st, "range", l, g, what.into());
                }
            }
        }
        Ok(())
    }
    pub(super) fn sum(&mut self, n: &Str, r: &Ex, b: &Ex, st: &mut St) -> R<Val> {
        let (lo, hi) = self.part(r, st)?;
        let mut ar: Vec<Ex> = vec![];
        let mut uses = 0;
        let few = match (small(lo), small(hi)) {
            (Some(l), Some(h)) if h - l <= 64 => Some((l, h)),
            _ => None,
        };
        walk_e(b, &mut |x| {
            if let At::E(e) = x {
                match &e.k {
                    K::Id(m) if m == n => uses += 1,
                    K::Idx(a, i) if matches!(&i.k, K::Id(m) if m == n) => ar.push(a.clone()),
                    _ => {}
                }
            }
        });
        let one = uses == ar.len() && ar.iter().all(|a| txt(a) == txt(&ar[0]));
        if let (Some((l, h)), false) = (few, one && !ar.is_empty()) {
            let mut s = int(0);
            for i in l..h {
                let mut t2 = st.clause();
                t2.env.insert(n.clone(), Val::T(int(i)));
                let x = self.evt(b, &mut t2)?;
                s = add(s, x);
            }
            return Ok(Val::T(s));
        }
        let Some(arr) = ar.first().cloned() else { return bad("sum") };
        // The array whose places are added is read at the place of the term alone: what is said of a change of one
        // place counts for one term. Other arrays keep their contents, so they may be read anywhere.
        let (mut all, mut plain) = (0, 0);
        walk_e(b, &mut |x| {
            if let At::E(e) = x {
                all += usize::from(txt(e) == txt(&arr));
                plain += usize::from(match &e.k {
                    K::Idx(a, i) => txt(a) == txt(&arr) && matches!(&i.k, K::Id(m) if m == n),
                    K::Fld(a, f) => txt(a) == txt(&arr) && &**f == "len",
                    _ => false,
                });
            }
        });
        if all != plain {
            return bad("sum");
        }
        let Val::Arr(a) = self.evv(&arr, st)? else { return bad("sum") };
        Ok(Val::T(self.sum_go(&a, &arr, b, n, st, few, (lo, hi))?))
    }
    /// The term at the place `at`, where the array holds `v`.
    pub(super) fn sum_at(&mut self, at: T, v: Val, arr: &Ex, b: &Ex, n: &Str, st: &St) -> R<T> {
        let mut t2 = st.clause();
        t2.env.insert(n.clone(), Val::T(at));
        let sv = self.over.replace((txt(arr), v));
        let r = self.ev2(b, &mut t2);
        self.over = sv;
        let r = r?;
        self.int(&r)
    }
    /// The sum over the places from `lo` up to `hi`.
    pub(super) fn sum_go(
        &mut self, a: &Rc<Arr>, arr: &Ex, b: &Ex, n: &Str, st: &St, few: Option<(i64, i64)>, (lo, hi): (T, T),
    ) -> R<T> {
        // Two sums are one only if they add the same: the term at some place, with all that the body reads there.
        let probe = a.get(self, cst("#probe", Sort::Int))?;
        let probe = self.sum_at(cst("#place", Sort::Int), probe, arr, b, n, st)?;
        let key = (a.base.clone(), probe);
        if let Some(s) = self.sums.get(&(key.clone(), lo, hi)) {
            return Ok(*s);
        }
        let s = match &a.of {
            Of::Store(q, k, v) => {
                let p = self.sum_go(q, arr, b, n, st, few, (lo, hi))?;
                let x = self.sum_at(*k, v.clone(), arr, b, n, st)?;
                let o = q.get(self, *k)?;
                let y = self.sum_at(*k, o, arr, b, n, st)?;
                add(p, ite(between(lo, *k, hi), sub(x, y), int(0)))
            }
            Of::Choice(c, x, y) => {
                let x = self.sum_go(x, arr, b, n, st, few, (lo, hi))?;
                let y = self.sum_go(y, arr, b, n, st, few, (lo, hi))?;
                ite(*c, x, y)
            }
            Of::Plain if few.is_some() => {
                let (l, h) = few.expect("range");
                let mut s = int(0);
                for i in l..h {
                    let v = a.get(self, int(i))?;
                    let x = self.sum_at(int(i), v, arr, b, n, st)?;
                    s = add(s, x);
                }
                s
            }
            Of::Plain => {
                let (z, o) = (int(0), int(1));
                let s = fresh("sum", Sort::Int);
                let i = bound(Sort::Int);
                self.bound.push(i);
                let el = (|| {
                    let v = a.get(self, i)?;
                    self.sum_at(i, v, arr, b, n, st)
                })();
                self.bound.pop();
                let el = el?;
                let at = |k: T| replace(el, &mut HashMap::from_iter([(i, k)]));
                // Where no term is below 0, more of them add up to no less.
                let least = forall(vec![i], imp(between(z, i, a.len), le(z, el)));
                let (from, to) = (self.prefix(&key, lo, &at, least), self.prefix(&key, hi, &at, least));
                self.fact(eq(s, ite(le(lo, hi), sub(to, from), z)));
                let count = ite(le(lo, hi), sub(hi, lo), z);
                let dom = between(lo, i, hi);
                let all = |g: T| forall(vec![i], imp(dom, g));
                self.fact(imp(all(and(vec![le(z, el), le(el, o)])), and(vec![le(z, s), le(s, count)])));
                let (j, w) = (fresh("sk", Sort::Int), fresh("sk", Sort::Int));
                self.fact(or(vec![eq(s, z), and(vec![between(lo, j, hi), not(eq(at(j), z))])]));
                self.fact(or(vec![eq(s, count), and(vec![between(lo, w, hi), not(eq(at(w), o))])]));
                // Only a sum of zeros and ones tells its terms.
                let few = all(and(vec![le(z, el), le(el, o)]));
                self.fact(imp(and(vec![few, eq(s, count)]), all(le(o, el))));
                self.fact(imp(and(vec![few, eq(s, z)]), all(le(el, z))));
                self.so.sums.push(crate::vc::solve::Sum { is: s, i, el, lo, hi });
                s
            }
        };
        self.sums.insert((key, lo, hi), s);
        self.keep.push(Val::Arr(a.clone()));
        Ok(s)
    }
    /// The sum of the places before `k`, and how it differs from the ones asked for before.
    fn prefix(&mut self, key: &SumKey, k: T, at: &dyn Fn(T) -> T, least: T) -> T {
        if small(k) == Some(0) {
            return int(0);
        }
        let known = self.prefixes.get(key).cloned().unwrap_or_default();
        if let Some(x) = known.iter().find(|x| x.0 == k) {
            return x.1;
        }
        let s = fresh("before", Sort::Int);
        self.fact(imp(eq(k, int(0)), eq(s, int(0))));
        self.fact(imp(and(vec![least, le(int(0), k)]), le(int(0), s)));
        self.fact(imp(eq(k, int(1)), eq(s, at(int(0)))));
        for (l, r) in known {
            self.fact(imp(eq(k, l), eq(s, r)));
            self.fact(imp(and(vec![least, le(k, l)]), le(s, r)));
            self.fact(imp(and(vec![least, le(l, k)]), le(r, s)));
            self.fact(imp(eq(k, add(l, int(1))), eq(s, add(r, at(l)))));
            self.fact(imp(eq(l, add(k, int(1))), eq(r, add(s, at(k)))));
        }
        self.prefixes.entry(key.clone()).or_default().push((k, s));
        s
    }
    /// evaluates with one array element given
    pub(super) fn ev2(&mut self, e: &Ex, st: &mut St) -> R<Val> {
        if let (K::Idx(a, _), Some((s, v))) = (&e.k, &self.over) {
            if txt(a) == *s {
                return Ok(v.clone());
            }
        }
        if let K::Fld(a, f) = &e.k {
            let v = self.ev2(a, st)?;
            return self.field(&v, f, &e.ty, &st.cx.clone(), &a.ty);
        }
        if let K::Call(c) = &e.k {
            if let K::Fld(a, f) = &c.f.k {
                if &**f == "is_some" {
                    if let Val::Uni(u) = self.ev2(a, st)? {
                        return Ok(Val::T(eq(u.tag, int(0))));
                    }
                }
            }
            if matches!(&c.f.k, K::Id(n) if &**n == "select") {
                let (p, x, y) = (self.ev2(&c.a[0].1, st)?, self.ev2(&c.a[1].1, st)?, self.ev2(&c.a[2].1, st)?);
                let p = self.t(&p)?;
                return choose(self, p, &x, &y);
            }
        }
        if let K::Bin(o, x, y) = &e.k {
            let (a, b) = (self.ev2(x, st)?, self.ev2(y, st)?);
            if &**o == "==" || &**o == "!=" {
                let q = self.eq_said(&a, &b)?;
                return Ok(Val::T(if &**o == "==" { q } else { not(q) }));
            }
            let (a, b) = (self.t(&a)?, self.t(&b)?);
            return Ok(Val::T(match &**o {
                "<" => lt(a, b),
                ">" => lt(b, a),
                "<=" => le(a, b),
                ">=" => le(b, a),
                "+" => add(a, b),
                "&&" => and(vec![a, b]),
                "||" => or(vec![a, b]),
                _ => return bad("sum"),
            }));
        }
        self.ev(e, st)
    }
}

/// The digits of a float.
fn digits(t: &str) -> Option<usize> {
    Some(match t {
        "bf16" => 8,
        "f16" => 11,
        "f32" => 24,
        "f64" => 53,
        _ => return None,
    })
}

/// A float with `p` digits holds the whole number: it is a number of `p` digits times a power of two.
fn held_by(x: T, p: usize) -> T {
    let size = |k: usize| and(vec![le(sub(int(0), pow2(p + k)), x), le(x, pow2(p + k))]);
    // `f16` ends below 2^16, the others hold every power of two of an integer
    let last = if p == 11 { 5 } else { 64 - p };
    or((0..last).map(|k| if k == 0 { size(0) } else { and(vec![size(k), eq(rem(x, pow2(k)), int(0))]) }).collect())
}

/// The one value that a fact leaves to `x`.
fn fixed(facts: &[T], x: T) -> Option<T> {
    facts.iter().find_map(|t| {
        let n = node(*t);
        match &n.op {
            Op::And => fixed(&n.a, x),
            Op::Eq if n.a[0] == x => val(n.a[1]).map(|_| n.a[1]),
            Op::Eq if n.a[1] == x => val(n.a[0]).map(|_| n.a[0]),
            _ => None,
        }
    })
}

/// A literal, by the type to which it is rounded.
fn float_of(s: &str, ty: &Option<Ty>) -> Val {
    let t = ty.as_ref().map_or("", |t| ntype(t));
    obj(&format!("flt:{t}:{}", s.replace('_', "")), ty.clone())
}

/// A long table of numbers: at a place that is not a number it is a function, of which the least and the greatest value are
/// known. The same numbers are the same function.
fn table(v: &[Val]) -> Option<(String, i64, i64)> {
    if v.len() <= 64 {
        return None;
    }
    let all: Option<Vec<i64>> = v.iter().map(|x| if let Val::T(t) = x { small(*t) } else { None }).collect();
    let all = all?;
    let text = all.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
    Some((format!("table:{:x}", crate::base::sha::first_word(&text)), *all.iter().min()?, *all.iter().max()?))
}
