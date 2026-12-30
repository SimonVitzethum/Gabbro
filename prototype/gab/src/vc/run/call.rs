//! Calls: what must hold before, what is known after, and what the call may change.
use super::*;

impl Vc {
    pub(super) fn gmem(&mut self, e: &Ex, st: &mut St, w: bool) -> R<()> {
        let K::Idx(a, x) = &e.k else { return bad("group memory") };
        let t = deref(a.ty.as_ref().ok_or("type")?);
        let n = self.cv(&targs(&t)[1], &st.cx.clone())?;
        let i = self.evt(x, st)?;
        self.ob(st, "index", e.l, between(int(0), i, n), txt(e));
        let at = show(&targs(&t)[0]).contains("atomic");
        let w = if at { self.aw.contains(&Arc::as_ptr(e)) } else { w };
        if self.q == 0 && !st.clause {
            self.gt.push(Gm {
                root: format!("{}{}", txt(a), if at { " atomic" } else { "" }),
                i,
                pc: st.pc.clone(),
                w,
                l: e.l,
                phase: self.phase,
                rng: None,
                one: false,
            });
        }
        Ok(())
    }
    pub(super) fn call(&mut self, e: &Ex, c: &Call, st: &mut St) -> R<Val> {
        self.fail = None;
        let p = self.p.clone();
        let cx = st.cx.clone();
        if let K::Fld(a, f) = &c.f.k {
            if &**f == "store" && matches!(a.k, K::Idx(..)) {
                self.aw.insert(Arc::as_ptr(a));
                if let Some(r) = &c.recv {
                    self.aw.insert(Arc::as_ptr(r));
                }
            }
        }
        if c.fun.map_or(false, |f| matches!(p.d(f).known(), (_, "barrier") | ("copying", "wait")))
            && self.q == 0
        {
            self.phase += 1;
        }
        if c.fun.map_or(false, |f| p.d(f).known().1 == "copy_start") {
            if let (Some((_, src)), Some((_, tg))) = (c.a.first(), c.a.get(1)) {
                if let (K::Un(_, s0), K::Un(_, t0)) = (&src.k, &tg.k) {
                    if let (K::Idx(a, x), K::Idx(b, y)) = (&s0.k, &t0.k) {
                        if is_group(&a.ty) && !is_group(&b.ty) {
                            let gt = deref(a.ty.as_ref().ok_or("type")?);
                            let n = self.cv(&targs(&gt)[1], &cx)?;
                            let (lo, hi) = self.part(x, st)?;
                            self.ob(st, "index", e.l, and(vec![le(int(0), lo), le(lo, hi), le(hi, n)]), txt(s0));
                            self.ev(tg, st)?;
                            let (tl, th) = self.part(y, st)?;
                            let k = fresh("copied", Sort::Int);
                            let mut pc = st.pc.clone();
                            pc.push(between(lo, k, hi));
                            self.gt.push(Gm {
                                root: txt(a),
                                i: k,
                                pc,
                                w: false,
                                l: e.l,
                                phase: self.phase,
                                rng: None,
                                one: true,
                            });
                            self.touch.push(Touch {
                                root: txt(b),
                                r: vec![Some((tl, th))],
                                pc: st.pc.clone(),
                                w: true,
                                l: e.l,
                                g: true,
                            });
                            return Ok(self.fresh(&e.ty, &cx));
                        }
                    }
                }
                if let K::Un(_, t) = &tg.k {
                    if let K::Idx(a, x) = &t.k {
                        if is_group(&a.ty) {
                            let v = self.ev(src, st)?;
                            let gt = deref(a.ty.as_ref().ok_or("type")?);
                            let n = self.cv(&targs(&gt)[1], &cx)?;
                            let (lo, hi) = self.part(x, st)?;
                            self.ob(st, "index", e.l, and(vec![le(int(0), lo), le(lo, hi), le(hi, n)]), txt(t));
                            let hi = if let Val::Arr(v) = &v {
                                ite(lt(v.len, sub(hi, lo)), add(lo, v.len), hi)
                            } else {
                                return bad("source of a copy");
                            };
                            self.gt.push(Gm {
                                root: txt(a),
                                i: lo,
                                pc: st.pc.clone(),
                                w: true,
                                l: e.l,
                                phase: self.phase,
                                rng: Some(hi),
                                one: true,
                            });
                            return Ok(self.fresh(&e.ty, &cx));
                        }
                    }
                }
            }
        }
        if let (K::Id(f), true) = (&c.f.k, st.clause) {
            match &**f {
                "together" | "uniform" | "given" | "given_empty" => return Ok(Val::T(tru(true))),
                "old" => {
                    let mut t2 = match &st.old {
                        Some(o) => (**o).clone(),
                        None if self.top.env.is_empty() => st.clone(),
                        None => self.top.clone(),
                    };
                    t2.clause = true;
                    t2.res = st.res.clone();
                    if t2.rec.is_none() {
                        for (k, v) in &st.env {
                            if !t2.env.contains_key(k) {
                                t2.env.insert(k.clone(), v.clone());
                            }
                        }
                    }
                    return self.evv(&c.a[0].1, &mut t2);
                }
                "written" => {
                    if let Some((n, prefix)) = super::written::expr_prefix(&c.a[0].1) {
                        if let Some(w) = self.front_at(st, &n, &prefix) {
                            return Ok(Val::T(w));
                        }
                    }
                    let x = self.evv(&c.a[0].1, st)?;
                    let us = Some(crate::vc::prog::named("usize"));
                    let r = self.uf("written", &[x.clone()], &us, &cx);
                    if let (Val::T(r), Ok(Val::T(n))) = (&r, self.field(&x, "len", &us, &cx, &None)) {
                        self.fact(and(vec![le(int(0), *r), le(*r, n)]));
                    }
                    return Ok(r);
                }
                "distinct" => {
                    let Val::Arr(a) = self.evv(&c.a[0].1, st)? else { return bad("distinct") };
                    let (i, j) = (bound(Sort::Int), bound(Sort::Int));
                    self.bound.extend([i, j]);
                    let g = (|| {
                        let (x, y) = (a.get(self, i)?, a.get(self, j)?);
                        self.eq(&x, &y, 0)
                    })();
                    let k = self.bound.len() - 2;
                    self.bound.truncate(k);
                    return Ok(Val::T(forall(
                        vec![i, j],
                        imp(and(vec![between(int(0), i, a.len), between(int(0), j, a.len), not(eq(i, j))]), not(g?)),
                    )));
                }
                "elements" => {
                    if let Val::Arr(a) = self.evv(&c.a[0].1, st)? {
                        let k = Val::Obj(elems(&a), None);
                        self.keep.push(Val::Arr(a));
                        return Ok(k);
                    }
                    return Ok(self.unknown());
                }
                "objects_of" | "depth_of" => {
                    let x = self.evv(&c.a[0].1, st)?;
                    return Ok(Val::T(self.hangs(&x, &**f == "depth_of", 3)?));
                }
                "ring" => return Ok(self.unknown()),
                _ => {}
            }
        }
        if let Some(d) = c.ctor {
            let dd = p.d(d);
            let ty = self.made_type(&e.ty, st);
            let mut vals: Vec<(Str, Val)> = vec![];
            for (i, (n, x)) in c.a.iter().enumerate() {
                let n = n.clone().or_else(|| dd.fields.get(i).map(|f| f.0.clone())).ok_or("field")?;
                vals.push((n, self.part_value(x, st)?));
            }
            let bd: Bind =
                ty.as_ref()
                    .map(|t| dd.gens.iter().map(|g| g.0.clone()).zip(targs(t).iter().cloned()).collect())
                    .unwrap_or_default();
            let ft: Ft = Rc::new(dd.fields.iter().map(|x| (x.0.clone(), Some(p.subst(&x.1, &bd)))).collect());
            for (n, v) in &vals {
                let t = ft.iter().find(|x| x.0 == *n).and_then(|x| x.1.clone());
                let v = self.val(v.clone(), st)?;
                self.coerce(st, &t, &v, e.l, &format!("{}.{n}", dd.name))?;
            }
            let f2 = ft.clone();
            let r = Rec::new(
                ty,
                ft,
                false,
                Rc::new(move |vc, n| {
                    let t = f2.iter().find(|x| *x.0 == *n).ok_or("field")?.1.clone();
                    Ok(vc.fresh(&t, &cx))
                }),
            );
            r.m.borrow_mut().extend(vals);
            let v = Val::Rec(r);
            self.check_inv(&v, st, e.l, &dd.name.clone())?;
            return Ok(v);
        }
        let case = match (&c.f.k, c.f.ty.as_deref()) {
            (K::Dot(n), _) => Some(n.clone()),
            (_, Some(Tk::X(k, n))) if &**k == "case" => Some(n.clone()),
            _ => None,
        };
        if let Some(n) = case {
            let ty = self.made_type(&e.ty, st).as_ref().map(deref);
            let dd = ty.as_ref().and_then(tdecl).filter(|d| &*p.d(*d).kind == "union");
            let Some(d) = dd else {
                for (_, x) in &c.a {
                    self.ev(x, st)?;
                }
                return Ok(Val::Obj(fresh("case", Sort::V), ty));
            };
            let dd = p.d(d);
            let i = dd.cases.iter().position(|x| x.0 == n).ok_or("case")?;
            let fs = &dd.cases[i].1;
            let bd: Bind =
                dd.gens.iter().map(|g| g.0.clone()).zip(targs(ty.as_ref().expect("type")).iter().cloned()).collect();
            let mut vals = vec![];
            let mut code_val: Option<Val> = None;
            for (i, (m, x)) in c.a.iter().enumerate() {
                let m = m.clone().or_else(|| fs.get(i).map(|f| f.0.clone())).ok_or("part")?;
                let v = self.part_value(x, st)?;
                let t = fs.iter().find(|f| f.0 == m).map(|f| p.subst(&f.1, &bd));
                let whole = self.val(v.clone(), st)?;
                if code_val.is_none() {
                    code_val = Some(whole.clone());
                }
                self.coerce(st, &t, &whole, e.l, &format!(".{n}"))?;
                vals.push((m, v));
            }
            // The case without a code may not be built with the code of another.
            if dd.open == Some(i) {
                if let Some(Val::T(t)) = code_val {
                    let named: Vec<T> = dd
                        .codes
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| Some(*j) != dd.open)
                        .map(|(_, c)| not(eq(t, crate::vc::term::num(crate::vc::big::Big::from128(*c)))))
                        .collect();
                    if !named.is_empty() {
                        self.ob(st, "requires", e.l, and(named), format!(".{n} code"));
                    }
                }
            }
            let clean = vals.iter().all(|x| clean_top(&x.1));
            let nc = n.clone();
            let u = Uni::new(
                ty,
                int(i as i64),
                Rc::new(move |vc, a, b| {
                    if *a == *nc {
                        vals.iter().find(|x| *x.0 == *b).map(|x| x.1.clone()).ok_or_else(|| "part".into())
                    } else {
                        Ok(vc.unknown())
                    }
                }),
            );
            u.clean.set(clean);
            let v = Val::Uni(u);
            self.check_inv(&v, st, e.l, &format!(".{n}"))?;
            return Ok(v);
        }
        if let K::Id(n) = &c.f.k {
            if let Some(g) = st.fns.get(n).copied() {
                let mut v = vec![];
                for (_, x) in &c.a {
                    v.push(self.evv(x, st)?);
                }
                return self.pure(g, &v, &Some(crate::vc::prog::named("bool")), st, None);
            }
        }
        let Some(g) = c.fun else {
            let mut vals = vec![];
            for (_, x) in &c.a {
                vals.push(self.evv(x, st)?);
            }
            self.note_through(c, st, vals);
            if let K::Fld(a, _) = &c.f.k {
                if let Some(t) = &a.ty {
                    if !matches!(&**t, Tk::X(k, _) if matches!(&**k, "mod" | "fn" | "ctor")) {
                        let _ = self.ev(a, st);
                    }
                }
            }
            if let Some(t) = &c.failt {
                let v = self.fresh(&if **t == Tk::Any { None } else { some(t) }, &cx);
                self.fail = Some((st.clone(), v));
            }
            return Ok(self.fresh(&e.ty, &cx));
        };
        // A call of a parameter stands for the function type; what a function given for it
        // owes is still owed at this call (see `note_through`).
        let param_call = match &c.f.k {
            K::Id(n) => {
                let d = p.d(self.d);
                d.sig.as_ref().is_some_and(|s| s.0.iter().any(|x| &x.0 == n)) || d.gens.iter().any(|x| &x.0 == n)
            }
            _ => false,
        };
        if param_call && !st.clause {
            let mut vals = vec![];
            let mut ok = true;
            for (_, x) in &c.a {
                match self.evv(x, &mut st.clause()) {
                    Ok(v) => vals.push(v),
                    Err(_) => ok = false,
                }
            }
            if ok {
                self.note_through(c, st, vals);
            }
        }
        self.apply(e, c, g, st)
    }
    /// Whether the invariants inside a value hold where it is passed, moved or lent whole: every record inside it, at
    /// any depth, whose place was changed since it last stood. A part that is given alone is not asked for.
    pub fn check_inv(&mut self, v: &Val, st: &mut St, l: i64, what: &str) -> R<()> {
        let mut seen: HashSet<usize> = HashSet::default();
        self.check_at(v, st, l, what, &mut seen, 0)
    }
    fn check_at(
        &mut self,
        v: &Val,
        st: &mut St,
        l: i64,
        what: &str,
        seen: &mut HashSet<usize>,
        depth: u32,
    ) -> R<()> {
        if depth > 32 {
            return bad("an invariant so deep inside a value");
        }
        let v = self.val(v.clone(), st)?;
        let id = ptr(&v);
        if id != 0 && !seen.insert(id) {
            return Ok(());
        }
        match &v {
            Val::Rec(r) => {
                if r.clean.here(st) {
                    return Ok(());
                }
                self.own_invs(r, st, l, what)?;
                let ns: Vec<Str> = r.ft.iter().map(|x| x.0.clone()).collect();
                for n in ns {
                    let x = r.f(self, &n)?;
                    if !clean_here(&x, st) {
                        self.check_at(&x, st, l, &format!("{what}.{n}"), seen, depth + 1)?;
                    }
                }
                r.clean.asked(st);
            }
            Val::Uni(u) => {
                if u.clean.here(st) {
                    return Ok(());
                }
                let p = self.p.clone();
                if let Some(d) = u.ty.as_ref().and_then(tdecl) {
                    let cases = p.d(d).cases.clone();
                    let only = small(u.tag);
                    for (ci, (c, fs)) in cases.iter().enumerate() {
                        if only.is_some_and(|i| i != ci as i64) {
                            continue;
                        }
                        for (f, _) in fs {
                            let x = u.p(self, c, f)?;
                            if !clean_here(&x, st) {
                                self.check_at(&x, st, l, &format!("{what}.{c}.{f}"), seen, depth + 1)?;
                            }
                        }
                    }
                }
                u.clean.asked(st);
            }
            Val::Arr(a) => {
                if a.clean.here(st) {
                    return Ok(());
                }
                if a.all.get() {
                    match crate::vc::term::val(a.len).and_then(|n| n.small()).filter(|n| *n >= 0 && *n <= 64) {
                        Some(n) => {
                            for i in 0..n {
                                let x = a.get(self, int(i))?;
                                if !clean_here(&x, st) {
                                    self.check_at(&x, st, l, &format!("{what}[{i}]"), seen, depth + 1)?;
                                }
                            }
                        }
                        None => self.check_each(a.clone(), st, l, what)?,
                    }
                } else {
                    for k in a.dirty.borrow().clone() {
                        let x = a.get(self, k)?;
                        if !clean_here(&x, st) {
                            self.check_at(&x, st, l, &format!("{what}[]"), seen, depth + 1)?;
                        }
                    }
                }
                a.clean.asked(st);
            }
            _ => {}
        }
        Ok(())
    }
    /// The invariants of one record.
    pub(super) fn own_invs(&mut self, r: &Rc<Rec>, st: &mut St, l: i64, what: &str) -> R<()> {
        let cx = st.cx.clone();
        let own = r.ty.as_ref().and_then(tdecl).map_or(vec![], |d| self.p.d(d).inv.clone());
        if !own.is_empty() {
            let r = self.reached(r, st)?;
            for (i, g) in self.invs(&r, &cx)?.into_iter().enumerate() {
                let tag = format!("{what}.{}", i + 1);
                self.ob_of(&own[i.min(own.len() - 1)], st, "invariant", l, g, tag);
            }
        }
        Ok(())
    }
    /// The value at a place and the records on the way to it: what a borrow of a part ends demands of them.
    pub(super) fn check_place(&mut self, st: &mut St, root: &str, c: &[Step], l: i64, what: &str) -> R<()> {
        let t = self.getp(st, root, c)?;
        self.check_inv(&t, st, l, what)?;
        for i in 0..c.len() {
            let got = self.getp(st, root, &c[..i])?;
            let pv = self.val(got, st)?;
            if let Val::Rec(r) = &pv {
                if !r.clean.here(st) {
                    self.own_invs(r, st, l, what)?;
                }
            }
        }
        Ok(())
    }
    /// Every element of an array of unknown length: the invariants of an element at a bound index, for all indices.
    fn check_each(&mut self, a: Rc<Arr>, st: &mut St, l: i64, what: &str) -> R<()> {
        let j = bound(Sort::Int);
        self.bound.push(j);
        let x = a.get(self, j);
        let cx = st.cx.clone();
        let (mut seen, mut terms) = (HashSet::<usize>::default(), vec![]);
        let r = x.and_then(|x| self.inv_terms(&x, &cx, &mut seen, &mut terms, 0));
        self.bound.pop();
        r?;
        if !terms.is_empty() {
            let g = forall(vec![j], imp(between(int(0), j, a.len), and(terms)));
            self.ob(st, "invariant", l, g, what.into());
        }
        Ok(())
    }
    /// The invariants that stand inside a value, as terms.
    fn inv_terms(
        &mut self,
        v: &Val,
        cx: &Cx,
        seen: &mut HashSet<usize>,
        o: &mut Vec<T>,
        depth: u32,
    ) -> R<()> {
        if depth > 32 {
            return bad("an invariant so deep inside a value");
        }
        let st = self.top.clone();
        let v = self.val(v.clone(), &st)?;
        let id = ptr(&v);
        if id != 0 && !seen.insert(id) {
            return Ok(());
        }
        if clean_top(&v) {
            return Ok(());
        }
        match &v {
            Val::Rec(r) => {
                o.extend(self.invs(r, cx)?);
                let ns: Vec<Str> = r.ft.iter().map(|x| x.0.clone()).collect();
                for n in ns {
                    let x = r.f(self, &n)?;
                    self.inv_terms(&x, cx, seen, o, depth + 1)?;
                }
            }
            Val::Uni(u) => {
                let p = self.p.clone();
                if let Some(d) = u.ty.as_ref().and_then(tdecl) {
                    let cases = p.d(d).cases.clone();
                    let only = small(u.tag);
                    for (ci, (c, fs)) in cases.iter().enumerate() {
                        if only.is_some_and(|i| i != ci as i64) {
                            continue;
                        }
                        for (f, _) in fs {
                            let x = u.p(self, c, f)?;
                            self.inv_terms(&x, cx, seen, o, depth + 1)?;
                        }
                    }
                }
            }
            Val::Arr(a) => {
                if a.all.get() {
                    let x = a.get(self, bound(Sort::Int))?;
                    self.inv_terms(&x, cx, seen, o, depth + 1)?;
                } else {
                    for k in a.dirty.borrow().clone() {
                        let x = a.get(self, k)?;
                        self.inv_terms(&x, cx, seen, o, depth + 1)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
    /// The value of a call without effects, in a clause or in the program.
    fn called(&mut self, f: usize, args: &[Val], rt: &Option<Ty>, st: &St, b: &Bind) -> R<Val> {
        let (computes, looks) = self.p.floats_at(f);
        if st.clause && !self.runs || !computes {
            return self.pure(f, args, rt, st, Some(b));
        }
        let stands = self.p.d(f).body.as_ref().is_some_and(|b| flat(b) && !crate::vc::walk::calls(b, f));
        if stands && self.depth < 6 {
            let was = std::mem::replace(&mut self.runs, true);
            let v = self.pure(f, args, rt, st, Some(b));
            self.runs = was;
            return v;
        }
        let v = self.pure(f, args, rt, st, Some(b))?;
        Ok(match v {
            _ if looks => self.fresh(rt, &st.cx),
            Val::T(_) => v,
            Val::Obj(..) if may_be_nan(rt) => value::computed(v),
            _ => self.fresh(rt, &st.cx),
        })
    }
    pub(super) fn apply(&mut self, e: &Ex, c: &Call, f: usize, st: &mut St) -> R<Val> {
        let p = self.p.clone();
        let d = p.d(f);
        // The rules below are those of operations of the language: a function of the program shares no name with them.
        let (own, nam) = d.known();
        let cx = st.cx.clone();
        let sg = d.sig.clone().ok_or("signature")?;
        let ps = &sg.0;
        let drv = c.drv.as_deref();
        if matches!(drv, Some("draw" | "draw_indexed")) {
            // Every three vertices are a triangle, and count is at most the stage's extent.
            let (mut count_t, mut n_t) = (None, None);
            for (an, x) in &c.a {
                let v = self.ev(x, st)?;
                if an.as_deref() == Some("count") {
                    if let Val::T(t) = v {
                        count_t = Some(t);
                    }
                } else if an.is_none() && n_t.is_none() {
                    if let Val::Arr(a) = &v {
                        n_t = Some(a.len);
                    }
                }
            }
            if let Some(t) = count_t {
                let mut conds = vec![eq(rem(t, int(3)), int(0))];
                if let Some(n) = n_t {
                    conds.push(le(t, n));
                }
                self.ob(st, "requires", e.l, and(conds), "draw".into());
            }
            return Ok(self.fresh(&e.ty, &cx));
        }
        let mut args: Vec<Val> = vec![];
        let mut places: Vec<Option<(Str, Vec<Step>)>> = vec![];
        let mut q = &ps[..];
        let mut ar = &c.a[..];
        if let (Some(r), true) = (&c.recv, ps.first().map_or(false, |x| &*x.0 == "self")) {
            let count = matches!(&r.k, K::Fld(_, n) if matches!(&**n, "len" | "count")) && int_of(&r.ty).is_some();
            let pl = if count { None } else { self.place(r, st)? };
            let v = match &pl {
                Some(x) => {
                    let v = self.getp(st, &x.0, &x.1)?;
                    self.val(v, st)?
                }
                None => self.evv(r, st)?,
            };
            args.push(v);
            places.push(pl);
            q = &q[1..];
        }
        if matches!(drv, Some("spawn" | "dispatch" | "run")) || drv == Some("start") && ar.len() > ps.len() {
            ar = &ar[1.min(ar.len())..];
        }
        if nam == "build" && &*p.m(d.m).name == "gabbro.simd"
            || own == "register" && matches!(nam, "write" | "change" | "show") && ar.first().map_or(false, |x| x.0.is_some())
        {
            for (_, x) in ar {
                self.ev(x, st)?;
            }
            if sg.2.is_some() {
                let v = self.fresh(&sg.2, &cx);
                self.fail = Some((st.clone(), v));
            }
            return Ok(self.fresh(&e.ty, &cx));
        }
        let mut b = c.b.clone();
        if let Some(t) = &e.ty {
            p.unify(&sg.1, t, &mut b);
        }
        if ps.is_empty() && &*p.m(d.m).name == "gabbro.bits" {
            if let Some(v) = self.end_of_type(nam, &b, st) {
                return Ok(v);
            }
        }
        let mut got: HashMap<Str, (Val, Option<(Str, Vec<Step>)>)> = HashMap::default();
        // The places that the callee reaches through the borrows inside its arguments.
        let mut written: Vec<(Str, Vec<Step>)> = vec![];
        if let (Some(r), Some((_, t)), false) = (&c.recv, ps.first().filter(|p| &*p.0 == "self"), st.clause) {
            if matches!(&**t, Tk::R(m, _) if m.is_empty()) {
                if nam != "len" {
                    self.whole(r, st)?;
                }
            } else {
                let gives = own == "slice" && matches!(nam, "fill" | "copy_from");
                let v = if gives { self.ev(r, &mut st.clause())? } else { self.ev(r, st)? };
                if !gives {
                    self.whole(r, st)?;
                }
                let v = self.val(v, st)?;
                self.parts_written(&v, 0, &mut written)?;
            }
        }
        let mut i = 0;
        for (n, x) in ar {
            if n.as_deref().map_or(false, |n| {
                matches!(n, "scope" | "where_true" | "after_ticket") || n == "stack" && drv == Some("prepare")
            }) {
                self.ev(x, st)?;
                continue;
            }
            let n = match n {
                Some(n) => Some(n.clone()),
                None => {
                    i += 1;
                    q.get(i - 1).map(|y| y.0.clone())
                }
            };
            let t = n.as_ref().and_then(|n| q.iter().find(|y| y.0 == *n)).map(|y| y.1.clone());
            if !t.as_ref().is_some_and(|t| matches!(&**t, Tk::R(m, _) if &**m == "out")) {
                self.whole(x, st)?;
            }
            let v = self.ev(x, st)?;
            if !t.as_ref().is_some_and(|t| matches!(&**t, Tk::R(m, _) if m.is_empty())) {
                let whole = self.val(v.clone(), st)?;
                if !st.clause {
                    self.parts_written(&whole, 0, &mut written)?;
                }
            }
            let mut pl = None;
            let mut v = v;
            if let Val::Ref(r, c) = &v {
                pl = Some((r.clone(), (**c).clone()));
                v = self.val(v.clone(), st)?;
            } else if t.as_ref().map_or(false, |t| matches!(&**t, Tk::R(m, _) if matches!(&**m, "mut" | "out"))) {
                pl = self.place(x, st)?;
            }
            // `&mut paused` given as another proof lends the proof alone, not the thread behind it.
            let proof = |t: &Ty| ntype(&deref(t)) == "paused";
            if x.ty.as_ref().is_some_and(proof) && !t.as_ref().is_some_and(proof) {
                pl = None;
            }
            if let Some(t) = &t {
                let t = p.subst(t, &b);
                self.coerce(st, &Some(t), &v, x.l, &format!("{} {}", d.name, n.as_deref().unwrap_or("")))?;
            }
            if let Some(n) = n {
                got.insert(n, (v, pl));
            }
        }
        for (n, _) in q {
            let (v, pl) = got.remove(n).unwrap_or_else(|| (Val::Obj(fresh("unit", Sort::V), None), None));
            args.push(v);
            places.push(pl);
        }
        // Nobody sees the value that an owner frees: what is moved out of it may leave its invariant broken.
        if !matches!(nam, "take" | "is_some") && (own, nam) != ("own", "free") {
            for a in &args {
                self.check_inv(a, st, e.l, &format!("argument of {}", d.name))?;
            }
        }
        if !st.clause && !matches!(nam, "take" | "is_some") {
            // What the callee reaches through a `&mut` inside an argument is whole too: it relies on that.
            for (r, c) in &written {
                let v = self.getp(st, r, c)?;
                let v = self.val(v, st)?;
                self.check_inv(&v, st, e.l, &format!("{r}, which {} reaches", d.name))?;
            }
        }
        self.starting = drv == Some("start");
        let r = self.apart(e, d, ps, &c.recv, ar, st);
        self.starting = false;
        r?;
        for a in &mut args {
            *a = self.detached(&a.clone(), st, 0)?;
        }
        if let Some(v) = self.builtin(e, c, d, &args, &places, st)? {
            return Ok(v);
        }
        let mut t2 = self.callst(f, &args, &b, st);
        for x in self.clauses(f, "requires") {
            match self.evb(&x, &mut t2) {
                Ok(g) => self.ob_of(&x, st, "requires", e.l, g, format!("{}: {}", d.name, txt(&x))),
                Err(_) => self.note("requires", e.l, Out::Unknown, format!("{}: {}", d.name, txt(&x))),
            }
        }
        self.falls(f, &t2, st, e.l);
        if d.body.is_some() && !p.m(d.m).std {
            if let Some(m) = verify(&p, f, &self.o, &self.sh, self.unroll, false) {
                self.of_callee(&m, d, &args, &t2, st, e.l);
                self.of_through(&m, d, c, &args, &t2, st, e.l, &b);
            }
        }
        self.cb = b.clone();
        let muts: Vec<usize> =
            ps.iter().enumerate().filter(|(i, x)| is_mut(&x.1) && *i < args.len()).map(|x| x.0).collect();
        let mut before = St::new(d.m);
        before.env = t2.env.clone();
        before.cx = t2.cx.clone();
        before.tb = t2.tb.clone();
        before.clause = true;
        let before = Rc::new(before);
        if own == "lent" && nam == "serves" {
            return Ok(Val::T(tru(true)));
        } // not decided by this tool
        let effective = matches!(own, "atomic" | "atomic_double" | "register" | "lent")
            && !matches!(nam, "address" | "len" | "part")
            || d.uses.iter().any(|u| &**u != "lock")
            || d.body.is_some() && d.waits;
        let ispure = muts.is_empty() && sg.2.is_none() && drv.is_none() && !effective;
        let rt = p.subst(&sg.1, &b);
        let rt = if has_g(&rt) { e.ty.clone() } else { Some(rt) };
        // Inside a body that stands for its value the parameters are those of the call.
        let rt = rt.map(|t| if has_g(&t) { p.subst(&t, &st.tb) } else { t });
        let res = if ispure && ntype(&sg.1) != "unit" {
            self.called(f, &args, &rt, st, &b)?
        } else {
            self.fresh(&rt, &cx)
        };
        if sg.2.is_some() || drv.is_some() {
            let mut fst = st.clone();
            let ev = if drv.is_none() {
                for &i in &muts {
                    self.mutate(f, i, &args[i], &places[i], &mut fst, &ps[i].1)?;
                }
                self.forget_kept(&written, &mut fst)?;
                let et = sg.2.as_ref().map(|t| p.subst(t, &b));
                let mut ev = self.fresh(&et, &cx);
                // What an operation of the language could not take comes back as it was.
                if let (Val::Rec(r), Some(t)) = (&ev, et.as_ref().filter(|t| ntype(t) == "Rejected")) {
                    let of = targs(t).first().cloned();
                    let same = |i: &usize| of.as_ref().is_some_and(|o| **o == *p.subst(&ps[*i].1, &b));
                    let mut gives = (0..args.len()).filter(same);
                    if let (true, Some(i), None) = (p.m(d.m).name.starts_with("gabbro."), gives.next(), gives.next()) {
                        if !matches!(args[i], Val::T(_)) {
                            ev = Val::Rec(r.set("value", args[i].clone()));
                        }
                    }
                }
                let mut t3 = self.callst(f, &args, &b, st);
                t3.err = Some(ev.clone());
                t3.old = Some(before.clone());
                for &i in &muts {
                    if let Some(pl) = &places[i] {
                        let v = self.getp(&fst, &pl.0, &pl.1)?;
                        let v = self.val(v, &fst)?;
                        t3.env.insert(ps[i].0.clone(), v);
                    }
                }
                for x in self.clauses(f, "ensures else") {
                    let g = self.evb(&x, &mut t3)?;
                    fst.pc.push(g);
                }
                ev
            } else {
                let v = ps.iter().zip(&args).map(|(p, a)| (p.0.clone(), a.clone())).collect();
                let a = Val::Rec(made(None, v));
                Val::Rec(made(None, vec![("arguments".into(), a)]))
            };
            self.fail = Some((fst, ev));
        }
        // A call that names its place leaves the failing way set above, and no other way of its own:
        // what it ensures stands, at the place it names.
        if let Some((r, c)) = self.named_place(f, &args, &places, &b, st)? {
            let place = Val::Ref(r, Rc::new(c));
            if !ispure || !st.clause {
                let mut after = t2.clone();
                after.old = Some(before.clone());
                after.res = Some(place.clone());
                for x in self.clauses(f, "ensures") {
                    if let Ok(g) = self.evb(&x, &mut after) {
                        if !is_true(g) {
                            st.pc.push(g);
                        }
                    }
                }
            }
            return Ok(place);
        }
        if let (Some("dispatch"), Val::Obj(t, _)) = (drv, &res) {
            let v = ps.iter().zip(&args).map(|(p, a)| (p.0.clone(), a.clone())).collect();
            self.tick.insert(*t, v);
        }
        let res = if drv == Some("run") {
            let mut back = vec![];
            for (i, (p, a)) in ps.iter().zip(&args).enumerate() {
                // What is borrowed for reading stays as it is; a loan that was handed over comes back with new contents.
                let kept = matches!(&*p.1, Tk::R(..)) && !muts.contains(&i);
                back.push((p.0.clone(), if kept { a.clone() } else { self.havoc(a, &None)? }));
            }
            Val::Rec(made(None, back))
        } else if let (true, Some(Val::Obj(t, _))) =
            (own == "ticket" && matches!(nam, "hand_over" | "wait"), args.first())
        {
            if let Some(v) = self.tick.get(t).cloned() {
                let mut o = vec![];
                for (n, a) in v {
                    let a = self.havoc(&a, &None)?;
                    o.push((n, a));
                }
                Val::Rec(made(None, o))
            } else {
                res
            }
        } else {
            res
        };
        let a0 = match args.first() {
            Some(a)
                if matches!(own, "own" | "lent" | "common" | "moving")
                    && matches!(nam, "into_common" | "another" | "only" | "allow" | "arrive" | "take_back") =>
            {
                self.val(a.clone(), st).ok()
            }
            _ => None,
        };
        let res = match a0 {
            Some(a) if matches!(a, Val::Arr(_)) => {
                if matches!(nam, "arrive" | "take_back" | "allow") {
                    self.havoc(&a, &None)?
                } else {
                    a
                }
            }
            _ => res,
        };
        let fl = self.fail.take();
        // One that takes up a `&mut` may write to another place from now on: this tool does not follow which.
        for (n, t) in ps.iter().filter(|x| d.takes.contains(&x.0)) {
            if !targets(&p, &deref(t), 0).is_empty() {
                return bad(format!("{n} takes up a borrow for writing"));
            }
        }
        self.forget_kept(&written, st)?;
        let mut after = t2;
        after.old = Some(before);
        // A move within a slice is known place by place; its header follows from that.
        let exact = match (own, nam, &args[..]) {
            ("slice", "move_within", [Val::Arr(a), Val::T(from), Val::T(to), Val::T(n)]) => {
                let (old, from, to, n) = (a.clone(), *from, *to, *n);
                let moved = Arr::new(a.ety.clone(), a.len, None, Rc::new(move |vc, i| {
                    let there = and(vec![le(to, i), lt(i, add(to, n))]);
                    let (x, y) = (old.get(vc, add(from, sub(i, to)))?, old.get(vc, i)?);
                    choose(vc, there, &x, &y)
                }));
                moved.owed(vec![], !a.clean.get());
                Some(Val::Arr(moved))
            }
            _ => None,
        };
        for &i in &muts {
            let nv = match &exact {
                Some(v) => {
                    if let Some((r, c)) = &places[i] {
                        self.setp(st, r, c, v.clone())?;
                    }
                    v.clone()
                }
                None => self.mutate(f, i, &args[i], &places[i], st, &ps[i].1)?,
            };
            if !same(&nv, &args[i]) {
                self.kept(&nv, st, 0)?;
            }
            after.env.insert(ps[i].0.clone(), nv);
        }
        after.res = Some(res.clone());
        // Memory that a kernel wrote has the contents that its `ensures` says only where a line of the platform says so.
        let told = match (drv, &res) {
            (Some("run"), Val::Rec(r)) => {
                // A loan that was handed over comes back as the memory that the kernel wrote.
                for &i in &muts {
                    r.m.borrow_mut().insert(ps[i].0.clone(), after.env[&ps[i].0].clone());
                }
                let line = if nam == "copy" { "copies_exactly" } else { "checked_code" };
                self.selected.iter().any(|s| &**s == line || &**s == "checked_code")
            }
            _ => true,
        };
        // Memory that both sides reach: its copy ensures nothing about contents.
        let both = |x: &Ex| {
            let t = x.ty.as_ref().map_or(String::new(), crate::vc::prog::show);
            t.contains("watched") || t.contains("shared")
        };
        let stream = nam == "copy" && &*p.m(d.m).name == "gabbro.accelerator" && ar.iter().any(|x| both(&x.1));
        if told && !stream && exact.is_none() && (!ispure || !st.clause) {
            for x in self.clauses(f, "ensures") {
                if let Ok(g) = self.evb(&x, &mut after) {
                    if !is_true(g) {
                        self.given.insert(g);
                        st.pc.push(g);
                    }
                }
            }
        }
        // Memory is given out filled with zeros; of whole numbers that is a fact about each element.
        if nam == "allocate_slice" && &*p.m(d.m).name == "gabbro.memory" && !st.clause {
            let whole = b.get("T").is_some_and(|t| matches!(&**t, Tk::N(n, ..) if crate::vc::prog::is_int(n)));
            if let (true, Val::Arr(a)) = (whole, &res) {
                let (a, q) = (a.clone(), bound(Sort::Int));
                self.bound.push(q);
                let v = a.get(self, q);
                self.bound.pop();
                if let Val::T(v) = v? {
                    st.pc.push(forall(vec![q], imp(between(int(0), q, a.len), eq(v, int(0)))));
                }
            }
        }
        if !st.clause {
            for &i in &muts {
                // Of memory without contents that the callee writes from the front on, no more is read than it says.
                if let (Some((r, c)), Some(v)) = (&places[i], after.env.get(&ps[i].0).cloned()) {
                    let gives = matches!(&*ps[i].1, Tk::R(m, _) if &**m == "out");
                    if gives || own == "slice" && matches!(nam, "fill" | "copy_from") {
                        let said = |x: &Ex| txt(x).contains(&format!("written({})", ps[i].0));
                        let mut n = None;
                        if self.clauses(f, "ensures").iter().any(said) {
                            let us = Some(crate::vc::prog::named("usize"));
                            if let Val::T(w) = self.uf("written", &[v], &us, &cx) {
                                n = Some(w);
                            }
                        }
                        if n.is_some() {
                            self.promise(st, r, c);
                        }
                        self.grows(st, r, c, n);
                    }
                }
                if let Some((r, c)) = &places[i] {
                    self.stays_in_range(st, (r, c), &Some(p.subst(&ps[i].1, &b)), e.l)?;
                }
            }
            self.lend_out(f, &muts, &places, &mut after, st)?;
        }
        // `ensures result == n` with a number: the number itself
        if d.cl.len() == 1 {
            if let (Val::T(_), Some((k, c))) = (&res, d.cl.first()) {
                if let ("ensures", K::Bin(o, a, b)) = (&**k, &c.k) {
                    if &**o == "==" && matches!(&a.k, K::Id(x) if &**x == "result") {
                        if let Ok(Val::T(v)) = self.ev(b, &mut after) {
                            if crate::vc::term::val(v).is_some() {
                                self.fail = fl;
                                return Ok(Val::T(v));
                            }
                        }
                    }
                }
            }
        }
        self.fail = fl;
        Ok(res)
    }
    /// A value under another name: a `&mut` stays a borrow of its place.
    /// `bits.smallest::[T]()`, `largest` and `width`: numbers for a concrete type, for a parameter a name of its own.
    fn end_of_type(&mut self, n: &str, b: &Bind, st: &St) -> Option<Val> {
        let mut t = b.get("T")?.clone();
        while let Tk::G(g) = &*t.clone() {
            match st.tb.get(g).filter(|x| **x != t) {
                Some(x) => t = x.clone(),
                None => {
                    let v = app(&format!("bits.{n}:{g}"), vec![], Sort::Int);
                    let (low, high) = match n {
                        "smallest" => (mul(int(-1), pow2(127)), int(0)),
                        "largest" => (int(1), sub(pow2(128), int(1))),
                        "width" => (int(1), int(128)),
                        _ => return None,
                    };
                    self.fact(and(vec![le(low, v), le(v, high)]));
                    return Some(Val::T(v));
                }
            }
        }
        let name = ntype(&t).to_string();
        if !is_int(&name) {
            return None;
        }
        let (w, signed) = (width(&name), name.starts_with('i'));
        Some(Val::T(match n {
            "smallest" => if signed { mul(int(-1), pow2(w - 1)) } else { int(0) },
            "largest" => sub(pow2(if signed { w - 1 } else { w }), int(1)),
            "width" => int(w as i64),
            _ => return None,
        }))
    }
    pub(super) fn handed(&mut self, x: &Ex, st: &mut St) -> R<Val> {
        self.whole(x, st)?;
        if x.ty.as_ref().is_some_and(is_mut) { self.part_value(x, st) } else { self.evv(x, st) }
    }
    /// A part of a new value: a `&mut` stays a borrow of its place.
    pub(super) fn part_value(&mut self, x: &Ex, st: &mut St) -> R<Val> {
        self.whole(x, st)?;
        let v = self.ev(x, st)?;
        if !x.ty.as_ref().is_some_and(is_mut) {
            return self.val(v, st);
        }
        if !matches!(v, Val::Ref(..)) {
            if let (K::Id(_) | K::Fld(..) | K::Idx(..), Some((r, c))) = (&x.k, self.place(x, st)?) {
                return Ok(Val::Ref(r, Rc::new(c)));
            }
        }
        if let Val::Ref(..) = v { Ok(v) } else { self.val(v, st) }
    }
    /// The places behind the `&mut` parts of a value.
    pub(super) fn parts_written(&mut self, v: &Val, depth: usize, o: &mut Vec<(Str, Vec<Step>)>) -> R<()> {
        let p = self.p.clone();
        match v {
            _ if depth > 3 => return bad("a borrow too deep in a value"),
            Val::Rec(r) => {
                for (n, t) in r.ft.iter() {
                    let holds = t.as_ref().is_none_or(|t| !targets(&p, t, 0).is_empty());
                    if !holds {
                        continue;
                    }
                    match r.f(self, n)? {
                        Val::Ref(x, c) => o.push((x, (*c).clone())),
                        x => self.parts_written(&x, depth + 1, o)?,
                    }
                }
            }
            Val::Uni(u) => {
                let Some(d) = u.ty.as_ref().and_then(tdecl) else { return Ok(()) };
                for (c, fs) in p.d(d).cases.clone() {
                    for (n, t) in fs {
                        if targets(&p, &t, 0).is_empty() {
                            continue;
                        }
                        let made = u.m.borrow().get(&(c.clone(), n.clone())).cloned();
                        match made.map_or_else(|| (u.g)(self, &c, &n), Ok)? {
                            Val::Ref(x, c) => o.push((x, (*c).clone())),
                            x => self.parts_written(&x, depth + 1, o)?,
                        }
                    }
                }
            }
            Val::Arr(a) if a.ety.as_ref().is_some_and(|t| !targets(&p, t, 0).is_empty()) => {
                let Some(n) = crate::vc::term::val(a.len).and_then(|n| n.small()).filter(|n| *n <= 64) else {
                    return bad("an array of borrows for writing");
                };
                let mut i = 0;
                while n > i {
                    match a.get(self, int(i))? {
                        Val::Ref(x, c) => o.push((x, (*c).clone())),
                        x => self.parts_written(&x, depth + 1, o)?,
                    }
                    i += 1;
                }
            }
            _ => {}
        }
        Ok(())
    }
    /// Nothing but the size is known of these places any more.
    pub(super) fn forget(&mut self, places: &[(Str, Vec<Step>)], st: &mut St) -> R<()> {
        for (r, c) in places {
            let v = self.getp(st, r, c)?;
            let v = self.val(v, st)?;
            let n = self.havoc(&v, &None)?;
            self.setp(st, r, c, n)?;
        }
        Ok(())
    }
    /// The same after a call, which leaves each of these places whole: their invariants hold.
    fn forget_kept(&mut self, places: &[(Str, Vec<Step>)], st: &mut St) -> R<()> {
        self.forget(places, st)?;
        for (r, c) in places {
            let v = self.getp(st, r, c)?;
            self.kept(&v, st, 0)?;
        }
        Ok(())
    }
    /// The invariants of a value that a callee gives back whole, and of the records in it.
    fn kept(&mut self, v: &Val, st: &mut St, deep: usize) -> R<()> {
        if deep > 3 {
            return Ok(());
        }
        let v = self.val(v.clone(), st)?;
        let cx = self.top.cx.clone();
        match &v {
            Val::Rec(r) => {
                if r.ty.is_none() {
                    return Ok(());
                }
                st.pc.extend(self.invs(r, &cx)?);
                for (n, t) in r.ft.iter() {
                    // Behind a `&mut`, or looked at: what else there is gets its facts when it is looked at.
                    if !t.as_ref().is_some_and(is_mut) && !r.m.borrow().contains_key(n) {
                        continue;
                    }
                    let x = r.f(self, n)?;
                    self.kept(&x, st, deep + 1)?;
                }
            }
            Val::Uni(u) => {
                let p = self.p.clone();
                if let Some(d) = u.ty.as_ref().and_then(tdecl) {
                    let cases = p.d(d).cases.clone();
                    let only = small(u.tag);
                    for (ci, (c, fs)) in cases.iter().enumerate() {
                        if only.is_some_and(|i| i != ci as i64) {
                            continue;
                        }
                        for (f, _) in fs {
                            let x = u.p(self, c, f)?;
                            self.kept(&x, st, deep + 1)?;
                        }
                    }
                }
            }
            Val::Arr(a) => {
                let mut ks: Vec<T> = a.m.borrow().keys().copied().collect();
                ks.extend(a.dirty.borrow().iter().copied());
                ks.sort_by_key(|k| k.0);
                ks.dedup();
                for k in ks {
                    let x = a.get(self, k)?;
                    self.kept(&x, st, deep + 1)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    /// A result that borrows for writing changes its sources later: what it can reach is unknown from now on, and of the
    /// `ensures` those stay that read nothing of it.
    fn lend_out(
        &mut self, f: usize, muts: &[usize], places: &[Option<(Str, Vec<Step>)>], after: &mut St, st: &mut St,
    ) -> R<()> {
        let p = self.p.clone();
        let d = p.d(f);
        let Some((ps, result, _)) = &d.sig else { return Ok(()) };
        let reached = targets(&p, result, 0);
        if reached.is_empty() || d.attrs.iter().any(|a| matches!(&**a, "guard" | "fresh")) {
            return Ok(());
        }
        let mut some = false;
        for &i in muts {
            let (n, t) = &ps[i];
            if !d.from.is_empty() && !d.from.contains(n) {
                continue;
            }
            let Some(v) = after.env.get(n).cloned() else { continue };
            let v = self.unknown_at(&v, &deref(t), &reached, 0)?;
            if let Val::Rec(r) = &v {
                if r.ty.is_some() {
                    let cx = self.top.cx.clone();
                    st.pc.extend(self.invs(r, &cx)?);
                }
            }
            if let Some((r, c)) = &places[i] {
                self.setp(st, r, c, v.clone())?;
            }
            after.env.insert(n.clone(), v);
            some = true;
        }
        if some {
            for x in self.clauses(f, "ensures") {
                if apart_from(&p, &x, &reached) {
                    if let Ok(g) = self.evb(&x, after) {
                        st.pc.push(g);
                    }
                }
            }
        }
        Ok(())
    }
    /// The value with every part unknown that one of the types reaches.
    fn unknown_at(&mut self, v: &Val, t: &Ty, reached: &[Ty], depth: usize) -> R<Val> {
        let p = self.p.clone();
        if matches!(v, Val::Obj(_, Some(t)) if !crate::vc::walk::sizes(ntype(&open(t))).is_empty()) {
            let n = self.havocp(v, &["[]".into()], &St::new(0))?;
            // Values are written over values: as much is written as before.
            let (us, cx) = (Some(crate::vc::prog::named("usize")), self.top.cx.clone());
            let (a, b) = (self.uf("written", &[v.clone()], &us, &cx), self.uf("written", &[n.clone()], &us, &cx));
            let same = self.eq(&a, &b, 0)?;
            self.fact(same);
            return Ok(n);
        }
        if reached.iter().any(|r| same_type(r, t) || contains_type(&p, r, t, 0)) {
            return self.havoc(v, &None);
        }
        if !reached.iter().any(|r| contains_type(&p, t, r, 0)) {
            return Ok(v.clone());
        }
        match v {
            Val::Rec(r) if depth < 4 => {
                let mut o = r.clone();
                for (n, t) in r.ft.iter() {
                    let Some(t) = t else { return self.havoc(v, &None) };
                    let x = r.f(self, n)?;
                    if matches!(x, Val::Ref(..)) {
                        continue;
                    }
                    let y = self.unknown_at(&x, &deref(t), reached, depth + 1)?;
                    o = o.set(n, y);
                }
                Ok(Val::Rec(o))
            }
            _ => self.havoc(v, &None),
        }
    }
    /// the conditions that a private function leaves to its callers
    pub(super) fn of_callee(&mut self, m: &Done, d: &Decl, args: &[Val], t2: &St, st: &mut St, l: i64) {
        for fm in &m.inferred {
            let mut u = vec![];
            unknowns(*fm, &mut HashSet::default(), &mut u);
            let mut map = HashMap::default();
            let mut ok = true;
            for x in u {
                let r = match m.entry.get(&x) {
                    Some(Entry::Gen(g)) => t2.cx.gen.get(g).copied(),
                    Some(Entry::Ends(g, k)) => {
                        let ty = t2.tb.get(g).cloned();
                        self.ends_of(&ty, st).map(|e| [e.0, e.1, e.2][*k as usize])
                    }
                    Some(Entry::Arg(i, path)) => (|| {
                        let mut v = args.get(*i)?.clone();
                        for s in path {
                            v = match (&v, &**s) {
                                (Val::Arr(a), "#len") => Val::T(a.len),
                                (Val::Uni(u), "#tag") => Val::T(u.tag),
                                (Val::Rec(r), n) if r.has(n) => r.f(self, n).ok()?,
                                _ => return None,
                            };
                        }
                        if let Val::T(t) = v {
                            Some(t)
                        } else {
                            None
                        }
                    })(),
                    _ => None,
                };
                match r {
                    Some(t) => {
                        map.insert(x, t);
                    }
                    None => ok = false,
                }
            }
            if ok {
                let g = replace(*fm, &mut map);
                self.ob(
                    st,
                    "requires",
                    l,
                    g,
                    format!("{}: inferred {}", d.name, tshow(*fm).chars().take(90).collect::<String>()),
                );
            }
        }
    }
    /// A call of a parameter of this function, or of a name it is generic in, with its values
    /// and the facts there: what a function given for it owes is decided at the givings.
    fn note_through(&mut self, c: &Call, st: &St, vals: Vec<Val>) {
        if st.clause || self.q > 0 {
            return;
        }
        let p = self.p.clone();
        let d = p.d(self.d);
        let key = match &c.f.k {
            K::Id(n)
                if d.sig.as_ref().is_some_and(|s| s.0.iter().any(|x| &x.0 == n))
                    || d.gens.iter().any(|x| &x.0 == n) =>
            {
                n.clone()
            }
            _ => return,
        };
        let sig = vals
            .iter()
            .map(|v| match v {
                Val::T(t) => tshow(*t),
                _ => "?".to_string(),
            })
            .collect::<Vec<_>>()
            .join(",");
        if self.through_seen.insert(format!("{key}({sig})")) {
            self.through.push(Through { key, args: vals, pc: st.pc.clone() });
        }
    }
    pub(super) fn at_path(&mut self, v: &Val, path: &[Str]) -> Option<T> {
        let mut v = v.clone();
        for s in path {
            v = match (&v, &**s) {
                (Val::Arr(a), "#len") => Val::T(a.len),
                (Val::Uni(u), "#tag") => Val::T(u.tag),
                (Val::Rec(r), n) if r.has(n) => r.f(self, n).ok()?,
                _ => return None,
            };
        }
        match v {
            Val::T(t) => Some(t),
            _ => None,
        }
    }
    /// The function a value stands for: a name, `type.method`, or the one literal on this line.
    fn given_fn(&self, e: &Ex, m: usize) -> Option<usize> {
        self.given_fn_at(e, m, 0)
    }
    fn given_fn_at(&self, e: &Ex, m: usize, depth: usize) -> Option<usize> {
        if depth > 8 {
            return None;
        }
        let p = &self.p;
        let named = |n: &str| match p.find(m, n) {
            Some(Ent::D(f)) if &*p.d(f).kind == "fn" => Some(f),
            // A constant that names a function stands for that function where it is given.
            Some(Ent::D(c)) if &*p.d(c).kind == "const" => {
                p.d(c).val.as_ref().and_then(|v| self.given_fn_at(v, p.d(c).m, depth + 1))
            }
            _ => None,
        };
        match &e.k {
            K::Id(n) => named(n),
            K::Fld(a, meth) => a.ty.as_ref().and_then(|t| p.method(t, meth)),
            K::Gen(a, _) => self.given_fn_at(a, m, depth + 1),
            K::Uninit => {
                let line = p.d(self.d).at.1 + e.l;
                let mut found = p.fnvalues_all().iter().filter(|v| v.3 == line && v.4 == p.d(self.d).m).map(|v| v.1);
                let f = found.next()?;
                found.next().is_none().then_some(f)
            }
            _ => None,
        }
    }
    /// The function a type argument stands for, by its declaration or its name.
    fn given_ty(&self, t: &Ty, b: &Bind, m: usize) -> Option<usize> {
        let p = &self.p;
        match &**t {
            Tk::N(_, _, Some(f), _) => Some(*f),
            Tk::N(n, ..) | Tk::C(n) => match p.find(m, n) {
                Some(Ent::D(f)) if &*p.d(f).kind == "fn" => Some(f),
                _ => None,
            },
            Tk::G(n) => b.get(n).and_then(|x| self.given_ty(x, b, m)),
            _ => None,
        }
    }
    /// The conditions of a function given for a parameter, or as a type argument, owed at the
    /// calls of that parameter in the callee, with what is known there.
    pub(super) fn of_through(&mut self, m: &Done, d: &Decl, c: &Call, args: &[Val], t2: &St, st: &mut St, l: i64, b: &Bind) {
        if m.through.is_empty() || st.clause {
            return;
        }
        let p = self.p.clone();
        let Some(sg) = d.sig.clone() else { return };
        // This call's entry terms, as terms of the caller.
        let mut gmap: HashMap<T, T> = HashMap::default();
        for (x, ent) in &m.entry {
            let r = match ent {
                Entry::Gen(g) => t2.cx.gen.get(g).copied(),
                Entry::Ends(g, k) => {
                    let ty = t2.tb.get(g).cloned();
                    self.ends_of(&ty, st).map(|e| [e.0, e.1, e.2][*k as usize])
                }
                Entry::Arg(i, path) => args.get(*i).and_then(|v| self.at_path(v, path)),
            };
            if let Some(t) = r {
                gmap.insert(*x, t);
            }
        }
        for th in &m.through {
            let f = match sg.0.iter().position(|x| &x.0 == &th.key) {
                Some(_) => {
                    // The argument expression for this parameter, named or in its place.
                    let skip = usize::from(c.recv.is_some() && sg.0.first().is_some_and(|x| &*x.0 == "self"));
                    let mut ex = if skip > 0 && sg.0[0].0 == th.key { c.recv.clone() } else { None };
                    let mut pos = 0;
                    for (n, x) in &c.a {
                        let pname = match n {
                            Some(n) => Some(n.clone()),
                            None => {
                                let name = sg.0.get(skip + pos).map(|x| x.0.clone());
                                pos += 1;
                                name
                            }
                        };
                        if pname.as_ref() == Some(&th.key) {
                            ex = Some(x.clone());
                        }
                    }
                    ex.and_then(|x| self.given_fn(&x, st.cx.m))
                }
                None => b.get(&th.key).and_then(|t| self.given_ty(t, b, st.cx.m)),
            };
            let Some(f) = f else { continue };
            let Some(fm) = verify(&p, f, &self.o, &self.sh, self.unroll, false) else { continue };
            if fm.inferred.is_empty() {
                continue;
            }
            // The facts at the call of the parameter, as terms of the caller.
            let mut there = st.clone();
            for fact in &th.pc {
                let g = replace(*fact, &mut gmap);
                if !there.pc.contains(&g) {
                    there.pc.push(g);
                }
            }
            for fm_term in &fm.inferred {
                let mut u = vec![];
                unknowns(*fm_term, &mut HashSet::default(), &mut u);
                let mut map: HashMap<T, T> = HashMap::default();
                let mut ok = true;
                for x in u {
                    let r = match fm.entry.get(&x) {
                        Some(Entry::Gen(g)) => t2.cx.gen.get(g).copied(),
                        Some(Entry::Ends(g, k)) => {
                            let ty = t2.tb.get(g).cloned();
                            self.ends_of(&ty, st).map(|e| [e.0, e.1, e.2][*k as usize])
                        }
                        Some(Entry::Arg(i, path)) => th
                            .args
                            .get(*i)
                            .and_then(|v| self.at_path(v, path))
                            .map(|t| replace(t, &mut gmap)),
                        None => None,
                    };
                    match r {
                        Some(t) => {
                            map.insert(x, t);
                        }
                        None => ok = false,
                    }
                }
                if !ok {
                    continue;
                }
                let g = replace(*fm_term, &mut map);
                self.ob(
                    &mut there,
                    "requires",
                    l,
                    g,
                    format!(
                        "{}: inferred {} (through {})",
                        p.d(f).name,
                        tshow(*fm_term).chars().take(80).collect::<String>(),
                        d.name
                    ),
                );
            }
        }
    }
    /// The steps of a place as regions, where neither is the written part of `unwritten`.
    fn as_regions(way: &[Step]) -> Option<Vec<Reg>> {
        way.iter()
            .map(|s| match s {
                Step::F(f) => Some(Reg::F(f.clone())),
                Step::I(i) => Some(Reg::I(vec![Some((*i, add(*i, int(1))))])),
                Step::S(lo, n) => Some(Reg::I(vec![Some((*lo, add(*lo, *n)))])),
                Step::W => None,
                Step::P(c, f) => Some(Reg::F(format!("{c}.{f}").into())),
            })
            .collect()
    }
    /// An index into a slice a variable borrows: the part it borrows and the index
    /// into that part are one interval of the place behind the borrow.
    fn composed(&mut self, a: &Ex, x: &Ex, st: &mut St) -> R<Option<(Str, Vec<Reg>)>> {
        let Some((r, c)) = self.place(a, st)? else { return Ok(None) };
        let (r, c) = self.behind(st, &r, &c)?;
        let Some((Step::S(lo, _), pre)) = c.split_last() else { return Ok(None) };
        let Some(mut regs) = Self::as_regions(pre) else { return Ok(None) };
        let iv = if let K::Rng(..) = &x.k {
            let (lo2, hi2) = self.part(x, st)?;
            Some((add(*lo, lo2), add(*lo, hi2)))
        } else {
            match self.ev(x, st)? {
                Val::T(i) if sort(i) == Sort::Int => Some((add(*lo, i), add(*lo, add(i, int(1))))),
                _ => None,
            }
        };
        regs.push(Reg::I(vec![iv]));
        Ok(Some((r, regs)))
    }
    /// root and steps of a place that an argument names, ranges as steps
    pub fn region(&mut self, e: &Ex, st: &mut St) -> R<Option<(Str, Vec<Reg>)>> {
        Ok(match &e.k {
            K::Un(o, x) if o.starts_with('&') || &**o == "*" => self.region(x, st)?,
            K::Id(n) => {
                if let Some(Val::Ref(to, way)) = st.env.get(n).cloned() {
                    // A variable that stands for a borrow names the place behind it.
                    if let Some(regs) = Self::as_regions(&way) {
                        Some((to.clone(), regs))
                    } else if st.env.contains_key(n) {
                        Some((n.clone(), vec![]))
                    } else {
                        None
                    }
                } else if st.env.contains_key(n) {
                    Some((n.clone(), vec![]))
                } else {
                    None
                }
            }
            K::Fld(a, f) => self.region(a, st)?.map(|mut p| {
                p.1.push(Reg::F(f.clone()));
                p
            }),
            K::Idx(..) | K::Idxn(..) => {
                if let K::Idx(a, x) = &e.k {
                    if let Some(p) = self.composed(a, x, st)? {
                        return Ok(Some(p));
                    }
                }
                let (a, xs) = match &e.k {
                    K::Idx(a, x) => (a, vec![x.clone()]),
                    K::Idxn(a, x) => (a, x.clone()),
                    _ => return Ok(None),
                };
                let Some(mut p) = self.region(a, st)? else { return Ok(None) };
                let mut r = vec![];
                for x in &xs {
                    if let K::Rng(..) = &x.k {
                        r.push(Some(self.part(x, st)?));
                    } else {
                        r.push(match self.ev(x, st)? {
                            Val::T(i) if sort(i) == Sort::Int => Some((i, add(i, int(1)))),
                            _ => None,
                        });
                    }
                }
                p.1.push(Reg::I(r));
                Some(p)
            }
            _ => None,
        })
    }
    /// The array of which the call gives the group its part.
    pub(super) fn part_of_group(&self, c: &Call) -> Option<String> {
        let d = self.p.d(c.fun?);
        (d.known() == ("group_id", "part")).then(|| c.a.first().map_or(String::new(), |x| txt(&x.1)))
    }
    /// Notes an access to memory of the group; `one` where all its lanes do it together.
    fn by_group(&mut self, e: &Ex, st: &St, w: bool, l: i64, one: bool) -> R<bool> {
        let x = if let K::Un(o, x) = &e.k { if matches!(&**o, "&" | "&mut") { x } else { e } } else { e };
        let (a, at) = if let K::Idx(a, at) = &x.k { (a, Some(at)) } else { (x, None) };
        let known = match &a.k {
            K::Id(n) => self.grouped.get(n).cloned(),
            K::Call(c) => self.part_of_group(c),
            _ => None,
        };
        if known.is_none() && (!is_group(&a.ty) || at.is_some()) {
            return Ok(false);
        }
        if self.q > 0 || st.clause || !self.bound.is_empty() || self.inl {
            return Ok(true);
        }
        let mut st = st.clause();
        let (i, rng) = match at {
            Some(x) if matches!(x.k, K::Rng(..)) => {
                let (lo, hi) = self.part(x, &mut st)?;
                (lo, Some(hi))
            }
            Some(x) => (self.evt(x, &mut st)?, None),
            None => (int(0), Some(pow2(64))),
        };
        let root = known.map_or_else(|| txt(a), |n| format!("part {n}"));
        self.gt.push(Gm { root, i, pc: st.pc.clone(), w, l, phase: self.phase, rng, one });
        Ok(true)
    }
    /// notes an access of a lane to an array that several lanes write
    pub(super) fn lanes(&mut self, e: &Ex, st: &St, w: bool, l: i64) {
        self.passed(e, st, w, l);
        if self.by_group(e, st, w, l, false).unwrap_or(false) {
            return;
        }
        let p = self.p.clone();
        let d = p.d(self.d);
        if self.q > 0 || st.clause || !self.bound.is_empty() || self.inl || !on_grid(d) {
            return;
        }
        self.inl = true;
        let r = self.region(e, &mut st.clause());
        self.inl = false;
        let Ok(Some((root, s))) = r else { return };
        let Some(Reg::I(r)) = s.first() else { return };
        let Some((_, t)) = d.sig.as_ref().and_then(|s| s.0.iter().find(|x| x.0 == root)) else { return };
        if !is_mut(t) || show(t).contains("atomic") {
            return;
        }
        self.touch.push(Touch { root: root.to_string(), r: r.clone(), pc: st.pc.clone(), w, l, g: false });
    }
    /// Notes what a pass does to a place, for the loops around whose passes run at the same time.
    pub(super) fn passed(&mut self, e: &Ex, st: &St, w: bool, l: i64) {
        if self.passes.is_empty() || self.q > 0 || st.clause || !self.bound.is_empty() || self.inl {
            return;
        }
        self.inl = true;
        let r = self.region(e, &mut st.clause());
        self.inl = false;
        let Ok(Some((root, s))) = r else { return };
        if !s.iter().any(|x| matches!(x, Reg::I(_))) {
            return;
        }
        let starting = self.starting;
        for f in self.passes.iter_mut().filter(|f| f.outside.contains(&root) && (f.meets != Meets::Jobs || starting)) {
            f.did.push((root.clone(), s.clone(), st.pc.clone(), w, l));
        }
    }
    /// two arguments of one call, one of them written, name different places
    pub(super) fn apart(
        &mut self,
        e: &Ex,
        d: &Decl,
        ps: &[(Str, Ty)],
        recv: &Option<Ex>,
        ar: &[(Option<Str>, Ex)],
        st: &mut St,
    ) -> R<()> {
        let mut v: Vec<(Str, Ty, Ex)> = vec![];
        let mut q = ps;
        if let (Some(r), true) = (recv, ps.first().map_or(false, |x| &*x.0 == "self")) {
            v.push((ps[0].0.clone(), ps[0].1.clone(), r.clone()));
            q = &q[1..];
        }
        let mut i = 0;
        for (n, x) in ar {
            let y = match n {
                Some(n) => q.iter().find(|y| y.0 == *n),
                None => {
                    i += 1;
                    q.get(i - 1)
                }
            };
            if let Some(y) = y {
                v.push((y.0.clone(), y.1.clone(), x.clone()));
            }
        }
        v.retain(|x| matches!(&*x.1, Tk::R(..)));
        let mut t2 = st.clause();
        let mut rs = vec![];
        for (n, t, x) in &v {
            let r = self.region(x, &mut t2)?;
            rs.push((n.clone(), is_mut(t), r));
        }
        for (_, t, x) in &v {
            let together = of_group(d);
            if !self.by_group(x, st, is_mut(t), e.l, together)? {
                self.lanes(x, st, is_mut(t), e.l);
            }
        }
        for i in 0..rs.len() {
            for j in i + 1..rs.len() {
                let ((n, m, Some(a)), (n2, m2, Some(b))) = (&rs[i], &rs[j]) else { continue };
                if a.0 != b.0 || !(*m || *m2) {
                    continue;
                }
                let mut diff = vec![];
                let mut sep = false;
                for (x, y) in a.1.iter().zip(&b.1) {
                    match (x, y) {
                        (Reg::F(x), Reg::F(y)) if x != y => {
                            sep = true;
                            break;
                        }
                        (Reg::I(x), Reg::I(y)) => {
                            for (u, v) in x.iter().zip(y) {
                                if let (Some(u), Some(v)) = (u, v) {
                                    diff.push(le(u.1, v.0));
                                    diff.push(le(v.1, u.0));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if !sep {
                    let w = format!("{n} and {n2} of {}", d.name);
                    self.ob(st, "apart", e.l, or(diff), w);
                }
            }
        }
        Ok(())
    }
    /// an argument after the call: only what the function changes, where its body is known
    pub fn mutate(
        &mut self,
        f: usize,
        i: usize,
        v: &Val,
        pl: &Option<(Str, Vec<Step>)>,
        st: &mut St,
        ty: &Ty,
    ) -> R<Val> {
        let p = self.p.clone();
        let mut paths: Option<Vec<Path>> = if Sets::local(&p, f) {
            Some(self.sh.borrow_mut().sets.of(&p, f).get(&i).map(|s| s.iter().cloned().collect()).unwrap_or_default())
        } else {
            None
        };
        if content(&p.subst(ty, &self.cb)).is_some() {
            paths = Some(vec![vec!["[]".into()]]);
        }
        // The argument was read with what lies behind its borrows; its place keeps the borrows themselves.
        let mut held = None;
        if let Some((r, c)) = pl {
            let here = self.getp(st, r, c)?;
            let mut parts = vec![];
            if matches!(here, Val::Rec(_)) && self.parts_written(&here, 0, &mut parts).is_ok() && !parts.is_empty() {
                held = Some(here);
            }
        }
        let holds = held.is_some();
        let v = &held.unwrap_or_else(|| v.clone());
        let mut nv = v.clone();
        match paths {
            Some(ps) if !ps.iter().any(|x| x.is_empty()) => {
                for q in &ps {
                    nv = self.havocp(&nv, q, st)?;
                }
            }
            _ => nv = self.havoc(v, &if has_g(ty) { None } else { Some(deref(ty)) })?,
        }
        if let (Some(pl), false) = (pl, same(&nv, v)) {
            self.setp(st, &pl.0, &pl.1, nv.clone())?;
        }
        if holds { self.detached(&nv, st, 0) } else { Ok(nv) }
    }
    pub fn havoc(&mut self, v: &Val, ty: &Option<Ty>) -> R<Val> {
        let cx = self.top.cx.clone();
        Ok(match v {
            Val::Arr(a) => {
                let (et, nm) = (a.ety.clone(), format!("h!{}[]", number()));
                Val::Arr(Arr::new(et.clone(), a.len, None, Rc::new(move |vc, i| Ok(vc.named(&et, &nm, &[i], &cx)))))
            }
            Val::Rec(r) => {
                if r.ty.is_none() {
                    v.clone()
                } else {
                    // No callee and no pass stores another borrow in it [`borrow-stored`]: those it has stay.
                    let had: Vec<(Str, Val)> = r.m.borrow().iter().map(|(n, x)| (n.clone(), x.clone())).collect();
                    let mut new = self.fresh(&r.ty, &cx);
                    for (n, x) in had {
                        let mut parts = vec![];
                        let inner = matches!(x, Val::Rec(_)) && self.parts_written(&x, 0, &mut parts).is_ok() && !parts.is_empty();
                        let keep = if let Val::Ref(..) = x { x } else if inner { self.havoc(&x, &r.t(&n))? } else { continue };
                        if let Val::Rec(q) = &new {
                            new = Val::Rec(q.set(&n, keep));
                        }
                    }
                    new
                }
            }
            Val::Uni(u) => self.fresh(&u.ty, &cx),
            Val::Obj(_, t) => {
                let t = t.clone().or_else(|| ty.clone());
                let n = self.fresh(&t, &cx);
                if let (Val::Obj(..), Some(t)) = (&n, &t) {
                    if ntype(&open(t)) == "view" {
                        if let (Ok(a), Ok(b)) = (self.extents(v, &cx), self.extents(&n, &cx)) {
                            let q = self.eq(&Val::Arr(a), &Val::Arr(b), 0)?;
                            self.fact(q);
                        }
                    }
                }
                n
            }
            Val::T(t) if sort(*t) == Sort::Bool => Val::T(fresh("v", Sort::Bool)),
            _ => {
                if ty.is_none() {
                    Val::T(fresh("v", Sort::Int))
                } else {
                    self.fresh(ty, &cx)
                }
            }
        })
    }
    pub(super) fn havocp(&mut self, v: &Val, q: &[Str], st: &St) -> R<Val> {
        let Some(h) = q.first() else { return self.havoc(v, &None) };
        let cx = self.top.cx.clone();
        match v {
            Val::Obj(_, t) if &**h == "[]" => {
                let n = self.havoc(v, &None)?;
                if let (Val::Obj(..), Some(t)) = (&n, t) {
                    let k = open(t);
                    let p = self.p.clone();
                    for s in sizes(ntype(&k)) {
                        if let Some(m) = p.method(&k, s) {
                            let rt = p.d(m).sig.as_ref().map(|s| s.1.clone());
                            let (a, b) = (self.field(v, s, &rt, &cx, &None)?, self.field(&n, s, &rt, &cx, &None)?);
                            let e = self.eq(&a, &b, 0)?;
                            self.fact(e);
                        }
                    }
                }
                Ok(n)
            }
            Val::Rec(r) if r.has(h) => {
                let x = r.f(self, h)?;
                let t = r.t(h);
                let n = if q.len() > 1 {
                    self.havocp(&x, &q[1..], st)?
                } else if t.as_ref().map_or(false, |t| ntype(t) == "own" || matches!(&**t, Tk::R(..))) {
                    self.fresh(&t, &cx)
                } else {
                    self.havoc(&x, &t)?
                };
                let s = r.set(h, n);
                s.clean.set(r.clean.here(st));
                Ok(Val::Rec(s))
            }
            // Behind a borrow: it stays the borrow of its place, whose contents `forget` has forgotten.
            Val::Ref(..) => Ok(v.clone()),
            _ => self.havoc(v, &None),
        }
    }
    /// Is `e` a part of what a `&mut` parameter or an `own` names, and no part of something with several owners?
    fn alone(&self, e: &Ex, st: &St) -> bool {
        let shared = |t: &Option<Ty>| t.as_ref().is_none_or(|t| show(t).contains("common") || matches!(&**t, Tk::R(..)));
        match &e.k {
            K::Fld(a, _) if matches!(a.k, K::Id(_)) => {
                let one = |t: &Ty| is_mut(t) || ntype(t) == "own" && !show(t).contains("common");
                a.ty.as_ref().is_some_and(one)
                    && st.env.contains_key(&*txt(a))
                    && self.p.d(self.d).body.as_ref().is_some_and(|b| undivided(&self.p, b, &txt(a), e))
            }
            K::Fld(a, _) => !shared(&a.ty) && self.alone(a, st),
            _ => false,
        }
    }
    pub(super) fn builtin(
        &mut self,
        e: &Ex,
        c: &Call,
        d: &Decl,
        a: &[Val],
        pl: &[Option<(Str, Vec<Step>)>],
        st: &mut St,
    ) -> R<Option<Val>> {
        let p = self.p.clone();
        if &*p.m(d.m).name != "gabbro.core" {
            return Ok(None);
        }
        let (o, n) = d.known();
        let cx = st.cx.clone();
        let us = Some(crate::vc::prog::named("usize"));
        if o == "atomic" {
            // Whoever holds the record alone reads what it wrote last; another operation leaves any value.
            let alone = c.recv.as_ref().is_some_and(|r| self.alone(r, st));
            if let (true, Some(Some(q))) = (alone, pl.first()) {
                let new = match n {
                    "load" => return Ok(Some(self.val(a[0].clone(), st)?)),
                    "store" => a[1].clone(),
                    _ => self.havoc(&a[0], &None)?,
                };
                self.setp(st, &q.0, &q.1, new)?;
                return Ok(None);
            }
            return Ok(if n == "new" { Some(a[0].clone()) } else { None });
        }
        let gen = if let K::Gen(_, g) = &c.f.k { g.first().cloned().flatten() } else { None };
        let sym = self.sym_ends(&e.ty, st);
        Ok(Some(match (n, a.first(), a.get(1)) {
            ("same_bits", Some(x), Some(y)) => {
                let (x, y) = (self.val(x.clone(), st)?, self.val(y.clone(), st)?);
                Val::T(self.eq(&x, &y, 0)?)
            }
            ("is_some", Some(Val::Uni(u)), _) => Val::T(eq(u.tag, int(0))),
            ("or", Some(Val::Uni(u)), Some(y)) => {
                // The field of `some` is unnamed in the declaration (`some(T)`); ask under its own name.
                let fld = u
                    .ty
                    .as_ref()
                    .and_then(tdecl)
                    .and_then(|d| self.p.d(d).cases.iter().find(|c| &*c.0 == "some").and_then(|c| c.1.first()))
                    .map(|f| f.0.clone())
                    .unwrap_or_else(|| "value".into());
                let x = u.p(self, "some", &fld)?;
                choose(self, eq(u.tag, int(0)), &x, y)?
            }
            ("take", Some(Val::Uni(u)), _) if o == "optional" => {
                if let Some(q) = &pl[0] {
                    let w = u.clone();
                    self.setp(
                        st,
                        &q.0,
                        &q.1,
                        Val::Uni(Uni::new(u.ty.clone(), int(1), Rc::new(move |vc, c, f| w.p(vc, c, f)))),
                    )?;
                }
                a[0].clone()
            }
            ("replace", Some(_), Some(y)) if o == "place" => {
                if let Some(q) = &pl[0] {
                    self.setp(st, &q.0, &q.1, y.clone())?;
                }
                a[0].clone()
            }
            ("copy", Some(x), _) => x.clone(),
            ("select", Some(Val::T(c)), Some(x)) => choose(self, *c, x, &a[2])?,
            ("min", Some(Val::T(x)), Some(Val::T(y))) => Val::T(ite(lt(*x, *y), *x, *y)),
            ("max", Some(Val::T(x)), Some(Val::T(y))) => Val::T(ite(lt(*y, *x), *x, *y)),
            ("saturate", Some(Val::T(x)), _) => match int_of(&e.ty) {
                Some(t) => Val::T(word::clamp(*x, width(&t), t.starts_with('i'))),
                _ => match sym {
                    Some(ends) => Val::T(self.clamp_sym(*x, ends.0, ends.1)),
                    _ => return Ok(None),
                },
            },
            ("wrap", Some(Val::T(x)), _) => match int_of(&e.ty) {
                Some(t) => Val::T(word::wrap(*x, width(&t), t.starts_with('i'))),
                _ => match sym {
                    Some(ends) => Val::T(self.wrap_sym(*x, ends.0, ends.1)),
                    _ => return Ok(None),
                },
            },
            ("convert", Some(Val::T(x)), _) if int_of(&e.ty).is_some() || sym.is_some() => {
                let g = self.rng(&plain(e.ty.as_ref().expect("type")), *x, &cx)?;
                let mut f = st.clone();
                f.pc.push(not(g));
                let u = self.unknown();
                self.fail = Some((f, u));
                st.pc.push(g);
                Val::T(*x)
            }
            ("align_of", ..) => Val::T(self.word()),
            ("precision", ..) => {
                let Some(t) = gen else { return Ok(None) };
                for q in [st.tb.get(&*show(&t)).cloned(), Some(t)].into_iter().flatten() {
                    let mut q = q;
                    while matches!(ntype(&q), "vec" | "flushed") {
                        q = targs(&q)[0].clone();
                    }
                    if let Some(k) = match ntype(&q) {
                        "f16" => Some(11),
                        "bf16" => Some(8),
                        "f32" => Some(24),
                        "f64" => Some(53),
                        _ => None,
                    } {
                        return Ok(Some(Val::T(int(k))));
                    }
                }
                return Ok(None);
            }
            ("size_of", ..) => {
                let Some(t) = gen else { return Ok(None) };
                let t = st.tb.get(&*show(&t)).cloned().unwrap_or_else(|| p.subst(&t, &st.tb));
                Val::T(self.size(&t, &cx)?)
            }
            ("get" | "first", Some(Val::Arr(v)), _) => {
                let i = if n == "get" { self.int(&a[1])? } else { int(0) };
                let g = between(int(0), i, v.len);
                let mut f = st.clone();
                f.pc.push(not(g));
                let u = self.unknown();
                self.fail = Some((f, u));
                st.pc.push(g);
                v.get(self, i)?
            }
            ("split" | "split_mut", Some(Val::Arr(v)), Some(Val::T(k))) => {
                let (v, k) = (v.clone(), *k);
                self.ob(st, "requires", e.l, and(vec![le(int(0), k), le(k, v.len)]), n.into());
                if let (true, Some(q)) = (n == "split_mut", &pl[0]) {
                    let h = self.havoc(&a[0], &None)?;
                    self.setp(st, &q.0, &q.1, h)?;
                }
                let w = v.clone();
                let l = Arr::new(v.ety.clone(), k, None, Rc::new(move |vc, i| w.get(vc, i)));
                l.owed(v.dirty.borrow().clone(), v.all.get());
                let w = v.clone();
                let r =
                    Arr::new(v.ety.clone(), sub(v.len, k), None, Rc::new(move |vc, i| w.get(vc, add(k, i))));
                let d = v.dirty.borrow().iter().map(|x| sub(*x, k)).collect();
                r.owed(d, v.all.get());
                if v.clean.get() {
                    l.clean.set(true);
                    l.all.set(false);
                    r.clean.set(true);
                    r.all.set(false);
                }
                Val::Rec(made(None, vec![("left".into(), Val::Arr(l)), ("right".into(), Val::Arr(r))]))
            }
            ("len", Some(Val::Arr(v)), _) => Val::T(v.len),
            ("take_apart", Some(Val::Rec(r)), _) if r.has("room") => {
                let b = r.base.clone().ok_or("base")?;
                let s = r.clone();
                let ft = b.ft.clone();
                let v = Rec::new(b.ty.clone(), ft, r.clean.get(), Rc::new(move |vc, n| s.f(vc, n)));
                let bt = cx_ty("block", &p).expect("type");
                let q = self.fresh(&Some(Arc::new(Tk::N("own".into(), vec![bt], p.core("own"), None))), &cx);
                for (k, w) in [("size", "room"), ("unit", "unit")] {
                    let x = self.field(&q, k, &us, &cx, &None)?;
                    let y = r.f(self, w)?;
                    let g = self.eq(&x, &y, 0)?;
                    self.fact(g);
                }
                Val::Rec(made(None, vec![("value".into(), Val::Rec(v)), ("rest".into(), q)]))
            }
            ("make", Some(b), Some(Val::Rec(r))) if o == "block" => {
                let (s, u) = (self.field(b, "size", &us, &cx, &None)?, self.field(b, "unit", &us, &cx, &None)?);
                let z = self.size(r.ty.as_ref().ok_or("type")?, &cx)?;
                let w = self.word();
                let g = and(vec![le(z, self.int(&s)?), le(w, self.int(&u)?)]);
                self.ob(st, "requires", e.l, g, "make: the object fits".into());
                Val::Rec(Self::block_rec(r, s, u))
            }
            _ => return Ok(None),
        }))
    }
    pub(super) fn word(&mut self) -> T {
        let w = cst("word bytes", Sort::Int);
        self.fact(or(vec![eq(w, int(4)), eq(w, int(8))]));
        w
    }
    pub(super) fn size(&mut self, t: &Ty, cx: &Cx) -> R<T> {
        let p = self.p.clone();
        let n = ntype(t);
        let a = targs(t);
        if n == "bits_of" && !a.is_empty() {
            if let Some(k) = self.cv(&a[0], cx).ok().and_then(small) {
                return Ok(int(k / 8));
            }
        }
        if let Some(d) = tdecl(t) {
            let d = p.d(d);
            if &*d.kind == "record" && !d.attrs.iter().any(|x| &**x == "opaque") {
                let bd: Bind = d.gens.iter().map(|g| g.0.clone()).zip(a.iter().cloned()).collect();
                let mut r = int(0);
                for (_, x) in &d.fields {
                    let s = self.size(&p.subst(x, &bd), cx)?;
                    r = add(r, s);
                }
                return Ok(r);
            }
            if let Some(n) = d.stated.filter(|_| &*d.kind == "layout") {
                return Ok(int(n));
            }
            if &*d.kind == "layout" && a.is_empty() {
                if let (Some(o), Some((_, x))) = (d.last, d.fields.last()) {
                    return Ok(add(int(o), self.size(x, cx)?));
                }
            }
        }
        if n == "optional" && ntype(&a[0]) == "own" {
            return Ok(mul(int(3), self.word()));
        }
        if is_int(n) {
            return Ok(int(((width(n) + 7) / 8).max(1) as i64));
        }
        if is_float(n) {
            return Ok(int(match n {
                "f8" | "f8_wide" => 1,
                "f16" | "bf16" => 2,
                "f64" => 8,
                _ => 4,
            }));
        }
        if let Tk::A(k, x) = &**t {
            let q = self.size(x, cx)?;
            let k = self.num(k, cx)?;
            return Ok(mul(k, q));
        }
        if matches!(n, "le" | "be") {
            return self.size(&a[0], cx);
        }
        let v = self.uf(&format!("size_of.{}", show(t)), &[], &Some(crate::vc::prog::named("usize")), cx);
        let v = self.int(&v)?;
        self.fact(between(int(0), v, pow2(63)));
        if let Tk::G(g) = &**t {
            if let Some(bs) = self.bounds_of(g) {
                if super::value::int_kind(&bs).is_some() {
                    // The size of a number is its width in bytes, rounded up.
                    let wd = self.end_facts(g, &bs).2;
                    self.fact(and(vec![le(int(1), v), le(wd, mul(int(8), v)), lt(mul(int(8), v), add(wd, int(8)))]));
                    if super::value::int_kind(&bs) == Some(1) {
                        self.fact(eq(mul(int(8), v), wd));
                    }
                }
            }
        }
        Ok(v)
    }
}
