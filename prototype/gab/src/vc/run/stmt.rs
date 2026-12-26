//! Statements: the states that go on from each, joined where ways meet.
use super::whole::given_as;
use super::*;

/// The steps for the question whether an end of a function can be reached.
const REACH: usize = 100_000;

impl Vc {
    pub fn block(&mut self, b: &[S], sts: Vec<St>) -> R<Vec<St>> {
        let n = self.defers.len();
        let base: HashSet<Str> = sts.first().map_or(HashSet::default(), |s| s.env.keys().cloned().collect());
        let r = self.statements(b, sts).and_then(|v| self.exits(v, n, false));
        self.defers.truncate(n);
        let mut r = r?;
        // A borrow that was declared in this block ends here: what it points to holds its invariant again.
        if self.q == 0 {
            let l = b.last().map_or(0, |s| s.l);
            for st in &mut r {
                let news: Vec<Str> =
                    st.env.keys().filter(|k| !base.contains(*k) && !k.starts_with('#')).cloned().collect();
                for name in &news {
                    let Some(v) = st.env.get(name).cloned() else { continue };
                    let mut places: Vec<(Str, Vec<Step>)> = vec![];
                    if let Val::Ref(to, way) = &v {
                        places.push((to.clone(), (**way).clone()));
                    }
                    if self.parts_written(&v, 0, &mut places).is_ok() {
                        for (rr, c) in places {
                            self.check_place(st, &rr, &c, l, "end of a borrow")?;
                        }
                    }
                }
            }
        }
        Ok(r)
    }
    /// Runs the `defer` blocks from the `n`th on, the last one first, as an exit to there does.
    fn exits(&mut self, mut sts: Vec<St>, n: usize, failing: bool) -> R<Vec<St>> {
        let all = self.defers.clone();
        for i in (n..all.len()).rev() {
            if !all[i].1 || failing {
                self.defers.truncate(i);
                sts = self.block(&all[i].0, sts)?;
            }
        }
        self.defers = all;
        Ok(sts)
    }
    fn statements(&mut self, b: &[S], mut sts: Vec<St>) -> R<Vec<St>> {
        for x in b {
            if sts.is_empty() {
                return Ok(sts);
            }
            // Once, however many ways lead here.
            if let Sk::Defer(b, failing) = &x.k {
                self.defers.push((b.clone(), *failing));
                continue;
            }
            let mut o = vec![];
            for st in sts {
                let mut keep = st.clone();
                match self.stmt(x, st) {
                    Ok(v) => o.extend(v),
                    Err(z) => {
                        self.note("model", x.l, Out::Unmodelled, z);
                        keep.guards.retain(|g| keep.env.contains_key(g));
                        o.push(keep);
                    }
                }
            }
            sts = self.join(o.into_iter().map(|s| (None, s)).collect())?;
            if sts.len() > 24 {
                self.note("model", x.l, Out::Unmodelled, "ways".into());
                sts.truncate(24);
            }
        }
        Ok(sts)
    }
    /// one state for the ways that meet: a choice for each value that differs, and the facts of each way under its condition
    pub(super) fn join(&mut self, v: Vec<(Option<T>, St)>) -> R<Vec<St>> {
        if v.len() < 2 || !self.o.join {
            return Ok(v.into_iter().map(|x| x.1).collect());
        }
        let mut gs: Vec<Vec<(Option<T>, St)>> = vec![];
        let first = v[0].1.env.clone();
        for (s, a) in v {
            // A borrow in a record leads to one place in each state, so ways on which it leads to others stay apart.
            let mut leads: Vec<Vec<(Str, Vec<Step>)>> = vec![];
            let ns: Vec<Str> = gs.iter().map(|g| &g[0].1).chain([&a]).flat_map(|b| b.env.iter())
                .filter(|(n, x)| !matches!(x, Val::T(_)) && first.get(*n).is_none_or(|y| !same(x, y)))
                .map(|x| x.0.clone()).collect();
            for b in gs.iter().map(|g| &g[0].1).chain([&a]) {
                let mut o = vec![];
                for n in &ns {
                    if let Some(x) = b.env.get(n) {
                        self.parts_written(x, 0, &mut o)?;
                    }
                }
                leads.push(o);
            }
            let mine = leads.pop();
            let mut leads = leads.into_iter();
            match gs.iter_mut().find(|g| {
                let b = &g[0].1;
                leads.next() == mine && b.guards == a.guards && b.env.iter().all(|(k, x)| a.env.get(k).map_or(true, |y| alike(x, y)))
            }) {
                Some(g) => g.push((s, a)),
                None => gs.push(vec![(s, a)]),
            }
        }
        let mut o = vec![];
        for g in gs {
            if g.len() == 1 {
                o.extend(g.into_iter().map(|x| x.1));
                continue;
            }
            let mut k = 0;
            while g.iter().all(|x| x.1.pc.len() > k && x.1.pc[k] == g[0].1.pc[k]) {
                k += 1;
            }
            let sel: Vec<T> = g.iter().map(|x| x.0.unwrap_or_else(|| fresh("way", Sort::Bool))).collect();
            let mut r = g[0].1.clone();
            r.pc.truncate(k);
            let any = or(sel.clone());
            if !is_true(any) {
                r.pc.push(any);
            }
            for (c, (_, s)) in sel.iter().zip(&g) {
                for f in &s.pc[k..] {
                    let f = imp(*c, *f);
                    if !is_true(f) && !r.pc.contains(&f) {
                        r.pc.push(f);
                    }
                }
            }
            // What one way has written only in part counts as unwritten behind both.
            for n in g.iter().flat_map(|x| x.1.env.keys()).filter(|n| n.starts_with("#w:")) {
                if !g.iter().all(|x| x.1.env.contains_key(n)) {
                    r.env.insert(n.clone(), Val::T(int(0)));
                }
            }
            let ks: Vec<Str> = r.env.keys().cloned().collect();
            for n in ks {
                if !g.iter().all(|x| x.1.env.contains_key(&n)) {
                    if !n.starts_with("#w:") {
                        r.env.remove(&n);
                    }
                    continue;
                }
                let mut w = g[g.len() - 1].1.env[&n].clone();
                for i in (0..g.len() - 1).rev() {
                    let y = g[i].1.env[&n].clone();
                    w = choose(self, sel[i], &y, &w)?;
                }
                r.env.insert(n, w);
            }
            o.push(r);
        }
        Ok(o)
    }
    pub fn bind(&mut self, b: &Bd, v: Val, st: &mut St, t: &Option<Ty>) -> R<()> {
        match b {
            Bd::V(n) => {
                st.env.insert(n.clone(), v);
                st.ty.insert(n.clone(), t.clone());
            }
            Bd::Tup(bs) => {
                let Val::Rec(r) = v else { return bad("tuple") };
                for (x, (k, t)) in bs.iter().zip(r.ft.iter()) {
                    let w = r.f(self, k)?;
                    self.bind(x, w, st, t)?;
                }
            }
            Bd::Skip => {}
        }
        Ok(())
    }
    pub(super) fn after(
        &mut self,
        end: &End,
        fail: Option<(St, Val)>,
        f: &mut dyn FnMut(&mut Vc, St, Val) -> R<St>,
    ) -> R<Vec<St>> {
        let Some((mut st, ev)) = fail else { return Ok(vec![]) };
        match end {
            End::None => Ok(vec![]),
            End::Val(e) => {
                let v = self.ev(e, &mut st)?;
                Ok(vec![f(self, st, v)?])
            }
            End::Block(n, b) => {
                if let Some(n) = n {
                    st.env.insert(n.clone(), ev);
                }
                self.block(b, vec![st])
            }
        }
    }
    pub(super) fn stmt(&mut self, x: &S, mut st: St) -> R<Vec<St>> {
        let l = x.l;
        let p = self.p.clone();
        Ok(match &x.k {
            Sk::Let(b, w, v, end) => {
                if let (Bd::V(n), Some(K::Call(c))) = (b, v.as_ref().map(|v| &v.k)) {
                    if let Some(of) = self.part_of_group(c) {
                        self.grouped.insert(n.clone(), of);
                    }
                }
                let Some(v) = v else {
                    let Bd::V(n) = b else { return bad("let") };
                    let cx = st.cx.clone();
                    let u = self.fresh(w, &cx);
                    st.env.insert(n.clone(), u);
                    st.ty.insert(n.clone(), w.clone());
                    self.empty(n, &mut st);
                    return Ok(vec![st]);
                };
                self.fail = None;
                let val0 = self.handed(v, &mut st)?;
                let fl = self.fail.take();
                let t = w.clone().or_else(|| v.ty.as_ref().map(plain));
                let (w2, t2, b2) = (w.clone(), t.clone(), b);
                let without = matches!(v.k, K::Uninit);
                let mut bf = |vc: &mut Vc, mut q: St, x: Val| -> R<St> {
                    let y = vc.val(x.clone(), &q)?;
                    vc.coerce(&mut q, &w2, &y, l, "let")?;
                    vc.bind(b2, x, &mut q, &t2)?;
                    if let (true, Bd::V(n)) = (without, b2) {
                        vc.empty(n, &mut q);
                    }
                    if let (Some(Tk::R(m, _)), Bd::V(n)) = (t2.as_deref(), b2) {
                        if &**m == "mut" {
                            if let Some(pp) = path(v) {
                                if !q.env.contains_key(&pp[0]) {
                                    if let Val::Rec(z) = vc.look(n, &q)? {
                                        z.clean.set(true);
                                        q.guards.push(n.clone());
                                    }
                                }
                            }
                        }
                    }
                    Ok(q)
                };
                let a = bf(self, st, val0)?;
                let mut r = vec![a];
                r.extend(self.after(end, fl, &mut bf)?);
                r
            }
            Sk::Assign(pe, op, v, end) => {
                let lin = op.ends_with('!');
                let op: &Str = &op.trim_end_matches('!').into();
                if let K::Idx(a, _) = &pe.k {
                    if is_group(&a.ty) {
                        self.ev(v, &mut st)?;
                        if &**op != "=" {
                            self.gmem(pe, &mut st, false)?;
                        }
                        self.gmem(pe, &mut st, true)?;
                        return Ok(vec![st]);
                    }
                }
                let pl = self.place(pe, &mut st)?;
                self.fail = None;
                if let (true, Some((r, c))) = (&**op != "=", &pl) {
                    self.is_written(&mut st, r, c, l, txt(pe))?;
                }
                let val0 = if &**op != "=" {
                    let mut q = pe.ty.clone();
                    while let Some(t) = &q {
                        let n = match &**t {
                            Tk::R(_, x) => some(x),
                            Tk::N(n, a, ..) if matches!(&**n, "le" | "be") => some(&a[0]),
                            _ => break,
                        };
                        q = n;
                    }
                    let e = Arc::new(E { steps: 0, k: K::Bin(op[..op.len() - 1].into(), pe.clone(), v.clone()), l, ty: q });
                    self.ev(&e, &mut st)?
                } else {
                    self.handed(v, &mut st)?
                };
                let fl = self.fail.take();
                self.lanes(pe, &st, true, l);
                self.fail = None;
                if pl.is_none() {
                    self.ev(pe, &mut st)?;
                }
                let without = matches!(v.k, K::Uninit);
                let mut bf = |vc: &mut Vc, mut q: St, v: Val| -> R<St> {
                    if lin {
                        if let Val::Uni(u) = vc.evv(pe, &mut q)? {
                            vc.ob(
                                &mut q,
                                "value-leaked",
                                l,
                                eq(u.tag, int(1)),
                                format!("the old value of {} is none", txt(pe)),
                            );
                        }
                    }
                    if let (Val::Ref(to, way), Some((r, c))) = (&v, &pl) {
                        let (to, way) = vc.behind(&q, to, way)?;
                        if to == *r && way.starts_with(c) {
                            // A part of itself, where the place it reaches has no name.
                            let v = vc.getp(&q, &to, &way)?;
                            vc.set_borrow(&mut q, r, c, v)?;
                            return Ok(q);
                        }
                        vc.set_borrow(&mut q, r, c, Val::Ref(to, Rc::new(way)))?;
                        return Ok(q);
                    }
                    let v = vc.val(v, &q)?;
                    let t = if let K::Id(n) = &pe.k { q.ty.get(n).cloned().flatten() } else { pe.ty.clone() }
                        .map(|t| deref(&t));
                    vc.coerce(&mut q, &t, &v, l, &txt(pe))?;
                    if let Some((r, c)) = &pl {
                        vc.setp(&mut q, r, c, v.clone())?;
                        if without {
                            vc.holes(&mut q, r, c);
                        } else {
                            vc.grows(&mut q, r, c, None);
                        }
                        vc.stays_in_range(&mut q, (r, c), &t, l)?;
                    }
                    // A value moved whole into a place holds its invariant there.
                    vc.check_inv(&v, &mut q, l, "moved")?;
                    Ok(q)
                };
                let a = bf(self, st, val0)?;
                let mut r = vec![a];
                r.extend(self.after(end, fl, &mut bf)?);
                r
            }
            Sk::Expr(e, end) => {
                self.fail = None;
                self.ev(e, &mut st)?;
                let fl = self.fail.take();
                let r = self.after(end, fl, &mut |_, q, _| Ok(q))?;
                let never =
                    e.ty.as_ref().map_or(false, |t| ntype(t) == "never") || matches!(&e.k, K::Call(c) if c.never);
                let mut o = if never { vec![] } else { vec![st] };
                o.extend(r);
                o
            }
            Sk::Assert(e) => {
                if let K::Lit(_, s, _) = &e.k {
                    if &**s == "false" {
                        self.ob(&mut st, "assert", l, tru(false), "unreachable".into());
                        return Ok(vec![]);
                    }
                }
                let g = self.evb(e, &mut st.clause())?;
                self.ob_of(e, &mut st, "assert", l, g, txt(e));
                vec![st]
            }
            Sk::Defer(..) => vec![st],
            Sk::Return(v, end, err, parts) => {
                if let Some(e) = err {
                    let x = self.evv(e, &mut st)?;
                    self.leave(&mut st, l, None, Some(x))?;
                    return Ok(vec![]);
                }
                let rt = p.d(self.d).sig.as_ref().map(|s| s.1.clone());
                let mut r = None;
                if let Some(ps) = parts {
                    let mut m = vec![];
                    for (n, y) in ps {
                        m.push((n.clone(), self.evv(y, &mut st)?));
                    }
                    r = Some(Val::Rec(made(None, m)));
                } else if let Some(v) = v {
                    self.fail = None;
                    self.whole(v, &mut st)?;
                    let x = self.ev(v, &mut st)?;
                    let mut given = vec![];
                    let to = targets(&p, v.ty.as_ref().unwrap_or(&crate::vc::prog::named("unit")), 0);
                    if let Val::Ref(r, c) = &x {
                        given.push(self.behind(&st, r, c)?);
                    } else {
                        self.parts_written(&x, 0, &mut given)?;
                    }
                    if !given.is_empty() {
                        // Whoever gets the borrow writes any value there: the invariants hold all the same.
                        let mut later = st.clone();
                        self.forget(&given, &mut later)?;
                        for (i, (r, c)) in given.iter().enumerate() {
                            self.stays_in_range(&mut later, (r, c), &to.get(i).cloned(), l)?;
                        }
                        for (n, t) in &p.d(self.d).sig.as_ref().map(|s| s.0.clone()).unwrap_or_default() {
                            if matches!(&**t, Tk::R(m, _) if &**m == "mut") {
                                let v = self.look(n, &later)?;
                                self.check_inv(&v, &mut later, l, &format!("through the result, {n}"))?;
                            }
                        }
                    }
                    let x = self.detached(&x, &st, 0)?;
                    let fl = self.fail.take();
                    self.coerce(&mut st, &rt, &x, l, "result")?;
                    let live = self.after(end, fl, &mut |vc, mut q, v| {
                        let v = vc.val(v, &q)?;
                        vc.leave(&mut q, l, Some(v), None)?;
                        q.guards.clear();
                        q.res = Some(Val::T(int(0)));
                        Ok(q)
                    })?;
                    let _ = live;
                    r = Some(x);
                }
                self.leave(&mut st, l, r, None)?;
                vec![]
            }
            Sk::Break(n) | Sk::Continue(n) => {
                let i = self.loops.iter().rposition(|y| n.is_none() || y.label == *n).ok_or("loop")?;
                let q = self.phase;
                let owed = self.loops[i].owed.clone();
                for mut st in self.exits(vec![st], self.loops[i].defers, false)? {
                    // What the head of the loop assumes whole is owed where the pass leaves.
                    for name in &owed {
                        if st.env.contains_key(name) {
                            let v = self.look(name, &st)?;
                            self.check_inv(&v, &mut st, l, "at break or continue")?;
                        }
                    }
                    if matches!(x.k, Sk::Break(_)) {
                        self.loops[i].bp.push(q);
                        self.loops[i].brk.push(st)
                    } else {
                        self.loops[i].cp.push(q);
                        self.loops[i].cont.push(st)
                    }
                }
                vec![]
            }
            Sk::Block(b) => self.block(b, vec![st])?,
            Sk::When(c, a, e) => {
                let (key, neg) = when_key(c);
                let base = cst(&format!("when!{key}"), Sort::Bool);
                let c = if neg { not(base) } else { base };
                let mut s1 = st.clone();
                s1.pc.push(c);
                let mut s2 = st;
                s2.pc.push(not(c));
                let mut r = self.block(a, vec![s1])?;
                r.extend(match e {
                    Some(e) => self.block(e, vec![s2])?,
                    None => vec![s2],
                });
                r
            }
            Sk::If(ce, a, e) => {
                let c = self.evb(ce, &mut st)?;
                if x.check {
                    // A `check` is asked like an `assert`, but what it finds is no refusal:
                    // proved, the test is needless; false for some values, a warning with them.
                    let p = not(c.clone());
                    self.ob_of(ce, &mut st, "check", l, p, txt(ce));
                }
                let mut s1 = st.clone();
                s1.pc.push(c);
                let mut s2 = st;
                s2.pc.push(not(c));
                let q0 = self.phase;
                let r1 = self.block(a, vec![s1])?;
                let q1 = self.phase;
                if q1 != q0 {
                    self.fork(&[q0]);
                }
                let r2 = match e {
                    Some(e) => self.block(e, vec![s2])?,
                    None => vec![s2],
                };
                {
                    let q = self.phase;
                    if q != q0 {
                        self.fork(&[q1, q]);
                    }
                }
                let one = r1.len() == 1 && r2.len() == 1;
                self.join(
                    r1.into_iter()
                        .map(|s| (if one { Some(c) } else { None }, s))
                        .chain(r2.into_iter().map(|s| (if one { Some(not(c)) } else { None }, s)))
                        .collect(),
                )?
            }
            Sk::Match(e, arms) => self.matching(e, arms, st)?,
            Sk::With(gs, b, e) => {
                let o = st.clone();
                let mut ns = vec![];
                for (n, g) in gs {
                    self.fail = None;
                    let v = self.evv(g, &mut st)?;
                    if let Val::Rec(r) = &v {
                        r.clean.set(true);
                    }
                    if let Some(n) = n {
                        st.env.insert(n.clone(), v);
                        st.ty.insert(n.clone(), None);
                        st.guards.push(n.clone());
                        ns.push(n.clone());
                    }
                }
                let g0 = st.guards.clone();
                let own = |t: &Option<Ty>| t.as_ref().is_some_and(|t| matches!(ntype(&deref(t)), "quiet" | "job_scope"));
                let n = gs.iter().filter(|g| !own(&g.1.ty)).count();
                self.under += n;
                let r = self.block(b, vec![st]);
                self.under -= n;
                let mut r = r?;
                for q in &mut r {
                    let more: Vec<Str> =
                        ns.iter().cloned().chain(q.guards.iter().filter(|n| !g0.contains(n)).cloned()).collect();
                    for n in more {
                        let v = self.look(&n, q)?;
                        self.check_inv(&v, q, l, &format!("end of with {n}"))?;
                        if let Some(i) = q.guards.iter().position(|x| *x == n) {
                            q.guards.remove(i);
                        }
                    }
                }
                if let Some(e) = e {
                    r.extend(self.block(e, vec![o])?);
                }
                r
            }
            Sk::Loop(y) => self.looped(y, l, st)?,
        })
    }
    pub(super) fn matching(&mut self, e: &Ex, arms: &[(Vec<Pat>, Blk)], mut st: St) -> R<Vec<St>> {
        self.fail = None;
        let p = self.p.clone();
        let v = self.evv(e, &mut st)?;
        // Through a `&mut` scrutinee a part binds its place, so writing it writes the value.
        let pl: Option<(Str, Vec<Step>)> = if e.ty.as_ref().is_some_and(is_mut) {
            let inner = match &e.k {
                K::Un(o, x) if matches!(&**o, "&" | "&mut" | "*") => x.clone(),
                _ => e.clone(),
            };
            let mut cs = st.clause();
            match self.place(&inner, &mut cs) {
                Ok(Some((r, c))) => self.behind(&st, &r, &c).ok(),
                _ => None,
            }
        } else {
            None
        };
        let mut out = vec![];
        let q0 = self.phase;
        let mut mids: Vec<u32> = vec![];
        let mut rest: Vec<T> = vec![];
        for (ps, b) in arms {
            let mut a = st.clone();
            let mut cs = vec![];
            let mut dead = false;
            for (pi, q) in ps.iter().enumerate() {
                match q {
                    Pat::Any => cs.push(and(rest.iter().map(|c| not(*c)).collect())),
                    Pat::Val(bs) => {
                        let mut vs = vec![];
                        for x in bs {
                            let mut s = St::new(p.d(self.d).m);
                            vs.push(self.ev(x, &mut s)?);
                        }
                        let c = match (&v, &vs[..]) {
                            (_, [x]) => self.eq(&v, x, 0)?,
                            (Val::T(t), [Val::T(x), Val::T(y)]) => between(*x, *t, *y),
                            _ => fresh("v", Sort::Bool),
                        };
                        cs.push(c);
                        rest.push(c);
                    }
                    Pat::Case(n, bs) => {
                        if let Val::Uni(u) = &v {
                            let d = p.d(u.ty.as_ref().and_then(tdecl).ok_or("match")?);
                            // A case the union has not: the checker refuses the arm; here it is no way at all.
                            let Some(i) = d.cases.iter().position(|x| x.0 == *n) else { dead = true; break };
                            let c = eq(u.tag, int(i as i64));
                            cs.push(c);
                            rest.push(c);
                            for (j, (w, bd)) in bs.iter().enumerate() {
                                let f = Self::part_name(w, bd, &d.cases[i].1, j)?;
                                let x = u.p(self, n, &f)?;
                                if pi == 0 {
                                    if d.open == Some(i) {
                                        if let Val::T(t) = &x {
                                            for (j, c) in d.codes.iter().enumerate() {
                                                if Some(j) != d.open {
                                                    a.pc.push(not(eq(*t, crate::vc::term::num(crate::vc::big::Big::from128(*c)))));
                                                }
                                            }
                                        }
                                    }
                                    if let (Some((root, way)), Bd::V(m)) = (&pl, bd) {
                                        let mut w = way.clone();
                                        w.push(Step::P(n.clone(), f.clone()));
                                        a.env.insert(m.clone(), Val::Ref(root.clone(), Rc::new(w)));
                                        a.ty.insert(m.clone(), None);
                                    } else {
                                        self.bind(bd, x, &mut a, &None)?;
                                    }
                                } else if let Bd::V(m) = bd {
                                    let y = a.env.get(m).cloned().ok_or("pattern")?;
                                    let z = choose(self, c, &x, &y)?;
                                    a.env.insert(m.clone(), z);
                                }
                            }
                        } else {
                            let c = fresh("arm", Sort::Bool);
                            cs.push(c);
                            rest.push(c);
                            for (_, bd) in bs {
                                if let Bd::V(m) = bd {
                                    let u = self.unknown();
                                    a.env.insert(m.clone(), u);
                                }
                            }
                        }
                    }
                }
            }
            if dead {
                continue;
            }
            let c = or(cs);
            if is_false(c) {
                continue;
            }
            a.pc.push(c);
            if self.phase != q0 {
                self.fork(&[q0]);
            }
            let r = self.block(b, vec![a])?;
            {
                let q = self.phase;
                mids.push(q);
            }
            let one = r.len() == 1;
            out.extend(r.into_iter().map(|s| (if one { Some(c) } else { None }, s)));
        }
        if self.phase != q0 {
            self.fork(&mids);
        }
        self.join(out)
    }
    /// a new phase that these reach without a barrier
    pub(super) fn fork(&mut self, from: &[u32]) {
        self.phase += 1;
        for q in from {
            self.edges.push((*q, self.phase));
        }
    }
    /// a way from one phase to another without a barrier
    pub(super) fn meets(&self, a: u32, b: u32) -> bool {
        let go = |a: u32, b: u32| {
            let mut seen = HashSet::from_iter([a]);
            let mut todo = vec![a];
            while let Some(x) = todo.pop() {
                if x == b {
                    return true;
                }
                for (y, z) in &self.edges {
                    if *y == x && seen.insert(*z) {
                        todo.push(*z);
                    }
                }
            }
            false
        };
        go(a, b) || go(b, a)
    }
    pub fn leave(&mut self, st: &mut St, l: i64, res: Option<Val>, err: Option<Val>) -> R<()> {
        for mut st in self.exits(vec![st.clone()], 0, err.is_some())? {
            self.left(&mut st, l, res.clone(), err.clone())?;
        }
        Ok(())
    }
    fn left(&mut self, st: &mut St, l: i64, res: Option<Val>, err: Option<Val>) -> R<()> {
        if self.q == 0 {
            // Only a note hangs on whether this end can be reached, so the question gets few steps.
            let of_policy = self.so.limit;
            self.so.limit = of_policy.min(REACH);
            let z = self.prove(st, tru(false)) == Ans::Proved;
            self.so.limit = of_policy;
            self.ends.push((l, z));
        }
        let p = self.p.clone();
        let Some(sg) = p.d(self.d).sig.as_ref() else { return Ok(()) };
        let cx = st.cx.clone();
        for (n, t) in &sg.0 {
            if matches!(&**t, Tk::R(m, _) if &**m == "mut" || &**m == "out") {
                let v = self.look(&given_as(st, n), st)?;
                self.check_inv(&v, st, l, &format!("at return, {n}"))?;
            }
        }
        for (n, t) in &sg.0 {
            if !is_mut(t) {
                continue;
            }
            let Some(k) = content(t) else { continue };
            let kt = content_ty(t);
            let top = self.top.clone();
            let (a, b) = (self.look(&given_as(&top, n), &top)?, self.look(&given_as(st, n), st)?);
            if same(&a, &b) {
                continue;
            }
            match (&a, &b) {
                (Val::Arr(x), Val::Arr(y)) => self.ob(st, "size", l, eq(x.len, y.len), n.to_string()),
                (Val::Obj(..), Val::Obj(..)) => {
                    for s in sizes(&k) {
                        let (x, y) = if &*k == "view" {
                            (Val::Arr(self.extents(&a, &cx)?), Val::Arr(self.extents(&b, &cx)?))
                        } else {
                            let rt = kt.as_ref().and_then(|kt| p.method(kt, s)).and_then(|m| p.d(m).sig.as_ref().map(|s| s.1.clone()));
                            (self.field(&a, s, &rt, &cx, &None)?, self.field(&b, s, &rt, &cx, &None)?)
                        };
                        let g = self.eq(&x, &y, 0)?;
                        self.ob(st, "size", l, g, n.to_string());
                    }
                }
                _ => {}
            }
        }
        for n in st.guards.clone() {
            let v = self.look(&n, st)?;
            self.check_inv(&v, st, l, &format!("at return, {n}"))?;
        }
        if let Some(r) = &res {
            self.check_inv(r, st, l, "result")?;
        }
        if let Some(e) = &err {
            self.check_inv(e, st, l, "error")?;
        }
        let mut t2 = St::new(p.d(self.d).m);
        t2.cx.gen = self.top.cx.gen.clone();
        t2.clause = true;
        t2.old = Some(Rc::new(self.top.clause()));
        for (n, t) in &sg.0 {
            let v = if is_mut(t) { self.look(&given_as(st, n), st)? } else { self.top.env[n].clone() };
            t2.env.insert(n.clone(), v);
        }
        if err.is_none() {
            self.all_out(st, &mut t2, l)?;
        }
        let k = if err.is_none() { "ensures" } else { "ensures else" };
        t2.res = res;
        t2.err = err;
        for x in self.clauses(self.d, k) {
            // A clause whose term cannot be built is not decided, never refuted by an invented goal.
            match self.evb(&x, &mut t2) {
                Ok(g) => self.ob_of(&x, st, "ensures", l, g, txt(&x)),
                Err(_) => self.note("ensures", l, Out::Unknown, txt(&x)),
            }
        }
        Ok(())
    }
}
