//! Statements: the variables of a way are kept beside it, and where ways meet the graph gets a parameter for what differs.
use super::*;

/// Whether `n` is only read and written element by element, with numbers that are written down.
fn by_number(b: &Blk, n: &str) -> bool {
    fn ex(e: &Ex, n: &str) -> bool {
        match &e.k {
            K::Id(x) => &**x != n,
            K::Idx(a, x) if matches!(&a.k, K::Id(y) if &**y == n) => matches!(&x.k, K::Lit(..)),
            K::Fld(a, f) if matches!(&a.k, K::Id(y) if &**y == n) => &**f == "len",
            K::Lit(..) | K::Dot(_) | K::Uninit => true,
            K::Arr(v) => v.iter().all(|x| ex(x, n)),
            K::Un(_, a) | K::As(a, _) | K::Gen(a, _) | K::Fld(a, _) | K::Try(a) => ex(a, n),
            K::Rep(a, b) | K::Bin(_, a, b) | K::Rng(_, a, b) | K::Idx(a, b) | K::Orelse(a, b) | K::Sum(_, a, b) | K::Quant(_, _, a, b) => ex(a, n) && ex(b, n),
            K::Idxn(a, v) => ex(a, n) && v.iter().all(|x| ex(x, n)),
            K::Lend(a, b, c) => ex(a, n) && ex(b, n) && ex(c, n),
            K::Call(c) => ex(&c.f, n) && c.a.iter().all(|x| ex(&x.1, n)) && c.recv.as_ref().is_none_or(|x| ex(x, n)),
        }
    }
    fn end(e: &End, n: &str) -> bool { match e { End::None => true, End::Val(x) => ex(x, n), End::Block(_, b) => by_number(b, n) } }
    let o = |b: &Option<Blk>, n: &str| b.as_ref().is_none_or(|b| by_number(b, n));
    b.iter().all(|s| match &s.k {
        Sk::Let(_, _, v, e) => v.as_ref().is_none_or(|v| ex(v, n)) && end(e, n),
        Sk::Assign(p, _, v, e) => ex(p, n) && ex(v, n) && end(e, n),
        Sk::Expr(x, e) => ex(x, n) && end(e, n),
        Sk::Assert(_) | Sk::Break(_) | Sk::Continue(_) => true,
        Sk::Defer(b, _) | Sk::Block(b) => by_number(b, n),
        Sk::Return(v, e, r, _) => v.as_ref().is_none_or(|v| ex(v, n)) && end(e, n) && r.as_ref().is_none_or(|v| ex(v, n)),
        Sk::If(c, a, b) | Sk::When(c, a, b) => ex(c, n) && by_number(a, n) && o(b, n),
        Sk::Match(c, a) => ex(c, n) && a.iter().all(|(_, b)| by_number(b, n)),
        Sk::With(a, b, e) => a.iter().all(|x| ex(&x.1, n)) && by_number(b, n) && o(e, n),
        Sk::Loop(l) => l.c.as_ref().is_none_or(|c| ex(c, n)) && l.src.as_ref().is_none_or(|c| ex(c, n)) && by_number(&l.b, n) && o(&l.e, n) && l.cl.iter().all(|(k, x)| &**k != "bounded" || ex(x, n)),
    })
}

impl<'a> Low<'a> {
    pub fn block(&mut self, b: &Blk) -> R<()> {
        self.f().scopes.push(HashMap::new());
        let depth = self.f().defers.len();
        for s in b.iter() {
            if self.cur.is_none() { break; }
            self.stmt(s).map_err(|e| if e.contains(" at line ") { e } else { format!("{e} at line {}", s.l) })?;
            if let Some(_) = self.fail.take() { return Err(un(format!("a failure without an answer at line {}", s.l))); }
        }
        if self.cur.is_some() { self.run_defers(depth, false)?; }
        self.f().defers.truncate(depth);
        self.f().scopes.pop();
        Ok(())
    }
    fn run_defers(&mut self, depth: usize, failing: bool) -> R<()> {
        let all: Vec<_> = self.f().defers[depth..].iter().rev().cloned().collect();
        for (b, on_fail) in all { if !on_fail || failing { let kept = std::mem::take(&mut self.f().defers); self.block(&b)?; self.f().defers = kept; } }
        Ok(())
    }
    /// The end of the function on this way.
    pub fn leave(&mut self, v: V, fails: bool) -> R<()> {
        if self.cur.is_none() { return Ok(()); }
        self.run_defers(0, fails)?;
        let f = self.g.k(T::B, fails as u64);
        let mut j = std::mem::replace(&mut self.f().ret, Join { depth: 0, ways: vec![] });
        // A way that fails has no result; it takes the shape of the others when they are known.
        self.go(&mut j, V::Rec(vec![V::S(f), v]));
        self.f().ret = j;
        Ok(())
    }
    /// What stands behind `else` when the operation before it failed.
    fn answer(&mut self, v: V, e: &End, t: &Ty) -> R<V> {
        let Some(f) = self.fail.take() else { return Ok(v) };
        let ok = self.g.not(f);
        match e {
            End::None => { self.fail = Some(f); Ok(v) }
            End::Val(x) => self.either(ok, |_| Ok(v), |l| l.as_ty(x, t)),
            End::Block(n, b) => self.either(ok, |_| Ok(v), |l| { if let Some(n) = n { l.f().scopes.push(HashMap::new()); l.bind(n, V::Unit); } l.block(b)?; if n.is_some() { l.f().scopes.pop(); } if l.cur.is_some() { return Err(un("an answer that goes on without a value")); } Ok(V::Unit) }),
        }
    }
    fn name(&mut self, b: &Bd, v: V, fresh: bool, t: Option<&Ty>) -> R<()> {
        match b {
            Bd::Skip => Ok(()),
            Bd::V(n) => {
                let mut v = self.own(v, fresh)?;
                if let (V::Rec(_), Some(t)) = (&v, t) {
                    if let Tk::A(..) = &*plain(t) {
                        let body = self.p.d(self.fr.last().unwrap().decl).body.clone();
                        if !body.is_some_and(|b| by_number(&b, n)) { v = self.settle(v, t)?; }
                    }
                }
                self.bind(n, v);
                Ok(())
            }
            Bd::Tup(bs) => { let v = self.held(v)?; let V::Rec(vs) = v else { return Err(un("a tuple")) }; for (b, v) in bs.iter().zip(vs) { self.name(b, v, fresh, None)?; } Ok(()) }
        }
    }
    fn fresh(e: &Ex) -> bool { matches!(&e.k, K::Lit(..) | K::Call(_) | K::Arr(_) | K::Rep(..) | K::Bin(..)) }

    fn stmt(&mut self, s: &S) -> R<()> {
        match &s.k {
            Sk::Let(b, t, v, e) => {
                let ty = match (t, v) { (Some(t), _) => self.sub(t), (None, Some(v)) => self.ty(&v.ty), _ => return Err(un("a name without a type")) };
                let Some(v) = v else {
                    // Written before it is read, so any value will do.
                    let x = self.blank(&ty)?;
                    return self.name(b, x, true, Some(&ty));
                };
                if let K::Uninit = &v.k { if self.p.fnvalues_all().iter().all(|f| f.3 != v.l) { let x = self.blank(&ty)?; return self.name(b, x, true, Some(&ty)); } }
                let x = if name_of(&ty) == "tile" && literal(v) { self.tile_zero(v, &ty)? } else { self.as_ty(v, &ty)? };
                let x = self.answer(x, e, &ty)?;
                if self.cur.is_none() { return Ok(()); }
                self.name(b, x, Self::fresh(v), Some(&ty))
            }
            Sk::Assign(p, op, v, e) => {
                let t = bare(&self.ty(&p.ty));
                let op = op.trim_end_matches('=');
                let pl = self.place(p)?;
                let x = if op.is_empty() { self.as_ty(v, &t)? } else {
                    let old = self.read(&pl)?;
                    if let V::Arr(..) = old { let y = self.expr(v)?; self.tile_op(op, old, y, &t)? } else {
                        let old = self.num(old)?;
                        let y = if op.starts_with("<<") || op.starts_with(">>") { self.expr(v)? } else { self.as_ty(v, &t)? };
                        let y = self.num(y)?;
                        V::S(self.arith(op, old, y, &t)?)
                    }
                };
                let x = self.answer(x, e, &t)?;
                if self.cur.is_none() { return Ok(()); }
                self.write(&pl, x)
            }
            Sk::Expr(x, e) => { let t = self.ty(&x.ty); let v = self.expr(x)?; if self.cur.is_none() { return Ok(()); } match e { End::Block(..) if self.fail.is_some() => { let f = self.fail.take().unwrap(); let ok = self.g.not(f); let End::Block(n, b) = e else { unreachable!() }; self.either(ok, |_| Ok(V::Unit), |l| { l.f().scopes.push(HashMap::new()); if let Some(n) = n { l.bind(n, V::Unit); } l.block(b)?; l.f().scopes.pop(); Ok(V::Unit) })?; } _ => { self.answer(v, e, &t)?; } } Ok(()) }
            Sk::Assert(_) => Ok(()),
            Sk::Defer(b, f) => { self.f().defers.push((b.clone(), *f)); Ok(()) }
            Sk::Block(b) => self.block(b),
            Sk::If(c, a, b) => {
                let c = self.word(c)?;
                self.either(c, |l| { l.block(a)?; Ok(V::Unit) }, |l| { if let Some(b) = b { l.block(b)?; } Ok(V::Unit) })?;
                Ok(())
            }
            Sk::When(c, a, b) => { let c = self.word(c)?; match self.g.c(c) { Some(0) => if let Some(b) = b { self.block(b) } else { Ok(()) }, Some(_) => self.block(a), None => Err(un("a `when` that is not decided")) } }
            Sk::Return(v, e, r, _) => {
                if r.is_some() { return self.leave(V::Unit, true); }
                let t = self.p.d(self.fr.last().unwrap().decl).sig.as_ref().map(|s| s.1.clone());
                let t = t.map(|t| self.sub(&t)).unwrap_or_else(|| Arc::new(Tk::Any));
                let v = match v { Some(v) => { let x = self.as_ty(v, &t)?; self.answer(x, e, &t)? } None => V::Unit };
                if let Some(f) = self.fail.take() { let ok = self.g.not(f); self.either(ok, |_| Ok(V::Unit), |l| { l.leave(V::Unit, true)?; Ok(V::Unit) })?; }
                self.leave(v, false)
            }
            Sk::Break(l) | Sk::Continue(l) => {
                let brk = matches!(&s.k, Sk::Break(_));
                let k = match l { Some(l) => self.f().loops.iter().rposition(|x| x.label.as_deref() == Some(l)).ok_or("the label of a loop")?, None => self.f().loops.len() - 1 };
                let mut x = self.f().loops.remove(k);
                self.go(if brk { &mut x.out } else { &mut x.next }, V::Unit);
                self.f().loops.insert(k, x);
                Ok(())
            }
            Sk::Match(x, arms) => self.choose(x, arms),
            Sk::With(..) => Err(un("a section")),
            Sk::Loop(l) => self.pass(l),
        }
    }
    fn blank(&mut self, t: &Ty) -> R<V> {
        if let Tk::A(n, x) = &*plain(t) { let n = crate::emit::types::array_len(self.p, n).ok_or("the length of an array")?; let (s, a) = self.size(x)?; let p = self.room(s * n, a); return Ok(V::Arr(p, n, x.clone())); }
        if name_of(t) == "tile" { return self.tile_room(t); }
        if let Some(m) = self.t(t) { return Ok(V::S(self.g.k(m, 0))); }
        if let Some(fs) = self.fields(t) { return Ok(V::Rec(fs.iter().map(|f| self.blank(&f.1)).collect::<R<_>>()?)); }
        Err(un(format!("a name of type {} without a value", show(t))))
    }

    fn choose(&mut self, x: &Ex, arms: &[(Vec<Pat>, Blk)]) -> R<()> {
        let t = self.ty(&x.ty);
        let v = self.expr(x)?;
        let v = self.held(v)?;
        let cases = case_types(self.p, &behind(&t));
        fn go(l: &mut Low, v: &V, t: &Ty, cases: &Option<Vec<(String, Vec<(String, Ty)>)>>, arms: &[(Vec<Pat>, Blk)]) -> R<()> {
            let Some((ps, body)) = arms.first() else { l.cur = None; return Ok(()) };
            let mut hit = l.g.k(T::B, 0);
            for p in ps {
                let c = match p {
                    Pat::Any => l.g.k(T::B, 1),
                    Pat::Val(xs) => {
                        let mut h = l.g.k(T::B, 0);
                        for x in xs {
                            let e = if let (V::Case(k, _), K::Dot(n)) = (v, &x.k) { let i = cases.as_ref().and_then(|c| c.iter().position(|c| c.0 == n.as_ref())).ok_or("a case")?; let i = l.g.i32(i as u32); l.g.eq(*k, i) }
                            else if let K::Rng(op, lo, hi) = &x.k { let n = l.num(v.clone())?; let s = l.signed(t); let (lo, hi) = (l.as_ty(lo, t)?, l.as_ty(hi, t)?); let (lo, hi) = (l.num(lo)?, l.num(hi)?); let a = l.g.lt(s, n, lo); let a = l.g.not(a); let b = if &**op == "..<" { l.g.lt(s, n, hi) } else { let b = l.g.lt(s, hi, n); l.g.not(b) }; l.g.mk(Op::And, T::B, &[a, b]) }
                            else { let n = l.num(v.clone())?; let y = l.as_ty(x, t)?; let y = l.num(y)?; l.arith("==", n, y, t)? };
                            h = l.g.mk(Op::Or, T::B, &[h, e]);
                        }
                        h
                    }
                    Pat::Case(n, _) => { let V::Case(k, _) = v else { return Err(un("a case of this value")) }; let i = cases.as_ref().and_then(|c| c.iter().position(|c| c.0 == n.as_ref())).ok_or("a case")?; let i = l.g.i32(i as u32); l.g.eq(*k, i) }
                };
                hit = l.g.mk(Op::Or, T::B, &[hit, c]);
            }
            // The last way is taken without a question.
            if arms.len() == 1 { hit = l.g.k(T::B, 1); }
            l.either(hit, |l| {
                l.f().scopes.push(HashMap::new());
                for p in ps { if let (Pat::Case(n, bs), V::Case(_, cs)) = (p, v) { let i = cases.as_ref().unwrap().iter().position(|c| c.0 == n.as_ref()).unwrap(); for (k, (_, b)) in bs.iter().enumerate() { l.name(b, cs[i][k].clone(), true, None)?; } } }
                l.block(body)?;
                l.f().scopes.pop();
                Ok(V::Unit)
            }, |l| { go(l, v, t, cases, &arms[1..])?; Ok(V::Unit) })?;
            Ok(())
        }
        go(self, &v, &t, &cases, arms)
    }

    /// Every variable becomes a parameter of the head of a loop; what no pass changes is dropped when the graph is
    /// built anew.
    fn head(&mut self) -> R<(B, Vec<N>)> {
        let from = self.cur()?;
        let h = self.g.block();
        let mut args = vec![vec![]];
        fn all(l: &mut Low, h: B, v: V, args: &mut Vec<N>) -> V {
            macro_rules! p { ($n:expr) => {{ let n = $n; if l.g.c(n).is_some() && false { n } else { let q = l.g.param(h, l.g.ty(n)); args.push(n); q } }}; }
            match v {
                V::S(n) => V::S(p!(n)),
                V::Rec(x) => V::Rec(x.into_iter().map(|v| all(l, h, v, args)).collect()),
                V::Slice(q, n, t) => V::Slice(Ptr { a: p!(q.a), ..q }, p!(n), t),
                V::Arr(q, n, t) => V::Arr(q, n, t),
                V::Case(n, c) => V::Case(p!(n), c.into_iter().map(|x| x.into_iter().map(|v| all(l, h, v, args)).collect()).collect()),
                V::Ref(Pl::Mem(q, t)) => V::Ref(Pl::Mem(Ptr { a: p!(q.a), ..q }, t)),
                v => v,
            }
        }
        for k in 0..self.slots.len() { let v = std::mem::replace(&mut self.slots[k], V::Unit); self.slots[k] = all(self, h, v, &mut args[0]); }
        let a = args.pop().unwrap();
        self.g.b[from].t = Term::Jump(Edge { to: h, a: a.clone() });
        self.cur = Some(h);
        Ok((h, a))
    }
    fn back(&mut self, h: B, depth: usize) -> R<()> {
        let Some(b) = self.cur else { return Ok(()) };
        self.slots.truncate(depth);
        let mut args = vec![];
        fn all(v: &V, args: &mut Vec<N>) {
            match v {
                V::S(n) => args.push(*n),
                V::Rec(x) => x.iter().for_each(|v| all(v, args)),
                V::Slice(q, n, _) => { args.push(q.a); args.push(*n); }
                V::Case(n, c) => { args.push(*n); c.iter().flatten().for_each(|v| all(v, args)); }
                V::Ref(Pl::Mem(q, _)) => args.push(q.a),
                _ => {}
            }
        }
        for v in &self.slots { all(v, &mut args); }
        if args.len() != self.g.b[h].p.len() || args.iter().zip(&self.g.b[h].p).any(|(a, p)| self.g.ty(*a) != self.g.ty(*p)) { return Err(un("a variable that changes its form in a loop")); }
        self.g.b[b].t = Term::Jump(Edge { to: h, a: args });
        self.cur = None;
        Ok(())
    }

    fn pass(&mut self, l: &Loop) -> R<()> {
        let us: Ty = Arc::new(Tk::N("usize".into(), vec![], None, None));
        let outer = self.slots.len();
        // How many passes at most, where the loop says it and has an answer.
        let most = match l.cl.iter().find(|c| &*c.0 == "bounded") { Some(b) if l.e.is_some() => { if name_of(&self.ty(&b.1.ty)) == "deadline" { return Err(un("a loop bounded by a moment")); } let v = self.as_ty(&b.1, &us)?; Some(self.num(v)?) } _ => None };
        let mut over = None;
        if &*l.kind == "for" {
            let src = l.src.as_ref().ok_or("a loop without a source")?;
            match &src.k {
                K::Rng(op, lo, hi) => {
                    let t = l.each.as_ref().map(|t| self.sub(t)).filter(|t| self.t(t).is_some()).unwrap_or_else(|| us.clone());
                    let (a, b) = (self.as_ty(lo, &t)?, self.as_ty(hi, &t)?);
                    let (a, b) = (self.num(a)?, self.num(b)?);
                    over = Some((a, b, &**op == "..<", self.signed(&t), None));
                }
                _ => { let v = self.expr(src)?; let v = self.held(v)?; let (p, n, t) = match v { V::Slice(p, n, t) => (p, n, t), V::Arr(p, n, t) => (p, self.g.i64(n), t), _ => return Err(un("a loop over this value")) }; let z = self.g.i64(0); over = Some((z, n, true, false, Some((p, t)))); }
            }
            if l.down { return Err(un("a loop downwards")); }
        }
        // What counts stands in variables like the others.
        let count = over.as_ref().map(|o| { self.slots.push(V::S(o.0)); self.slots.len() - 1 });
        let left = most.map(|m| { self.slots.push(V::S(m)); self.slots.len() - 1 });
        let depth = self.slots.len();
        let get = |l: &Low, k: usize| if let V::S(n) = l.slots[k] { n } else { unreachable!() };
        let mut out = Join { depth: outer, ways: vec![] };
        let mut dry = Join { depth: outer, ways: vec![] };
        // A counted loop asks once whether it runs at all and then at the end of each pass, so its counter is a pass that
        // exists: below the end, and at most the last one of `..=`.
        if let Some((a, b, below, s, _)) = &over {
            let c = if *below { self.g.lt(*s, *a, *b) } else { let c = self.g.lt(*s, *b, *a); self.g.not(c) };
            self.fork(c, &mut out)?;
            if self.cur.is_none() { self.seal(out)?; return Ok(()); }
        }
        let (h, _) = self.head()?;
        let go_on = if let Some((a, b, below, s, _)) = &over {
            let i = get(self, count.unwrap());
            if !s { let r = (self.g.rng[*a as usize].0, self.g.rng[*b as usize].1.saturating_sub(*below as u64)); if r.0 <= r.1 { self.g.rng[i as usize] = r; } }
            None
        } else if let Some(c) = &l.c { Some(self.word(c)?) } else { None };
        if let Some(c) = go_on { self.fork(c, &mut out)?; }
        if let Some(k) = left { let n = get(self, k); let z = self.g.i64(0); let c = self.g.eq(n, z); let c = self.g.not(c); self.fork(c, &mut dry)?; let one = self.g.i64(1); let m = self.g.mk(Op::Sub(X::U), T::I64, &[n, one]); self.slots[k] = V::S(m); }
        self.f().loops.push(Lp { label: l.label.as_ref().map(|x| x.to_string()), next: Join { depth, ways: vec![] }, out });
        self.f().scopes.push(HashMap::new());
        if let (Some(b), Some(k)) = (&l.v, count) {
            let i = get(self, k);
            let v = match &over.as_ref().unwrap().4 { Some((p, t)) => { let q = self.index(*p, i, t)?; if matches!(l.each.as_deref(), Some(Tk::R(..))) { if let Tk::A(..) = &*plain(t) { self.load(q, t)? } else { V::Ref(Pl::Mem(q, t.clone())) } } else { self.load(q, t)? } } None => V::S(i) };
            self.name(b, v, true, None)?;
        }
        if let (Some(n), Some(k)) = (&l.n, count) { let i = get(self, k); self.bind(n, V::S(i)); }
        self.block(&l.b)?;
        self.f().scopes.pop();
        let mut x = self.f().loops.pop().unwrap();
        self.go(&mut x.next, V::Unit);
        self.seal(x.next)?;
        if self.cur.is_some() {
            if let (Some(k), Some((_, b, below, s, _))) = (count, &over) {
                let i = get(self, k);
                let one = self.g.k(self.g.ty(i), 1);
                let j = self.g.addx(if *s { X::S } else { X::U }, i, one);
                let c = if *below { self.g.lt(*s, j, *b) } else { let e = self.g.eq(i, *b); self.g.not(e) };
                self.fork(c, &mut x.out)?;
                self.slots[k] = V::S(j);
            }
            if self.cur.is_some() { self.back(h, depth)?; }
        }
        if let (Some(e), Some(_)) = (&l.e, left) {
            self.seal(dry)?;
            if self.cur.is_some() { self.block(e)?; self.go(&mut x.out, V::Unit); }
        }
        self.seal(x.out)?;
        Ok(())
    }
    /// Goes on where `c` holds; the other way joins `j`.
    fn fork(&mut self, c: N, j: &mut Join) -> R<()> {
        match self.g.c(c) {
            Some(0) => { self.go(j, V::Unit); Ok(()) }
            Some(_) => Ok(()),
            None => {
                let from = self.cur()?;
                let b = self.g.block();
                self.g.b[from].t = Term::Br(c, Edge { to: b, a: vec![] }, Edge { to: usize::MAX, a: vec![] });
                j.ways.push((from, 1, self.slots[..j.depth].to_vec(), V::Unit));
                self.cur = Some(b);
                Ok(())
            }
        }
    }
}
