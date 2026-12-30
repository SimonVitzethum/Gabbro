//! Calls: a function of the program is followed into its body, one of the language becomes what the machine does.
use super::*;
use back::gir::{At, Obj, Sr};

impl<'a> Low<'a> {
    fn un1(&mut self, op: Op, a: N) -> N { let t = self.g.ty(a); self.g.mk(op, t, &[a]) }

    pub fn call(&mut self, c: &Call, e: &Ex) -> R<V> {
        let ty = self.ty(&e.ty);
        let mut f = &c.f;
        while let K::Gen(x, _) = &f.k { f = x; }
        if let K::Dot(n) = &f.k { return self.case(n, &c.a, &ty); }
        // A function that is a value of this place.
        if let K::Id(n) = &f.k {
            if let Some(s) = self.find(n) { if let V::Fun(d, env, b) = self.slots[s].clone() { let vs = c.a.iter().map(|a| self.expr(&a.1)).collect::<R<Vec<_>>>()?; return self.enter(d, b, vs, env); } }
            if c.fun.is_none_or(|d| self.p.d(d).body.is_none()) {
                if let Some(x) = self.fr.last().unwrap().bind.get(&**n).cloned() { if let Some(d) = self.function(&show(&plain(&x))) { let vs = c.a.iter().map(|a| self.expr(&a.1)).collect::<R<Vec<_>>>()?; return self.enter(d, Bind::new(), vs, vec![]); } }
            }
        }
        let Some(d) = c.fun else {
            // A record is made of its fields.
            let fs = self.fields(&ty).ok_or_else(|| un("a call of this form"))?;
            let mut o = vec![];
            for (k, (n, t, _)) in fs.iter().enumerate() {
                let a = c.a.iter().find(|a| a.0.as_deref() == Some(n)).or_else(|| c.a.get(k).filter(|a| a.0.is_none())).ok_or_else(|| un(format!("the field {n} without a value")))?;
                let v = self.as_ty(&a.1, t)?;
                o.push(if matches!(&*plain(t), Tk::R(..)) { v } else { self.held(v)? });
            }
            return Ok(V::Rec(o));
        };
        let (owner, name) = { let (o, n) = self.p.d(d).known(); (if o.is_empty() { self.p.m(self.p.d(d).m).name.rsplit('.').next().unwrap_or("").to_string() } else { o.to_string() }, n.to_string()) };
        let bind: Bind = c.b.iter().map(|(k, v)| (k.to_string(), self.sub(v))).collect();
        if let Some(v) = self.machine(&owner, &name, c, &ty, &bind)? { return Ok(v); }
        let Some((ps, ..)) = self.p.d(d).sig.clone() else { return Err(un(format!("the call of {owner}.{name}"))) };
        if self.p.d(d).body.is_none() { return Err(un(format!("the call of {owner}.{name}"))); }
        let mut free = c.a.iter().filter(|a| a.0.is_none()).map(|a| &a.1);
        let named = c.a.len() - c.a.iter().filter(|a| a.0.is_none()).count();
        let mut vs = vec![];
        for (k, (n, pt)) in ps.iter().enumerate() {
            let pt = subst(self.p, pt, &bind);
            let recv = c.recv.as_ref().filter(|_| k == 0 && c.a.len() + 1 == ps.len());
            let by = matches!(&*plain(&pt), Tk::R(..));
            let v = if let Some(r) = recv {
                if by && !matches!(&*plain(&self.ty(&r.ty)), Tk::R(..)) { self.borrow(r)? } else { self.as_ty(r, &pt)? }
            } else {
                let a = c.a.iter().find(|a| a.0.as_deref() == Some(&**n)).map(|a| &a.1).or_else(|| free.next()).ok_or_else(|| un(format!("the argument {n}")))?;
                self.as_ty(a, &pt)?
            };
            vs.push(if by { v } else { let v = self.held(v)?; self.own(v, false)? });
        }
        let _ = named;
        self.enter(d, bind, vs, vec![])
    }

    fn enter(&mut self, d: usize, bind: Bind, vs: Vec<V>, env: Vec<(String, V)>) -> R<V> {
        if self.calls.contains(&d) { return Err(un(format!("the recursion of {}", self.p.d(d).name))); }
        let Some((ps, ..)) = self.p.d(d).sig.clone() else { return Err(un("a function without a head")) };
        let body = self.p.d(d).body.clone().ok_or_else(|| un(format!("the call of {}", self.p.d(d).name)))?;
        let depth = self.slots.len();
        self.push_frame(d, bind);
        for (n, v) in env { self.bind(&n, v); }
        for ((n, _), v) in ps.iter().zip(vs) { self.bind(n, v); }
        self.calls.push(d);
        self.block(&body)?;
        self.leave(V::Unit, false)?;
        self.calls.pop();
        let mut j = self.fr.pop().unwrap().ret;
        j.depth = depth;
        for w in &mut j.ways { w.2.truncate(depth); }
        // A way that fails gives something of the form of the others.
        let form = j.ways.iter().find_map(|w| if let V::Rec(x) = &w.3 { if let V::S(f) = x[0] { if self.g.c(f) == Some(0) { return Some(x[1].clone()); } } None } else { None });
        if let Some(m) = form {
            for k in 0..j.ways.len() { let V::Rec(x) = &j.ways[k].3 else { unreachable!() }; let V::S(f) = x[0] else { unreachable!() }; if self.g.c(f) == Some(1) { let z = self.like(&m); j.ways[k].3 = V::Rec(vec![V::S(f), z]); } }
        }
        let v = self.seal(j)?;
        if self.cur.is_none() { return Ok(V::Unit); }
        let V::Rec(mut x) = v else { unreachable!() };
        let v = x.pop().unwrap();
        if let V::S(f) = x[0] { if self.g.c(f) != Some(0) { self.failed(f); } }
        Ok(v)
    }
    fn like(&mut self, v: &V) -> V {
        let z = |l: &mut Low, n: N| { let t = l.g.ty(n); l.g.k(t, 0) };
        match v {
            V::S(n) => V::S(z(self, *n)),
            V::Rec(x) => V::Rec(x.iter().map(|v| self.like(v)).collect()),
            V::Slice(p, n, t) => { let n = z(self, *n); V::Slice(*p, n, t.clone()) }
            V::Case(n, c) => { let n = z(self, *n); V::Case(n, c.iter().map(|x| x.iter().map(|v| self.like(v)).collect()).collect()) }
            v => v.clone(),
        }
    }

    fn mode(c: &Call) -> Rnd {
        for (_, a) in &c.a { if let K::Dot(n) | K::Id(n) = &a.k { match &**n { "up" => return Rnd::Up, "down" => return Rnd::Down, "toward_zero" | "zero" => return Rnd::Zero, _ => {} } } }
        Rnd::Near
    }
    fn dot<'e>(c: &'e Call, k: usize) -> &'e str { match c.a.get(k).map(|a| &a.1.k) { Some(K::Dot(n)) => n, _ => "" } }

    /// The receiver and the arguments, all of the type of the first that has one.
    fn nums(&mut self, c: &Call, n: usize) -> R<(Vec<N>, Ty)> {
        let es: Vec<&Ex> = c.recv.iter().chain(c.a.iter().map(|a| &a.1)).take(n).collect();
        if es.len() < n { return Err(un("too few arguments")); }
        let first = es.iter().find(|e| !literal(e)).unwrap_or(&es[0]);
        let t = bare(&behind(&self.ty(&first.ty)));
        let v = es.iter().map(|e| { let v = self.as_ty(e, &t)?; self.num(v) }).collect::<R<Vec<_>>>()?;
        Ok((v, t))
    }

    fn machine(&mut self, owner: &str, name: &str, c: &Call, ty: &Ty, bind: &Bind) -> R<Option<V>> {
        let us: Ty = Arc::new(Tk::N("usize".into(), vec![], None, None));
        let sub = owner == "subgroup_id";
        let group = owner == "group_id" || sub;
        Ok(Some(match (owner, name) {
            ("group_id", "barrier") => { self.eff(Op::Meet { warp: false }, T::None, &[])?; V::Unit }
            ("subgroup_id", "barrier") => { self.eff(Op::Meet { warp: true }, T::None, &[])?; V::Unit }
            ("group_id" | "subgroup_id", "memory") => {
                let el = bind.get("T").cloned().ok_or("the type of the memory of a group")?;
                let n = bind.get("N").and_then(|t| const_of(self.p, &show(t))).ok_or("the size of the memory of a group")? as u64;
                let (s, a) = self.size(&el)?;
                let warps = if sub { (self.g.group.iter().product::<u32>() as u64).div_ceil(32) } else { 1 };
                let p = self.shared((s * n * warps) as u32, a as u32);
                let p = if sub && warps > 1 { let w = self.lane(2, "index")?; let k = self.g.i64(s * n); let o = self.g.mulx(X::U, w, k); Ptr { a: self.g.addx(X::U, p.a, o), ..p } } else { p };
                V::Arr(p, n, plain(&el))
            }
            ("group_id", "copy_start") => {
                let mut two = vec![];
                for k in 0..2 { let v = self.expr(&c.a[k].1)?; two.push(match self.held(v)? { V::Slice(p, n, t) => (p, n, t), V::Arr(p, n, t) => (p, self.g.i64(n), t), _ => return Err(un("a copy of this value")) }); }
                let (from, n, el) = two[0].clone();
                let to = two[1].0;
                let i = self.lane(1, "lane")?;
                let step = self.lane(1, "present")?;
                self.stride(i, n, step, |l, i| { let p = l.index(from, i, &el)?; let v = l.load(p, &el)?; let q = l.index(to, i, &el)?; l.store(q, &el, &v) })?;
                V::Unit
            }
            ("copying", "wait") => { self.eff(Op::Meet { warp: false }, T::None, &[])?; V::Unit }
            (_, "add" | "multiply" | "min" | "max" | "any" | "all" | "and" | "or" | "xor" | "add_approx") if group => {
                let el = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
                let v = self.as_ty(&c.a[0].1, &el)?;
                let v = self.num(v)?;
                V::S(self.all(v, &el, name, sub, false)?.1)
            }
            (_, "scan_add" | "scan_min" | "scan_max") if group || owner == "grid_id" => {
                let el = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
                let v = self.as_ty(&c.a[0].1, &el)?;
                let v = self.num(v)?;
                let how = &name[5..];
                let incl = c.a.iter().any(|a| matches!(&a.1.k, K::Dot(n) if n.contains("incl")));
                let (mut before, sum) = self.all(v, &el, how, sub, true)?;
                if owner == "grid_id" {
                    let t = self.g.ty(v);
                    let run = self.object(Sp::Global, 8, 8, self.neutral(t, &el, how)?.to_le_bytes().to_vec());
                    let far = self.shared(8, 8);
                    let el2 = el.clone();
                    self.in_turn(|l, last| {
                        let old = l.load_word(run, 0, t)?;
                        let new = l.join(how, old, sum, &el2)?;
                        let none = l.neutral(t, &el2, how)?;
                        let none = l.g.k(t, none);
                        let new = l.g.sel(last, none, new);
                        l.eff(Op::Store { sp: Sp::Global, r: run.r }, T::None, &[run.a, new])?;
                        l.eff(Op::Store { sp: Sp::Shared, r: far.r }, T::None, &[far.a, old])?;
                        Ok(())
                    })?;
                    self.eff(Op::Meet { warp: false }, T::None, &[])?;
                    let old = self.load_word(far, 0, t)?;
                    before = self.join(how, old, before, &el)?;
                }
                V::S(if incl { self.join(how, before, v, &el)? } else { before })
            }
            ("subgroup_id", "broadcast" | "shuffle" | "rotate") => {
                let el = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
                let v = self.as_ty(&c.a[0].1, &el)?;
                let v = self.num(v)?;
                let k = self.as_ty(&c.a[1].1, &us)?;
                let k = self.num(k)?;
                let mut k = self.g.trunc(k, T::I32);
                if name == "rotate" { let own = self.lane(0, "lane")?; let own = self.g.trunc(own, T::I32); let n = self.lane(2, "present")?; let n = self.g.trunc(n, T::I32); let s = self.g.addx(X::U, own, k); k = self.g.mk(Op::Rem { s: false }, T::I32, &[s, n]); }
                V::S(self.shuffle(v, k)?)
            }
            ("group_id", "broadcast") => {
                let el = bind.get("T").cloned().unwrap_or_else(|| ty.clone());
                let v = self.as_ty(&c.a[0].1, &el)?;
                let k = self.as_ty(&c.a[1].1, &us)?;
                let k = self.num(k)?;
                let own = self.lane(1, "lane")?;
                let p = self.shared(8, 8);
                let here = self.g.eq(own, k);
                self.either(here, |l| { l.store(p, &el, &v)?; Ok(V::Unit) }, |_| Ok(V::Unit))?;
                self.eff(Op::Meet { warp: false }, T::None, &[])?;
                let r = self.load(p, &el)?;
                self.eff(Op::Meet { warp: false }, T::None, &[])?;
                r
            }
            ("subgroup_id", "ballot") => { let v = self.word(&c.a[0].1)?; let w = self.eff(Op::Ballot, T::I32, &[v])?; let z = self.g.i32(0); V::Rec(vec![V::S(w), V::S(z), V::S(z), V::S(z)]) }
            ("subgroup_id", "same") => {
                let v = self.word(&c.a[0].1)?;
                let z = self.g.i32(0);
                let w = self.shuffle(v, z)?;
                let e = if self.g.ty(v).float() { self.g.mk(Op::Feq, T::B, &[v, w]) } else { self.g.eq(v, w) };
                let not = self.g.not(e);
                let any = self.eff(Op::Ballot, T::I32, &[not])?;
                V::S(self.g.eq(any, z))
            }
            ("group_id", "rank_by") => {
                let v = self.expr(&c.a[0].1)?;
                let v = self.num(v)?;
                let v = self.g.zext(v, T::I64);
                let n = self.rank(v, c)?;
                let n = self.g.zext(n, T::I64);
                V::Rec(vec![V::S(n), V::S(v)])
            }
            ("atomic", _) => return self.atomic(name, c, ty).map(Some),
            ("appender", "reserve") => {
                let (r, a) = if let Some(r) = &c.recv { (r, &c.a[0].1) } else { (&c.a[0].1, &c.a[1].1) };
                let V::Cell(p, t) = self.expr(r)? else { return Err(un("this appender")) };
                let el = targs(&t).first().cloned().ok_or("the type of an appender")?;
                let n = self.as_ty(a, &us)?;
                let n = self.num(n)?;
                let len = self.at(p, 16);
                let old = self.eff(Op::Atom { sp: p.sp, op: At::Add }, T::I64, &[len.a, n])?;
                self.g.tighten(old, (0, 1 << 62));
                let still = Ptr { r: self.region("", true), ..p };
                let cap = self.load_word(still, 24, T::I64)?;
                let end = self.g.add(old, n);
                let over = self.g.lt(false, cap, end);
                self.either(over, |l| { let z = l.g.i64(0); let m = l.g.sub(z, n); l.eff(Op::Atom { sp: p.sp, op: At::Add }, T::None, &[len.a, m])?; Ok(V::Unit) }, |_| Ok(V::Unit))?;
                self.failed(over);
                let buf = self.load_word(still, 0, T::I64)?;
                let to = Ptr { r: self.region("", false), a: buf, ..p };
                V::Slice(self.index(to, old, &el)?, n, plain(&el))
            }
            ("appender", "reserve_in_order") => {
                let (r, a) = if let Some(r) = &c.recv { (r, &c.a[0].1) } else { (&c.a[0].1, &c.a[1].1) };
                let V::Cell(p, t) = self.expr(r)? else { return Err(un("this appender")) };
                let el = targs(&t).first().cloned().ok_or("the type of an appender")?;
                let n = self.as_ty(a, &us)?;
                let n = self.num(n)?;
                self.reserve(p, &el, n)?
            }
            ("slice", "place") => {
                let r = c.recv.as_ref().ok_or("a place in what")?;
                let v = self.expr(r)?;
                let V::Slice(p, len, el) = self.held(v)? else { return Err(un("a place in this value")) };
                let V::Cell(q, _) = self.expr(&c.a[0].1)? else { return Err(un("these offsets")) };
                let b = self.as_ty(&c.a[1].1, &us)?;
                let b = self.num(b)?;
                let still = Ptr { r: self.region("", true), ..q };
                let buf = self.load_word(still, 0, T::I64)?;
                let word: Ty = Arc::new(Tk::N("u32".into(), vec![], None, None));
                let base = self.index(Ptr { a: buf, ..still }, b, &word)?;
                let base = self.load_word(base, 0, T::I32)?;
                let k = self.expr(&c.a[2].1)?;
                let V::Rec(k) = self.held(k)? else { return Err(un("this rank")) };
                let k = self.num(k[0].clone())?;
                let base = self.g.zext(base, T::I64);
                let i = self.g.addx(X::U, base, k);
                let ok = self.g.lt(false, i, len);
                let bad = self.g.not(ok);
                self.failed(bad);
                V::Ref(Pl::Mem(self.index(p, i, &el)?, el))
            }
            ("matrix", "rows" | "columns" | "inner") => { let v = std::env::var("SHAPE").ok().and_then(|x| x.parse().ok()).unwrap_or(16); V::S(self.g.i64(v)) }
            ("matrix", "load_or") => {
                let v = self.expr(&c.a[0].1)?;
                let V::View { p, ext, step, el } = self.held(v)? else { return Err(un("a tile of this value")) };
                let (rows, cols) = self.tile_dims(ty).ok_or("the shape of a tile")?;
                let out = self.tile_room(ty)?;
                let V::Arr(q, ..) = out else { unreachable!() };
                let none = self.as_ty(&c.a[1].1, &el)?;
                self.cells(rows, cols, |l, i, j, k| {
                    let (a, b) = (l.g.lt(false, i, ext[0]), l.g.lt(false, j, ext[1]));
                    let ok = l.g.mk(Op::And, T::B, &[a, b]);
                    let v = l.either(ok, |l| { let o = l.g.mulx(X::U, i, step[0]); let o2 = l.g.mulx(X::U, j, step[1]); let o = l.g.addx(X::U, o, o2); let a = l.index(p, o, &el)?; l.load(a, &el) }, |_| Ok(none.clone()))?;
                    let q = l.index(q, k, &el)?;
                    l.store(q, &el, &v)
                })?;
                out
            }
            ("matrix", "store") => {
                let v = self.expr(&c.a[0].1)?;
                let V::View { p, ext, step, el } = self.held(v)? else { return Err(un("a tile of this value")) };
                let t = self.ty(&c.a[1].1.ty);
                let (rows, cols) = self.tile_dims(&t).ok_or("the shape of a tile")?;
                let v = self.expr(&c.a[1].1)?;
                let V::Arr(q, ..) = self.held(v)? else { return Err(un("this tile")) };
                self.cells(rows, cols, |l, i, j, k| {
                    let (a, b) = (l.g.lt(false, i, ext[0]), l.g.lt(false, j, ext[1]));
                    let ok = l.g.mk(Op::And, T::B, &[a, b]);
                    l.either(ok, |l| { let q = l.index(q, k, &el)?; let v = l.load(q, &el)?; let o = l.g.mulx(X::U, i, step[0]); let o2 = l.g.mulx(X::U, j, step[1]); let o = l.g.addx(X::U, o, o2); let a = l.index(p, o, &el)?; l.store(a, &el, &v)?; Ok(V::Unit) }, |_| Ok(V::Unit))?;
                    Ok(())
                })?;
                V::Unit
            }
            ("matrix", "multiply_add" | "multiply_add_approx") => {
                let mut x = vec![];
                for k in 0..3 { let t = self.ty(&c.a[k].1.ty); let d = self.tile_dims(&t).ok_or("the shape of a tile")?; let v = self.expr(&c.a[k].1)?; let V::Arr(p, _, el) = self.held(v)? else { return Err(un("this tile")) }; x.push((p, el, d)); }
                let [(a, ea, da), (b, eb, db), (t, et, _)] = [x[0].clone(), x[1].clone(), x[2].clone()];
                let to = self.t(&et).ok_or("the numbers of a tile")?;
                if !to.float() { return Err(un("a product of tiles of integers")); }
                let approx = name.ends_with("approx");
                let inner = self.g.i64(da.1);
                self.cells(da.0, db.1, |l, i, j, k| {
                    let q = l.index(t, k, &et)?;
                    let s = l.load(q, &et)?;
                    let slot = l.slots.len();
                    l.slots.push(s);
                    let w = l.g.i64(da.1); let w2 = l.g.i64(db.1);
                    let row = l.g.mulx(X::U, i, w);
                    l.sum_up(inner, slot, |l, m| {
                        let o = l.g.addx(X::U, row, m);
                        let p = l.index(a, o, &ea)?;
                        let x = l.load(p, &ea)?;
                        let o = l.g.mulx(X::U, m, w2);
                        let o = l.g.addx(X::U, o, j);
                        let p = l.index(b, o, &eb)?;
                        let y = l.load(p, &eb)?;
                        let (x, y) = (l.num(x)?, l.num(y)?);
                        let (x, y) = (l.convert(x, true, &et, Rnd::Near)?, l.convert(y, true, &et, Rnd::Near)?);
                        let s = l.num(l.slots[slot].clone())?;
                        let r = if approx { l.g.mk(Op::Fma(Rnd::Near), to, &[x, y, s]) } else { let m = l.g.mk(Op::Fmul(Rnd::Near), to, &[x, y]); l.g.mk(Op::Fadd(Rnd::Near), to, &[s, m]) };
                        l.slots[slot] = V::S(r);
                        Ok(())
                    })?;
                    let s = l.slots[slot].clone();
                    l.store(q, &et, &s)
                })?;
                V::Unit
            }
            _ => return self.plain_op(name, c, ty),
        }))
    }

    fn plain_op(&mut self, name: &str, c: &Call, ty: &Ty) -> R<Option<V>> {
        let r = Self::mode(c);
        let float = |l: &Low| l.t(ty).is_some_and(|t| t.float());
        Ok(Some(V::S(match name {
            "select" => {
                let q = self.word(&c.a[0].1)?;
                let (a, b) = (self.as_ty(&c.a[1].1, ty)?, self.as_ty(&c.a[2].1, ty)?);
                if let (V::S(a), V::S(b)) = (&a, &b) { self.g.sel(q, *a, *b) } else { return self.either(q, |_| Ok(a), |_| Ok(b)).map(Some); }
            }
            // The same bits as another type of one word.
            "bits_as" => {
                let (v, _) = self.nums(c, 1)?;
                match self.t(ty) { Some(t) if t.bits() == self.g.ty(v[0]).bits() && t.bits() > 8 => self.g.bits(v[0], t), _ => return Err(un("the bits of this type")) }
            }
            "fma" => { let (v, _) = self.nums(c, 3)?; let t = self.g.ty(v[0]); if t == T::F16 { return Err(un("a fused product in half precision")); } self.g.mk(Op::Fma(r), t, &v) }
            "sqrt" if float(self) => { let (v, _) = self.nums(c, 1)?; self.un1(Op::Fsqrt(r), v[0]) }
            "add" | "sub" | "mul" | "div" if float(self) => {
                let (v, _) = self.nums(c, 2)?;
                let y = if name == "sub" { self.un1(Op::Fneg, v[1]) } else { v[1] };
                let t = self.g.ty(v[0]);
                self.g.mk(match name { "mul" => Op::Fmul(r), "div" => Op::Fdiv(r), _ => Op::Fadd(r) }, t, &[v[0], y])
            }
            "min" | "max" => {
                let (v, t) = self.nums(c, 2)?;
                let m = self.g.ty(v[0]);
                let s = self.signed(&t);
                self.g.mk(match (name, m.float()) { ("min", true) => Op::Fmin, (_, true) => Op::Fmax, ("min", _) => Op::Min { s }, _ => Op::Max { s } }, m, &v)
            }
            "abs" => {
                let (v, _) = self.nums(c, 1)?;
                let m = self.g.ty(v[0]);
                if m.float() { self.un1(Op::Fabs, v[0]) } else { let z = self.g.k(m, 0); let n = self.g.lt(true, v[0], z); let y = self.g.sub(z, v[0]); let x = self.g.sel(n, y, v[0]); if let Some(t) = self.t(ty) { if t != m { return Err(un("this absolute value")); } } x }
            }
            "round_to" if name_of(ty) == "tile" => {
                let from = self.ty(&c.a[0].1.ty);
                let (rows, cols) = self.tile_dims(ty).ok_or("the shape of a tile")?;
                let v = self.expr(&c.a[0].1)?;
                let V::Arr(p, _, a) = self.held(v)? else { return Err(un("this tile")) };
                let out = self.tile_room(ty)?;
                let V::Arr(q, _, b) = out.clone() else { unreachable!() };
                let _ = from;
                let n = self.g.i64(rows * cols);
                self.count_up(n, |l, k| { let p = l.index(p, k, &a)?; let v = l.load(p, &a)?; let v = l.num(v)?; let v = l.convert(v, true, &b, r)?; let q = l.index(q, k, &b)?; l.store(q, &b, &V::S(v)) })?;
                return Ok(Some(out));
            }
            "round_to" => { let x = c.recv.as_ref().unwrap_or_else(|| &c.a[0].1); let f = self.ty(&x.ty); let v = self.expr(x)?; let v = self.num(v)?; let s = self.signed(&f); self.convert(v, s, ty, r)? }
            "round_to_int" => { let (v, _) = self.nums(c, 1)?; self.un1(Op::Frnd(r), v[0]) }
            "to_integer" => { let (v, _) = self.nums(c, 1)?; let x = self.un1(Op::Frnd(r), v[0]); self.convert(x, true, ty, Rnd::Zero)? }
            "is_nan" => { let (v, _) = self.nums(c, 1)?; let e = self.g.mk(Op::Feq, T::B, &[v[0], v[0]]); self.g.not(e) }
            "copy_sign" => {
                let (v, _) = self.nums(c, 2)?;
                let m = self.g.ty(v[0]);
                let i = T::int_of(m.bits());
                let (a, b) = (self.g.bits(v[0], i), self.g.bits(v[1], i));
                let top = 1u64 << (m.bits() - 1);
                let (k1, k2) = (self.g.k(i, top - 1), self.g.k(i, top));
                let a = self.g.mk(Op::And, i, &[a, k1]);
                let b = self.g.mk(Op::And, i, &[b, k2]);
                let r = self.g.mk(Op::Or, i, &[a, b]);
                self.g.bits(r, m)
            }
            "infinity" | "negative_infinity" | "nan" | "largest" | "smallest_normal" if float(self) => {
                let m = self.t(ty).unwrap();
                let bits: [u64; 3] = match name { "infinity" => [0x7c00, 0x7f80_0000, 0x7ff0 << 48], "negative_infinity" => [0xfc00, 0xff80_0000, 0xfff0 << 48], "nan" => [0x7e00, 0x7fc0_0000, 0x7ff8 << 48], "largest" => [0x7bff, 0x7f7f_ffff, 0x7fef_ffff_ffff_ffff], _ => [0x400, 0x80_0000, 0x10 << 48] };
                self.g.k(m, bits[match m { T::F16 => 0, T::F32 => 1, _ => 2 }])
            }
            "wrap" | "saturate" => {
                let x = c.recv.as_ref().unwrap_or_else(|| &c.a[0].1);
                let f = bare(&behind(&self.ty(&x.ty)));
                let v = self.expr(x)?;
                let v = self.num(v)?;
                let (m, to) = (self.g.ty(v), self.t(ty).ok_or("the type of a number")?);
                let s = self.signed(&f);
                if m.float() { return if name == "wrap" { Err(un("a float that wraps")) } else { self.convert(v, true, ty, Rnd::Zero).map(|n| Some(V::S(n))) }; }
                if name == "wrap" { self.convert(v, s, ty, Rnd::Zero)? } else {
                    let ts = self.signed(ty);
                    let mut v = v;
                    if s { // Below the least value.
                        let lo = if ts && to.bits() < m.bits() { (-(1i64 << (to.bits() - 1))) as u64 } else if ts { 1 << (m.bits() - 1) } else { 0 };
                        let lo = self.g.k(m, lo); v = self.g.mk(Op::Max { s: true }, m, &[v, lo]);
                    }
                    let top = if ts { to.mask() >> 1 } else { to.mask() };
                    let most = if s { m.mask() >> 1 } else { m.mask() };
                    if top < most { let hi = self.g.k(m, top); v = self.g.mk(Op::Min { s }, m, &[v, hi]); }
                    self.convert(v, s, ty, Rnd::Zero)?
                }
            }
            "count_ones" | "ones" => { let (v, _) = self.nums(c, 1)?; let n = self.g.zext(v[0], if self.g.ty(v[0]).bits() < 32 { T::I32 } else { self.g.ty(v[0]) }); let x = self.g.mk(Op::Popc, T::I32, &[n]); self.convert(x, false, ty, Rnd::Zero)? }
            "leading_zeros" | "trailing_zeros" => {
                let (v, _) = self.nums(c, 1)?;
                let x = if name == "trailing_zeros" { self.un1(Op::Brev, v[0]) } else { v[0] };
                let x = self.g.mk(Op::Clz, T::I32, &[x]);
                self.convert(x, false, ty, Rnd::Zero)?
            }
            "reverse_bits" => { let (v, _) = self.nums(c, 1)?; self.un1(Op::Brev, v[0]) }
            // Two shifts that miss each other.
            "rotate_left" | "rotate_right" => {
                let es: Vec<&Ex> = c.recv.iter().chain(c.a.iter().map(|a| &a.1)).collect();
                let v = self.as_ty(es[0], ty)?;
                let v = self.num(v)?;
                let k = self.word(es[1])?;
                let k = if self.g.ty(k).bits() > 32 { self.g.trunc(k, T::I32) } else { self.g.zext(k, T::I32) };
                let m = self.g.ty(v);
                let most = self.g.i32(m.bits() - 1);
                let k = self.g.mk(Op::And, T::I32, &[k, most]);
                let z = self.g.i32(0);
                let back = self.g.sub(z, k);
                let back = self.g.mk(Op::And, T::I32, &[back, most]);
                let (left, right) = if name == "rotate_left" { (k, back) } else { (back, k) };
                let a = self.g.mk(Op::Shl, m, &[v, left]);
                let b = self.g.mk(Op::Shr { s: false }, m, &[v, right]);
                self.g.mk(Op::Or, m, &[a, b])
            }
            _ => return Ok(None),
        })))
    }

    fn atomic(&mut self, name: &str, c: &Call, ty: &Ty) -> R<V> {
        let r = c.recv.as_ref().ok_or("an atomic place")?;
        let Pl::Mem(p, t) = self.place(r)? else { return Err(un("an atomic variable that is only a value")) };
        let m = self.t(&t).ok_or("the type of an atomic")?;
        if m.bits() < 32 { return Err(un("a small atomic")); }
        let ord = c.a.iter().rev().find_map(|a| if let K::Dot(n) = &a.1.k { Some(n.to_string()) } else { None }).unwrap_or_default();
        let (before, after) = match ord.as_str() { "relaxed" | "" => (false, false), "acquire" => (false, true), "release" => (true, false), _ => (true, true) };
        if before { self.eff(Op::Fence { sys: ord.contains("seq") }, T::None, &[])?; }
        let name = match name { "fetch_add" => "add", "fetch_sub" => "sub", "swap" => "exchange", n => n };
        let v = match name {
            "load" => self.eff(Op::ALoad { sp: p.sp }, m, &[p.a])?,
            "store" => { let v = self.as_ty(&c.a[0].1, &t)?; let v = self.num(v)?; self.eff(Op::AStore { sp: p.sp }, T::None, &[p.a, v])? }
            "add" | "sub" | "min" | "max" | "and" | "or" | "xor" | "exchange" => {
                let v = self.as_ty(&c.a[0].1, &t)?;
                let mut v = self.num(v)?;
                let s = self.signed(&t);
                if name == "sub" { v = if m.float() { self.un1(Op::Fneg, v) } else { let z = self.g.k(m, 0); self.g.sub(z, v) }; }
                let op = match name { "add" | "sub" => At::Add, "min" => if s { At::SMin } else { At::Min }, "max" => if s { At::SMax } else { At::Max }, "and" => At::And, "or" => At::Or, "xor" => At::Xor, _ => At::Xchg };
                if m.float() && !matches!(op, At::Add | At::Xchg) { return Err(un("this atomic of floats")); }
                self.eff(Op::Atom { sp: p.sp, op }, m, &[p.a, v])?
            }
            _ => return Err(un(format!("the atomic operation {name}"))),
        };
        if after { self.eff(Op::Fence { sys: ord.contains("seq") }, T::None, &[])?; }
        let _ = ty;
        Ok(if self.g.ty(v) == T::None { V::Unit } else { V::S(v) })
    }

    // ---- what a group does together

    fn object(&mut self, sp: Sp, size: u32, align: u32, init: Vec<u8>) -> Ptr {
        let k = self.g.obj.len();
        let name = format!("gab_{}_{}{k}", self.g.name, if sp == Sp::Shared { "s" } else { "g" });
        self.g.obj.push(Obj { name, sp, size, align: align.max(4), init });
        let r = self.region("", false);
        let a = self.g.mk(Op::Sym(k as u32), T::I64, &[]);
        if sp == Sp::Shared { self.g.tighten(a, (0, 1 << 20)); }
        Ptr { sp, r, a }
    }
    fn shared(&mut self, size: u32, align: u32) -> Ptr { self.object(Sp::Shared, size, align, vec![]) }
    fn shuffle(&mut self, v: N, lane: N) -> R<N> {
        let t = self.g.ty(v);
        match t.bits() {
            64 => {
                let w = self.g.bits(v, T::I64);
                let lo = self.g.trunc(w, T::I32);
                let hi = self.g.shr(w, 32);
                let hi = self.g.trunc(hi, T::I32);
                let (lo, hi) = (self.eff(Op::Shuffle, T::I32, &[lo, lane])?, self.eff(Op::Shuffle, T::I32, &[hi, lane])?);
                let w = self.g.mk(Op::Pack, T::I64, &[lo, hi]);
                Ok(self.g.bits(w, t))
            }
            32 => self.eff(Op::Shuffle, t, &[v, lane]),
            _ => { let i = T::int_of(t.bits()); let w = self.g.bits(v, i); let w = self.g.zext(w, T::I32); let w = self.eff(Op::Shuffle, T::I32, &[w, lane])?; let w = self.g.trunc(w, i); Ok(self.g.bits(w, t)) }
        }
    }
    fn join(&mut self, how: &str, a: N, b: N, t: &Ty) -> R<N> {
        let m = self.g.ty(a);
        let s = self.signed(t);
        let op = match (how, m.float()) {
            ("add" | "add_approx", true) => Op::Fadd(Rnd::Near), ("add" | "add_approx", _) => Op::Add(X::Wraps), ("multiply", true) => Op::Fmul(Rnd::Near), ("multiply", _) => Op::Mul(X::Wraps),
            ("min", true) => Op::Fmin, ("min", _) => Op::Min { s }, ("max", true) => Op::Fmax, ("max", _) => Op::Max { s },
            ("any" | "or", _) => Op::Or, ("all" | "and", _) => Op::And, ("xor", _) => Op::Xor,
            _ => return Err(un(format!("{how} over a group"))),
        };
        Ok(self.g.mk(op, m, &[a, b]))
    }
    fn neutral(&self, m: T, t: &Ty, how: &str) -> R<u64> {
        let s = self.signed(t);
        Ok(match (how, m) {
            ("add" | "add_approx" | "or" | "any" | "xor", _) => 0,
            ("multiply", T::F32) => 1f32.to_bits() as u64, ("multiply", T::F64) => 1f64.to_bits(), ("multiply", T::F16) => 0x3c00, ("multiply", _) => 1,
            ("and" | "all", _) => m.mask(),
            ("min" | "max", T::F16 | T::F32 | T::F64) => { let i: u64 = match m { T::F16 => 0x7c00, T::F32 => 0x7f80_0000, _ => 0x7ff0 << 48 }; if how == "min" { i } else { i | 1 << (m.bits() - 1) } }
            ("min", _) => if s { m.mask() >> 1 } else { m.mask() },
            ("max", _) => if s { 1 << (m.bits() - 1) } else { 0 },
            _ => return Err(un(format!("{how} over a group"))),
        })
    }
    /// What the lanes before this one have together, if `parts` asks for it, and what all have.
    fn all(&mut self, v: N, el: &Ty, how: &str, sub: bool, parts: bool) -> R<(N, N)> {
        let m = self.g.ty(v);
        let none = self.neutral(m, el, how)?;
        let none = self.g.k(m, none);
        let lanes = self.g.group.iter().product::<u32>();
        let present = self.lane(if sub { 2 } else { 1 }, "present")?;
        if m.float() && matches!(how, "add" | "multiply") {
            // The sum of floats has an order: that of the lanes.
            let (s, a) = self.size(el)?;
            let p = self.shared(s as u32 * lanes, a as u32);
            let own = self.lane(1, "lane")?;
            let q = self.index(p, own, el)?;
            self.store(q, el, &V::S(v))?;
            self.eff(Op::Meet { warp: sub }, T::None, &[])?;
            let first = if sub { self.lane(2, "first")? } else { self.g.i64(0) };
            let me = self.lane(if sub { 0 } else { 1 }, "lane")?;
            let slot = self.slots.len();
            self.slots.push(V::Rec(vec![V::S(none), V::S(none)]));
            let el2 = el.clone();
            self.sum_up(present, slot, |l, k| {
                let V::Rec(x) = l.slots[slot].clone() else { unreachable!() };
                let (b, s) = (l.num(x[0].clone())?, l.num(x[1].clone())?);
                let here = l.g.eq(k, me);
                let b = l.g.sel(here, s, b);
                let i = l.g.addx(X::U, first, k);
                let q = l.index(p, i, &el2)?;
                let w = l.load(q, &el2)?;
                let w = l.num(w)?;
                let s = l.join(how, s, w, &el2)?;
                l.slots[slot] = V::Rec(vec![V::S(b), V::S(s)]);
                Ok(())
            })?;
            self.eff(Op::Meet { warp: sub }, T::None, &[])?;
            let V::Rec(x) = self.slots[slot].clone() else { unreachable!() };
            return Ok((self.num(x[0].clone())?, self.num(x[1].clone())?));
        }
        let own = self.g.mk(Op::Sreg(Sr::Lane), T::I32, &[]);
        let mut x = v;
        let mut d = 1;
        if !parts {
            // Two lanes give each other what they have, then two pairs, and so on. A lane that is missing gives nothing,
            // and then only the first one has everything.
            let here = self.lane(2, "present")?;
            let here = self.g.trunc(here, T::I32);
            while d < 32 && d < lanes {
                let k = self.g.i32(d);
                let far = self.g.mk(Op::Xor, T::I32, &[own, k]);
                let y = self.shuffle(x, far)?;
                let there = self.g.lt(false, far, here);
                let y = self.g.sel(there, y, none);
                x = self.join(how, x, y, el)?;
                d *= 2;
            }
            let zero = self.g.i32(0);
            let sum = if self.g.c(here).map_or(true, |n| n != lanes.min(32) as u64) { self.shuffle(x, zero)? } else { x };
            if sub || lanes <= 32 { return Ok((none, sum)); }
            let head = self.g.eq(own, zero);
            return self.warps(sum, none, head, sum, el, how, present);
        }
        while d < 32 && d < lanes {
            let k = self.g.i32(d);
            let far = self.g.sub(own, k);
            let k31 = self.g.i32(31);
            let far = self.g.mk(Op::And, T::I32, &[far, k31]);
            let y = self.shuffle(x, far)?;
            let there = self.g.lt(false, own, k);
            let y = self.g.sel(there, none, y);
            x = self.join(how, y, x, el)?;
            d *= 2;
        }
        let one = self.g.i32(1);
        let far = self.g.sub(own, one);
        let k31 = self.g.i32(31);
        let far = self.g.mk(Op::And, T::I32, &[far, k31]);
        let y = self.shuffle(x, far)?;
        let z = self.g.i32(0);
        let head = self.g.eq(own, z);
        let before = self.g.sel(head, none, y);
        let here = self.lane(2, "present")?;
        let here = self.g.trunc(here, T::I32);
        let last = self.g.sub(here, one);
        let last = self.g.mk(Op::And, T::I32, &[last, k31]);
        let sum = self.shuffle(x, last)?;
        if sub || lanes <= 32 { return Ok((before, sum)); }
        self.warps(sum, none, head, before, el, how, present)
    }

    /// The subgroups before this one, through the memory of the group: `sum` is what each has, `before` what the lanes
    /// of this one before the own have.
    #[allow(clippy::too_many_arguments)]
    fn warps(&mut self, sum: N, none: N, head: N, before: N, el: &Ty, how: &str, present: N) -> R<(N, N)> {
        let lanes = self.g.group.iter().product::<u32>();
        let warps = lanes.div_ceil(32);
        let (s, a) = self.size(el)?;
        let p = self.shared(s as u32 * warps, a as u32);
        let w = self.lane(2, "index")?;
        self.either(head, |l| { let q = l.index(p, w, el)?; l.store(q, el, &V::S(sum))?; Ok(V::Unit) }, |_| Ok(V::Unit))?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let k = self.g.i64(31);
        let n = self.g.addx(X::U, present, k);
        let n = self.g.shr(n, 5);
        let slot = self.slots.len();
        self.slots.push(V::Rec(vec![V::S(none), V::S(none)]));
        let el2 = el.clone();
        self.sum_up(n, slot, |l, k| {
            let V::Rec(x) = l.slots[slot].clone() else { unreachable!() };
            let (b, s) = (l.num(x[0].clone())?, l.num(x[1].clone())?);
            let here = l.g.eq(k, w);
            let b = l.g.sel(here, s, b);
            let q = l.index(p, k, &el2)?;
            let v = l.load(q, &el2)?;
            let v = l.num(v)?;
            let s = l.join(how, s, v, &el2)?;
            l.slots[slot] = V::Rec(vec![V::S(b), V::S(s)]);
            Ok(())
        })?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let V::Rec(y) = self.slots[slot].clone() else { unreachable!() };
        let (b, s) = (self.num(y[0].clone())?, self.num(y[1].clone())?);
        Ok((self.join(how, b, before, el)?, s))
    }

    /// How many lanes before this one have the same number.
    fn rank(&mut self, v: N, c: &Call) -> R<N> {
        let lanes = self.g.group.iter().product::<u32>();
        let warps = lanes.div_ceil(32);
        let n = c.a.get(1).and_then(|a| const_int(self.p, &a.1, &mut vec![])).unwrap_or(0) as u64;
        let w = self.g.trunc(v, T::I32);
        if n == 0 || n * warps as u64 > 8192 { return Err(un("a rank over that many numbers")); }
        let word: Ty = Arc::new(Tk::N("u32".into(), vec![], None, None));
        let p = self.shared(4 * n as u32 * warps, 4);
        let own = self.lane(1, "lane")?;
        let (all, zero) = (self.g.i64(n * warps as u64), self.g.i32(0));
        let step = self.lane(1, "present")?;
        self.stride(own, all, step, |l, i| { let q = l.index(p, i, &word)?; l.store(q, &word, &V::S(zero)) })?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        // The lanes of the subgroup with this number.
        let same = self.eff(Op::Same, T::I32, &[w])?;
        let lt = self.g.mk(Op::Sreg(Sr::LtMask), T::I32, &[]);
        let below = self.g.mk(Op::And, T::I32, &[same, lt]);
        let mine = self.g.mk(Op::Popc, T::I32, &[below]);
        let count = self.g.mk(Op::Popc, T::I32, &[same]);
        let lead = self.g.eq(mine, zero);
        let me = self.lane(2, "index")?;
        let k = self.g.i64(n);
        let o = self.g.mulx(X::U, me, k);
        let o = self.g.addx(X::U, o, v);
        self.either(lead, |l| { let q = l.index(p, o, &word)?; l.store(q, &word, &V::S(count))?; Ok(V::Unit) }, |_| Ok(V::Unit))?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let slot = self.slots.len();
        self.slots.push(V::S(mine));
        self.sum_up(me, slot, |l, i| {
            let o = l.g.mulx(X::U, i, k);
            let o = l.g.addx(X::U, o, v);
            let q = l.index(p, o, &word)?;
            let x = l.load(q, &word)?;
            let x = l.num(x)?;
            let s = l.num(l.slots[slot].clone())?;
            l.slots[slot] = V::S(l.g.addx(X::U, s, x));
            Ok(())
        })?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let r = self.num(self.slots[slot].clone())?;
        self.g.tighten(r, (0, lanes as u64 - 1));
        Ok(r)
    }

    /// Lane 0 of each group runs `f`, the groups one after another in their order.
    fn in_turn(&mut self, f: impl FnOnce(&mut Self, N) -> R<()>) -> R<()> {
        let turn = self.object(Sp::Global, 8, 8, vec![0; 8]);
        let own = self.lane(1, "lane")?;
        let me = self.lane(1, "index")?;
        let threads = self.g.group.iter().product::<u32>() as u64;
        let mut n = self.dims[0];
        for d in self.dims[1..].to_vec() { n = self.g.mulx(X::U, n, d); }
        let k = self.g.i64(threads - 1);
        let n = self.g.addx(X::U, n, k);
        let k = self.g.i64(threads);
        let groups = self.g.mk(Op::Div { s: false }, T::I64, &[n, k]);
        let (zero, one) = (self.g.i64(0), self.g.i64(1));
        let lead = self.g.eq(own, zero);
        self.either(lead, |l| {
            // The counter runs from nothing to the number of groups in each round.
            let from = l.cur()?;
            let (h, o) = (l.g.block(), l.g.block());
            l.g.b[from].t = Term::Jump(Edge { to: h, a: vec![] });
            l.cur = Some(h);
            let c = l.eff(Op::ALoad { sp: Sp::Global }, T::I64, &[turn.a])?;
            let r = l.g.mk(Op::Rem { s: false }, T::I64, &[c, groups]);
            let mine = l.g.eq(r, me);
            l.g.b[h].t = Term::Br(mine, Edge { to: o, a: vec![] }, Edge { to: h, a: vec![] });
            l.cur = Some(o);
            l.eff(Op::Fence { sys: false }, T::None, &[])?;
            let after = l.g.addx(X::U, me, one);
            let last = l.g.eq(after, groups);
            f(l, last)?;
            l.eff(Op::Fence { sys: false }, T::None, &[])?;
            let next = l.g.sel(last, zero, after);
            l.eff(Op::AStore { sp: Sp::Global }, T::None, &[turn.a, next])?;
            Ok(V::Unit)
        }, |_| Ok(V::Unit))?;
        Ok(())
    }

    fn reserve(&mut self, p: Ptr, el: &Ty, n: N) -> R<V> {
        let lanes = self.g.group.iter().product::<u32>();
        let word: Ty = Arc::new(Tk::N("u64".into(), vec![], None, None));
        let (counts, base) = (self.shared(8 * lanes, 8), self.shared(8, 8));
        let own = self.lane(1, "lane")?;
        let q = self.index(counts, own, &word)?;
        self.store(q, &word, &V::S(n))?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let still = Ptr { r: self.region("", true), ..p };
        let cap = self.load_word(still, 24, T::I64)?;
        self.g.tighten(cap, (0, 1 << 48));
        let len = self.at(p, 16);
        let present = self.lane(1, "present")?;
        // Lane by lane, whoever fits takes its places.
        let walk = move |l: &mut Low, from: N, upto: N| -> R<N> {
            let slot = l.slots.len();
            l.slots.push(V::S(from));
            let word: Ty = Arc::new(Tk::N("u64".into(), vec![], None, None));
            l.sum_up(upto, slot, |l, k| {
                let s = l.num(l.slots[slot].clone())?;
                let q = l.index(counts, k, &word)?;
                let x = l.load_word(q, 0, T::I64)?;
                let room = l.g.sub(cap, s);
                let not = l.g.lt(false, room, x);
                let y = l.g.add(s, x);
                l.slots[slot] = V::S(l.g.sel(not, s, y));
                Ok(())
            })?;
            l.num(l.slots[slot].clone())
        };
        self.in_turn(|l, _| {
            let old = l.eff(Op::ALoad { sp: Sp::Global }, T::I64, &[len.a])?;
            l.eff(Op::Store { sp: Sp::Shared, r: base.r }, T::None, &[base.a, old])?;
            let new = walk(l, old, present)?;
            l.eff(Op::AStore { sp: Sp::Global }, T::None, &[len.a, new])?;
            Ok(())
        })?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let from = self.load_word(base, 0, T::I64)?;
        let at = walk(self, from, own)?;
        self.eff(Op::Meet { warp: false }, T::None, &[])?;
        let room = self.g.sub(cap, at);
        let bad = self.g.lt(false, room, n);
        self.failed(bad);
        let buf = self.load_word(still, 0, T::I64)?;
        let to = Ptr { r: self.region("", false), a: buf, ..p };
        Ok(V::Slice(self.index(to, at, el)?, n, plain(el)))
    }

    /// `f` for `i`, `i + step`, … below `hi`.
    fn stride(&mut self, i: N, hi: N, step: N, f: impl FnOnce(&mut Self, N) -> R<()>) -> R<()> {
        let from = self.cur()?;
        let (h, b, o) = (self.g.block(), self.g.block(), self.g.block());
        let p = self.g.param(h, T::I64);
        self.g.rng[p as usize] = (0, self.g.rng[hi as usize].1.saturating_add(self.g.rng[step as usize].1).max(self.g.rng[i as usize].1));
        self.g.b[from].t = Term::Jump(Edge { to: h, a: vec![i] });
        let c = self.g.lt(false, p, hi);
        self.g.b[h].t = Term::Br(c, Edge { to: b, a: vec![] }, Edge { to: o, a: vec![] });
        self.cur = Some(b);
        f(self, p)?;
        let j = self.g.addx(X::U, p, step);
        let b = self.cur()?;
        self.g.b[b].t = Term::Jump(Edge { to: h, a: vec![j] });
        self.cur = Some(o);
        Ok(())
    }
    /// A loop that changes only the variable `slot`.
    fn sum_up(&mut self, hi: N, slot: usize, f: impl FnOnce(&mut Self, N) -> R<()>) -> R<()> {
        fn nums(v: &V, o: &mut Vec<N>) { match v { V::S(n) => o.push(*n), V::Rec(x) => x.iter().for_each(|v| nums(v, o)), _ => {} } }
        fn put(v: &mut V, n: &mut impl Iterator<Item = N>) { match v { V::S(x) => *x = n.next().unwrap(), V::Rec(x) => x.iter_mut().for_each(|v| put(v, n)), _ => {} } }
        let from = self.cur()?;
        let (h, b, o) = (self.g.block(), self.g.block(), self.g.block());
        let i = self.g.param(h, T::I64);
        self.g.rng[i as usize] = (0, self.g.rng[hi as usize].1);
        let mut args = vec![self.g.i64(0)];
        nums(&self.slots[slot], &mut args);
        let ps: Vec<N> = args[1..].iter().map(|n| { let t = self.g.ty(*n); self.g.param(h, t) }).collect();
        self.g.b[from].t = Term::Jump(Edge { to: h, a: args });
        let mut v = self.slots[slot].clone();
        put(&mut v, &mut ps.iter().copied());
        self.slots[slot] = v.clone();
        let c = self.g.lt(false, i, hi);
        self.g.b[h].t = Term::Br(c, Edge { to: b, a: vec![] }, Edge { to: o, a: vec![] });
        self.cur = Some(b);
        f(self, i)?;
        let one = self.g.i64(1);
        let mut args = vec![self.g.addx(X::U, i, one)];
        nums(&self.slots[slot], &mut args);
        let b = self.cur()?;
        self.g.b[b].t = Term::Jump(Edge { to: h, a: args });
        self.slots[slot] = v;
        self.cur = Some(o);
        Ok(())
    }

    // ---- tiles

    pub fn tile_dims(&self, t: &Ty) -> Option<(u64, u64)> {
        let t = self.sub(&behind(t));
        let a = targs(&t);
        if a.len() < 3 { return None; }
        let d = |x: &Ty| -> Option<u64> { let s = show(x); const_of(self.p, &s).or_else(|| s.trim_matches(|c| c == '(' || c == ')').parse().ok()).map(|v| v as u64) };
        Some((d(&a[1])?, d(&a[2])?))
    }
    pub fn tile_room(&mut self, t: &Ty) -> R<V> {
        let (r, c) = self.tile_dims(t).ok_or("the shape of a tile")?;
        let el = plain(&targs(&behind(t))[0]);
        let (s, a) = self.size(&el)?;
        let p = self.room(s * r * c, a);
        Ok(V::Arr(p, r * c, el))
    }
    pub fn tile_zero(&mut self, e: &Ex, t: &Ty) -> R<V> {
        let v = self.tile_room(t)?;
        let V::Arr(p, n, el) = v.clone() else { unreachable!() };
        let x = self.as_ty(e, &el)?;
        let n = self.g.i64(n);
        self.count_up(n, |l, i| { let q = l.index(p, i, &el)?; l.store(q, &el, &x) })?;
        Ok(v)
    }
    pub fn tile_op(&mut self, op: &str, x: V, y: V, t: &Ty) -> R<V> {
        let (x, y) = (self.held(x)?, self.held(y)?);
        let out = self.tile_room(t)?;
        let V::Arr(q, n, el) = out.clone() else { unreachable!() };
        let n = self.g.i64(n);
        self.count_up(n, |l, i| {
            let mut one = |l: &mut Low, v: &V| -> R<N> { match v { V::Arr(p, _, t) => { let p = l.index(*p, i, t)?; let v = l.load(p, t)?; l.num(v) } v => l.num(v.clone()) } };
            let (a, b) = (one(l, &x)?, one(l, &y)?);
            let r = l.arith(op, a, b, &el)?;
            let q = l.index(q, i, &el)?;
            l.store(q, &el, &V::S(r))
        })?;
        Ok(out)
    }
    /// `f` for each cell of a tile: row, column, number.
    fn cells(&mut self, rows: u64, cols: u64, f: impl FnOnce(&mut Self, N, N, N) -> R<()>) -> R<()> {
        let (r, c) = (self.g.i64(rows), self.g.i64(cols));
        self.count_up(r, |l, i| l.count_up(c, |l, j| { let o = l.g.mulx(X::U, i, c); let o = l.g.addx(X::U, o, j); f(l, i, j, o) }))
    }
}
