//! Expressions.
use super::*;
use back::gir::{Fn1, Sr};

fn op_of(s: &str) -> (&str, &str) {
    // `+%` wraps, `+|` stays at the end of the type, `+?` fails.
    if s.len() > 1 { for m in ["%", "|", "?"] { if let Some(b) = s.strip_suffix(m) { return (b, m); } } }
    (s, "")
}

impl<'a> Low<'a> {
    pub fn word(&mut self, e: &Ex) -> R<N> { let v = self.expr(e)?; self.num(v) }
    pub fn num(&mut self, v: V) -> R<N> {
        match v { V::S(n) => Ok(n), V::Ref(p) => { let v = self.read(&p)?; self.num(v) } _ => Err(un("a number was expected")) }
    }
    /// The value of `e`, read as a `t` where it is a bare number.
    pub fn as_ty(&mut self, e: &Ex, t: &Ty) -> R<V> {
        if literal(e) { if let Some(m) = self.t(t) { return Ok(V::S(self.lit(e, m)?)); } }
        if let (K::Arr(xs), Tk::A(_, el)) = (&e.k, &*bare(t)) { return Ok(V::Rec(xs.iter().map(|x| self.as_ty(x, el)).collect::<R<_>>()?)); }
        let v = self.expr(e)?;
        if let (V::S(n), Some(m)) = (&v, self.t(t)) { return Ok(V::S(self.fit(*n, m)?)); }
        Ok(v)
    }
    fn fit(&mut self, n: N, m: T) -> R<N> {
        let t = self.g.ty(n);
        if t == m { return Ok(n); }
        if let (Some(c), false, false) = (self.g.c(n), t.float(), m.float()) { return Ok(self.g.k(m, c)); }
        if let (Some(c), true, true) = (self.g.fval(n), t.float(), m.float()) { return Ok(self.g.f(m, c)); }
        Err(un(format!("a value of {t:?} where one of {m:?} stands")))
    }
    fn lit(&mut self, e: &Ex, m: T) -> R<N> {
        match &e.k {
            K::Un(_, a) => { let n = self.lit(a, m)?; Ok(if m.float() { self.g.mk(Op::Fneg, m, &[n]) } else { let z = self.g.k(m, 0); self.g.sub(z, n) }) }
            K::Lit(kind, s, _) => {
                if m == T::B { return Ok(self.g.k(m, (&**s == "true" || &**kind == "true") as u64)); }
                let s = s.replace('_', "");
                if m.float() {
                    return Ok(match m { T::F32 => { let v = s.parse::<f32>().map_err(|_| un(format!("the number {s}")))?; self.g.k(m, v.to_bits() as u64) } _ => { let v = s.parse::<f64>().map_err(|_| un(format!("the number {s}")))?; self.g.f(m, v) } });
                }
                let v = s.parse::<i128>().or_else(|_| s.parse::<f64>().map(|v| v as i128)).map_err(|_| un(format!("the number {s}")))?;
                Ok(self.g.k(m, v as u64))
            }
            _ => Err(un("no number")),
        }
    }

    pub fn expr(&mut self, e: &Ex) -> R<V> {
        match &e.k {
            K::Lit(kind, s, _) => {
                let t = self.ty(&e.ty);
                let m = match self.t(&t) { Some(m) => m, None if &**kind == "true" || &**kind == "false" || &**s == "true" || &**s == "false" => T::B, None if s.contains('.') => T::F64, None => T::I64 };
                Ok(V::S(self.lit(e, m)?))
            }
            K::Id(n) => {
                if let Some(s) = self.find(n) { return Ok(self.slots[s].clone()); }
                self.constant(n, e)
            }
            K::Un(op, a) if op.starts_with('&') => self.borrow(a),
            K::Un(op, _) if &**op == "*" => { let p = self.place(e)?; self.read(&p) }
            K::Un(op, a) => {
                if literal(e) { let t = self.ty(&e.ty); if let Some(m) = self.t(&t) { return Ok(V::S(self.lit(e, m)?)); } }
                let n = self.word(a)?;
                let m = self.g.ty(n);
                Ok(V::S(match &**op {
                    "!" | "~" => self.g.not(n),
                    "-" if m.float() => self.g.mk(Op::Fneg, m, &[n]),
                    "-" => { let z = self.g.k(m, 0); self.g.sub(z, n) }
                    _ => return Err(un(format!("the operator {op}"))),
                }))
            }
            K::As(a, _) => {
                let t = self.ty(&e.ty);
                let from = self.ty(&a.ty);
                let v = if literal(a) { self.as_ty(a, &t)? } else { self.expr(a)? };
                let n = self.num(v)?;
                Ok(V::S(self.convert(n, self.signed(&from), &t, Rnd::Near)?))
            }
            K::Gen(a, _) => self.expr(a),
            K::Bin(op, a, b) => self.binary(op, a, b, e),
            K::Fld(a, name) => self.field(a, name, e),
            K::Idx(..) | K::Idxn(..) => {
                if let Some(v) = self.part(e)? { return Ok(v); }
                let p = self.place(e)?;
                self.read(&p)
            }
            K::Arr(xs) => {
                let t = plain(&self.ty(&e.ty));
                let el = if let Tk::A(_, x) = &*t { x.clone() } else { return Err(un("a list")) };
                Ok(V::Rec(xs.iter().map(|x| self.as_ty(x, &el)).collect::<R<_>>()?))
            }
            K::Rep(a, n) => {
                let t = plain(&self.ty(&e.ty));
                let el = if let Tk::A(_, x) = &*t { x.clone() } else { return Err(un("a list")) };
                let n = self.count(n)?;
                let v = self.as_ty(a, &el)?;
                self.fill(v, n, &el)
            }
            K::Lend(a, _, _) => self.expr(a),
            K::Call(c) => self.call(c, e),
            K::Dot(n) => { let t = self.ty(&e.ty); self.case(n, &vec![], &t) }
            K::Try(a) => {
                let v = self.expr(a)?;
                if let Some(f) = self.fail.take() {
                    let ok = self.g.not(f);
                    return self.either(ok, |_| Ok(v), |l| { l.leave(V::Unit, true)?; Ok(V::Unit) });
                }
                Ok(v)
            }
            _ => Err(un("this form of an expression")),
        }
    }

    /// An array of equal elements, in memory.
    fn fill(&mut self, v: V, n: u64, el: &Ty) -> R<V> {
        if n <= 4 { return Ok(V::Rec(vec![v; n as usize])); }
        let (s, a) = self.size(el)?;
        let p = self.room(s * n, a);
        if n <= 64 { for k in 0..n { let q = self.at(p, k * s); self.store(q, el, &v)?; } }
        else { let hi = self.g.i64(n); self.count_up(hi, |l, i| { let q = l.index(p, i, el)?; l.store(q, el, &v) })?; }
        Ok(V::Arr(p, n, el.clone()))
    }
    /// A loop of the compiler itself: `f` for each number below `hi`.
    pub fn count_up(&mut self, hi: N, f: impl FnOnce(&mut Self, N) -> R<()>) -> R<()> {
        let from = self.cur()?;
        let t = self.g.ty(hi);
        let (h, b, o) = (self.g.block(), self.g.block(), self.g.block());
        let i = self.g.param(h, t);
        self.g.rng[i as usize] = (0, self.g.rng[hi as usize].1);
        let z = self.g.k(t, 0);
        self.g.b[from].t = Term::Jump(Edge { to: h, a: vec![z] });
        let c = self.g.lt(false, i, hi);
        self.g.b[h].t = Term::Br(c, Edge { to: b, a: vec![] }, Edge { to: o, a: vec![] });
        self.cur = Some(b);
        f(self, i)?;
        let one = self.g.k(t, 1);
        let j = self.g.addx(X::U, i, one);
        let b = self.cur()?;
        self.g.b[b].t = Term::Jump(Edge { to: h, a: vec![j] });
        self.cur = Some(o);
        Ok(())
    }

    fn constant(&mut self, n: &str, e: &Ex) -> R<V> {
        let t = self.ty(&e.ty);
        let m = self.t(&t);
        if let Some(x) = self.fr.last().unwrap().bind.get(n).cloned() {
            if let Some(v) = const_of(self.p, &show(&x)) { return Ok(V::S(self.g.k(m.unwrap_or(T::I64), v as u64))); }
            if let Some(d) = self.function(&show(&plain(&x))) { return Ok(V::Fun(d, vec![], Bind::new())); }
        }
        if let (Some(m), Some(v)) = (m.filter(|m| !m.float()), const_int(self.p, e, &mut vec![])) { return Ok(V::S(self.g.k(m, v as u64))); }
        let d = self.p.decls_all().iter().find(|d| &*d.kind == "const" && &*d.name == n).and_then(|d| d.val.clone());
        if let Some(v) = d { return self.as_ty(&v, &t); }
        if let Some(d) = self.function(n) { return Ok(V::Fun(d, vec![], Bind::new())); }
        Err(un(format!("the name {n}")))
    }
    pub fn function(&self, n: &str) -> Option<usize> { self.p.decls_all().iter().position(|d| &*d.kind == "fn" && &*d.name == n && d.body.is_some()) }
    /// A number that is known while the program is compiled.
    pub fn count(&mut self, e: &Ex) -> R<u64> {
        if let Some(v) = const_int(self.p, e, &mut vec![]) { return Ok(v as u64); }
        let n = self.word(e)?;
        self.g.c(n).ok_or_else(|| un("a length that is no constant"))
    }

    pub fn convert(&mut self, n: N, signed: bool, to: &Ty, r: Rnd) -> R<N> {
        let (from, m) = (self.g.ty(n), self.t(to).ok_or_else(|| un(format!("a number as {}", show(to))))?);
        if from == m { return Ok(n); }
        Ok(match (from.float(), m.float()) {
            (true, true) => self.g.mk(Op::Fcvt(r), m, &[n]),
            (false, true) => {
                let x = if from.bits() < 32 { if signed { self.g.sext(n, T::I32) } else { self.g.zext(n, T::I32) } } else { n };
                // Every integer of 16 bits is a single, so half precision rounds once from there.
                if m == T::F16 { let w = self.g.mk(Op::I2f { s: signed, r: Rnd::Near }, T::F32, &[x]); if self.g.rng[x as usize].1 >= 1 << 24 { return Err(un("a large integer as half precision")); } self.g.mk(Op::Fcvt(r), m, &[w]) }
                else { self.g.mk(Op::I2f { s: signed, r }, m, &[x]) }
            }
            (true, false) => {
                let s = self.signed(to);
                if m == T::B { let z = self.g.f(from, 0.0); let e = self.g.mk(Op::Feq, T::B, &[n, z]); return Ok(self.g.not(e)); }
                // The cast stops at the ends of the type.
                if m.bits() < 32 {
                    let w = self.g.mk(Op::F2i { s: true, r: Rnd::Zero }, T::I32, &[n]);
                    let (lo, hi) = if s { (-(1i64 << (m.bits() - 1)), (1i64 << (m.bits() - 1)) - 1) } else { (0, (1i64 << m.bits()) - 1) };
                    let (lo, hi) = (self.g.k(T::I32, lo as u64), self.g.k(T::I32, hi as u64));
                    let w = self.g.mk(Op::Max { s: true }, T::I32, &[w, lo]);
                    let w = self.g.mk(Op::Min { s: true }, T::I32, &[w, hi]);
                    self.g.trunc(w, m)
                } else { self.g.mk(Op::F2i { s, r: Rnd::Zero }, m, &[n]) }
            }
            (false, false) if m == T::B => { let z = self.g.k(from, 0); let e = self.g.eq(n, z); self.g.not(e) }
            (false, false) if m.bits() < from.bits() => self.g.trunc(n, m),
            (false, false) => if signed && from != T::B { self.g.sext(n, m) } else { self.g.zext(n, m) },
        })
    }

    fn binary(&mut self, op: &str, a: &Ex, b: &Ex, e: &Ex) -> R<V> {
        if op == "&&" || op == "||" {
            let x = self.word(a)?;
            if self.g.c(x) == Some((op == "||") as u64) { return Ok(V::S(x)); }
            // The right side in a block of its own, unless nothing happens in it.
            let from = self.cur()?;
            let y = self.g.block();
            self.cur = Some(y);
            let v = self.word(b)?;
            if self.cur == Some(y) && self.g.b[y].i.is_empty() {
                self.cur = Some(from);
                return Ok(V::S({ let k = self.g.k(T::B, (op == "||") as u64); if op == "&&" { self.g.sel(x, v, k) } else { self.g.sel(x, k, v) } }));
            }
            let end = self.cur()?;
            let j = self.g.block();
            let p = self.g.param(j, T::B);
            let k = self.g.k(T::B, (op == "||") as u64);
            let (into, past) = (Edge { to: y, a: vec![] }, Edge { to: j, a: vec![k] });
            self.g.b[from].t = if op == "&&" { Term::Br(x, into, past) } else { Term::Br(x, past, into) };
            self.g.b[end].t = Term::Jump(Edge { to: j, a: vec![v] });
            self.cur = Some(j);
            return Ok(V::S(p));
        }
        let (ta, tb) = (self.ty(&a.ty), self.ty(&b.ty));
        // The type of the operation is that of the side that has one.
        let shift = op.starts_with("<<") || op.starts_with(">>");
        let mut t = if literal(a) && !literal(b) && !shift { tb.clone() } else { ta };
        if self.t(&t).is_none() { let r = self.ty(&e.ty); if self.t(&r).is_some() { t = r; } }
        if name_of(&behind(&t)) == "tile" { let (x, y) = (self.expr(a)?, self.expr(b)?); return self.tile_op(op, x, y, &behind(&t)); }
        let x = self.as_ty(a, &t)?;
        let y = if shift { self.expr(b)? } else { self.as_ty(b, &t)? };
        let (x, y) = (self.num(x)?, self.num(y)?);
        Ok(V::S(self.arith(op, x, y, &t)?))
    }

    pub fn arith(&mut self, op: &str, x: N, y: N, t: &Ty) -> R<N> {
        let m = self.g.ty(x);
        let s = self.signed(t);
        if m.float() {
            let k = |l: &mut Low, o: Op, t: T, a: &[N]| l.g.mk(o, t, a);
            return Ok(match op {
                "+" => k(self, Op::Fadd(Rnd::Near), m, &[x, y]),
                "-" => { let n = k(self, Op::Fneg, m, &[y]); k(self, Op::Fadd(Rnd::Near), m, &[x, n]) }
                "*" => k(self, Op::Fmul(Rnd::Near), m, &[x, y]),
                "/" => k(self, Op::Fdiv(Rnd::Near), m, &[x, y]),
                "==" => k(self, Op::Feq, T::B, &[x, y]),
                "!=" => { let e = k(self, Op::Feq, T::B, &[x, y]); self.g.not(e) }
                "<" => k(self, Op::Flt, T::B, &[x, y]),
                "<=" => k(self, Op::Fle, T::B, &[x, y]),
                ">" => k(self, Op::Flt, T::B, &[y, x]),
                ">=" => k(self, Op::Fle, T::B, &[y, x]),
                _ => return Err(un(format!("{op} of floats"))),
            });
        }
        match op {
            "==" => return Ok(self.g.eq(x, y)),
            "!=" => { let e = self.g.eq(x, y); return Ok(self.g.not(e)); }
            "<" => return Ok(self.g.lt(s, x, y)),
            ">" => return Ok(self.g.lt(s, y, x)),
            "<=" => { let e = self.g.lt(s, y, x); return Ok(self.g.not(e)); }
            ">=" => { let e = self.g.lt(s, x, y); return Ok(self.g.not(e)); }
            _ => {}
        }
        // Below 32 bits the machine computes in 32 and the rest is cut.
        if m.bits() < 32 && m != T::B {
            let w = |l: &mut Low, n: N| if s { l.g.sext(n, T::I32) } else { l.g.zext(n, T::I32) };
            let (a, b) = (w(self, x), if self.g.ty(y) == m { w(self, y) } else { y });
            let wide: Ty = Arc::new(Tk::N(if s { "i32" } else { "u32" }.into(), vec![], None, None));
            let (base, mode) = op_of(op);
            if mode == "|" {
                let signed: Ty = Arc::new(Tk::N("i32".into(), vec![], None, None));
                let r = self.arith(&format!("{base}%"), a, b, &signed)?;
                let (lo, hi) = if s { (-(1i64 << (m.bits() - 1)), (1i64 << (m.bits() - 1)) - 1) } else { (0, m.mask() as i64) };
                let (lo, hi) = (self.g.k(T::I32, lo as u64), self.g.k(T::I32, hi as u64));
                let r = self.g.mk(Op::Max { s: true }, T::I32, &[r, lo]);
                let r = self.g.mk(Op::Min { s: true }, T::I32, &[r, hi]);
                return Ok(self.g.trunc(r, m));
            }
            // The checker showed that the result fits into the small type.
            let mut r = self.arith(op, a, b, &wide)?;
            if mode.is_empty() && !s && matches!(base, "+" | "-" | "*" | "<<") { r = self.g.within(r, 0, m.mask()); }
            if mode == "?" { return Err(un("a small sum that may fail")); }
            return Ok(self.g.trunc(r, m));
        }
        let (base, mode) = op_of(op);
        let exact = if mode == "%" { X::Wraps } else if s { X::S } else { X::U };
        let y = if matches!(base, "<<" | ">>") { let y = if self.g.ty(y).bits() > 32 { self.g.trunc(y, T::I32) } else { self.g.zext(y, T::I32) }; y } else { y };
        let mk = |l: &mut Low, o: Op| l.g.mk(o, m, &[x, y]);
        Ok(match (base, mode) {
            ("+" | "-" | "*", "|" | "?") => return self.guarded(base, mode, x, y, s),
            ("+", _) => mk(self, Op::Add(exact)),
            ("-", _) => mk(self, Op::Sub(exact)),
            ("*", _) => mk(self, Op::Mul(exact)),
            ("/", _) => mk(self, Op::Div { s }),
            ("%", _) => mk(self, Op::Rem { s }),
            ("&", _) => mk(self, Op::And),
            ("|", _) => mk(self, Op::Or),
            ("^", _) => mk(self, Op::Xor),
            ("<<", _) => mk(self, Op::Shl),
            (">>", _) => mk(self, Op::Shr { s }),
            _ => return Err(un(format!("the operator {op}"))),
        })
    }
    /// What stops at the end of the type or fails there.
    fn guarded(&mut self, base: &str, mode: &str, x: N, y: N, s: bool) -> R<N> {
        let m = self.g.ty(x);
        let (r, over, low);
        if !s {
            match base {
                "+" => { r = self.g.add(x, y); over = self.g.lt(false, r, x); low = false; }
                "-" => { r = self.g.sub(x, y); over = self.g.lt(false, x, y); low = true; }
                _ => { r = self.g.mul(x, y); let h = self.g.mk(Op::MulHi { s: false }, m, &[x, y]); let z = self.g.k(m, 0); let e = self.g.eq(h, z); over = self.g.not(e); low = false; }
            }
            if mode == "?" { self.failed(over); return Ok(r); }
            let k = self.g.k(m, if low { 0 } else { u64::MAX });
            return Ok(self.g.sel(over, k, r));
        }
        if base == "*" { return Err(un("a signed product that stops at its end")); }
        r = if base == "+" { self.g.add(x, y) } else { self.g.sub(x, y) };
        // The sign of the result differs from both operands (from the first and like the second of a difference).
        let a = self.g.mk(Op::Xor, m, &[r, x]);
        let y2 = if base == "+" { y } else { self.g.not(y) };
        let b = self.g.mk(Op::Xor, m, &[r, y2]);
        let c = self.g.mk(Op::And, m, &[a, b]);
        let z = self.g.k(m, 0);
        over = self.g.lt(true, c, z);
        if mode == "?" { self.failed(over); return Ok(r); }
        let neg = self.g.lt(true, x, z);
        let (lo, hi) = (self.g.k(m, 1 << (m.bits() - 1)), self.g.k(m, m.mask() >> 1));
        let e = self.g.sel(neg, lo, hi);
        Ok(self.g.sel(over, e, r))
    }
    pub fn failed(&mut self, f: N) { self.fail = Some(match self.fail { Some(g) => self.g.mk(Op::Or, T::B, &[f, g]), None => f }); }

    fn field(&mut self, a: &Ex, name: &str, e: &Ex) -> R<V> {
        if name == "len" || name == "count" {
            let v = self.expr(a)?;
            match self.held(v)? {
                V::Slice(_, n, _) => return Ok(V::S(n)),
                V::Arr(_, n, _) => return Ok(V::S(self.g.i64(n))),
                V::Rec(x) if matches!(&*plain(&behind(&self.ty(&a.ty))), Tk::A(..)) => return Ok(V::S(self.g.i64(x.len() as u64))),
                V::View { ext, .. } => { let mut p = self.g.i64(1); for x in ext { p = self.g.mulx(X::U, p, x); } return Ok(V::S(p)); }
                _ => {}
            }
        }
        if name == "extents" { let v = self.expr(a)?; if let V::View { ext, .. } = self.held(v)? { return Ok(V::Rec(ext.into_iter().map(V::S).collect())); } return Err(un("extents")); }
        if let K::Id(_) = &a.k { if let V::Lane(w) = self.expr(a)? { return Ok(V::S(self.lane(w, name)?)); } }
        let p = self.place(e)?;
        self.read(&p)
    }
    /// A value behind its borrows, where it is no number.
    pub fn held(&mut self, v: V) -> R<V> { match v { V::Ref(p) => { let v = self.read(&p)?; self.held(v) } v => Ok(v) } }

    fn sreg(&mut self, s: Sr) -> N { let n = self.g.mk(Op::Sreg(s), T::I32, &[]); n }
    fn axis(&mut self, k: usize) -> (N, N, N) {
        let t = self.sreg(Sr::Tid(k as u8));
        let b = self.sreg(Sr::Ctaid(k as u8));
        let n = self.g.group[k] as u64;
        let (t, b, n) = (self.g.zext(t, T::I64), self.g.zext(b, T::I64), self.g.i64(n));
        (t, b, n)
    }
    /// The number of the lane along one axis of the machine.
    fn along(&mut self, k: usize) -> N { let (t, b, n) = self.axis(k); let p = self.g.mulx(X::U, b, n); self.g.addx(X::U, p, t) }
    fn known(&mut self, k: String, f: impl FnOnce(&mut Self) -> N) -> N {
        if let Some(V::S(n)) = self.lens.get(&k) { return *n; }
        let n = f(self);
        self.lens.insert(k, V::S(n));
        n
    }
    pub fn lane(&mut self, w: u8, name: &str) -> R<N> {
        let dims = self.dims.clone();
        let threads = self.g.group.iter().product::<u32>() as u64;
        let rank = |l: &mut Low| l.lane(1, "lane");
        Ok(match (w, name) {
            (1 | 3, "index") | (_, "group") => {
                let (_, bx, _) = self.axis(0);
                if !self.group_arr { return Ok(bx); }
                let mut n = bx;
                let mut per = { let x = self.sreg(Sr::Nctaid(0)); self.g.zext(x, T::I64) };
                for k in 1..dims.len() {
                    let (_, b, _) = self.axis(k);
                    let q = self.g.mulx(X::U, b, per);
                    n = self.g.addx(X::U, n, q);
                    if k + 1 < dims.len() { let x = self.sreg(Sr::Nctaid(k as u8)); let x = self.g.zext(x, T::I64); per = self.g.mulx(X::U, per, x); }
                }
                n
            }
            (1, "lane") => {
                let mut n = self.axis(0).0;
                let mut per = self.g.group[0] as u64;
                for k in 1..3 { let t = self.axis(k).0; let p = self.g.i64(per); let q = self.g.mulx(X::U, t, p); n = self.g.addx(X::U, n, q); per *= self.g.group[k] as u64; }
                n
            }
            (0 | 2, "lane") => { let n = rank(self)?; let k = self.g.i64(32); self.g.mk(Op::Rem { s: false }, T::I64, &[n, k]) }
            (2, "index") => { let n = rank(self)?; self.g.shr(n, 5) }
            (2, "first") => { let n = self.lane(2, "index")?; self.g.shl(n, 5) }
            (2, "size") => self.g.i64(32),
            (_, "size") => self.g.i64(threads),
            (1 | 3, "present") if self.full => self.g.i64(threads),
            (2, "present") if self.full && threads % 32 == 0 => self.g.i64(32),
            (2, "present") => { let (p, f) = (self.lane(1, "present")?, self.lane(2, "first")?); self.rest(p, f, 32) }
            (_, "first") => { let n = self.lane(1, "index")?; let k = self.g.i64(threads); self.g.mulx(X::U, n, k) }
            (_, "present") => {
                let f = self.lane(1, "first")?;
                let mut n = dims[0];
                for d in &dims[1..] { n = self.g.mulx(X::U, n, *d); }
                self.rest(n, f, threads)
            }
            (_, "index") => match dims.len() {
                1 => self.along(0),
                _ if self.group_arr => { let mut n = self.lane(0, if dims.len() == 2 { "row" } else { "plane" })?; let names: &[&str] = if dims.len() == 2 { &["column"] } else { &["row", "column"] }; for (k, m) in names.iter().enumerate() { let p = self.g.mulx(X::U, n, dims[k + 1]); let c = self.lane(0, m)?; n = self.g.addx(X::U, p, c); } n }
                _ => self.along(0),
            },
            (0, "row" | "column" | "plane") => {
                let at = match name { "column" => 0, "row" => 1, _ => 2 };
                if at >= dims.len() { return Ok(if at == 0 { self.along(0) } else { self.g.i64(0) }); }
                if self.group_arr { return Ok(self.along(at)); }
                if dims.len() == 1 { return Ok(self.along(0)); }
                let last = *dims.last().unwrap();
                self.known(format!("{name}"), |l| {
                    let i = l.along(0);
                    let q = l.g.mk(Op::Div { s: false }, T::I64, &[i, last]);
                    match (at, dims.len()) {
                        (0, _) => l.g.mk(Op::Rem { s: false }, T::I64, &[i, last]),
                        (1, 2) | (2, _) if dims.len() == 2 => q,
                        (1, _) => l.g.mk(Op::Rem { s: false }, T::I64, &[q, dims[1]]),
                        _ => l.g.mk(Op::Div { s: false }, T::I64, &[q, dims[1]]),
                    }
                })
            }
            (_, "row" | "column" | "plane") => {
                let at = match name { "column" => 0, "row" => 1, _ => 2 };
                if self.group_arr { return Ok(self.axis(at).1); }
                if dims.len() == 1 { return Ok(if at == 0 { self.axis(0).1 } else { self.g.i64(0) }); }
                let n = self.lane(0, name)?;
                if at == 0 { let k = self.g.i64(threads); self.g.mk(Op::Div { s: false }, T::I64, &[n, k]) } else { n }
            }
            _ => return Err(un(format!("the number {name} of a lane"))),
        })
    }
    /// How many of `size` places from `first` on lie below `n`.
    fn rest(&mut self, n: N, first: N, size: u64) -> N {
        let k = self.g.i64(size);
        let past = self.g.lt(false, n, first);
        let d = self.g.sub(n, first);
        let d = self.g.mk(Op::Min { s: false }, T::I64, &[d, k]);
        let z = self.g.i64(0);
        self.g.sel(past, z, d)
    }

    /// The size of the grid, and the end of a lane outside of it.
    pub fn grid(&mut self, decl: usize) -> R<()> {
        let (ds, group, _) = crate::emit::func::kernel_grid_parts(self.p, decl);
        self.group_arr = matches!(group.as_ref().map(|e| &e.k), Some(K::Arr(_)));
        for d in &ds { let n = self.word(d)?; let n = self.g.zext(n, T::I64); self.dims.push(n); }
        let ok = if self.group_arr {
            let mut ok = self.g.k(T::B, 1);
            for k in 0..ds.len() { let i = self.along(k); let c = self.g.lt(false, i, self.dims[ds.len() - 1 - k]); ok = self.g.mk(Op::And, T::B, &[ok, c]); }
            ok
        } else {
            let mut n = self.dims[0];
            for d in self.dims[1..].to_vec() { n = self.g.mulx(X::U, n, d); }
            let i = self.along(0);
            // As many groups run as the lanes need. Where they need whole ones, no lane is left over.
            let size = self.g.group.iter().product::<u32>() as u64;
            self.full = match self.g.c(n) { Some(n) => n % size == 0, None => size.is_power_of_two() && self.g.low_zero(n) >= size.trailing_zeros() };
            if self.full { return Ok(()); }
            self.g.lt(false, i, n)
        };
        self.either(ok, |_| Ok(V::Unit), |l| { l.leave(V::Unit, false)?; Ok(V::Unit) })?;
        Ok(())
    }

    // ---- places

    pub fn borrow(&mut self, a: &Ex) -> R<V> {
        if let Some(v) = self.part(a)? { return Ok(v); }
        if !matches!(&a.k, K::Id(_) | K::Fld(..) | K::Idx(..) | K::Idxn(..) | K::Un(..) | K::Lend(..) | K::Gen(..)) {
            // A value without a name gets a place.
            let t = self.ty(&a.ty);
            let v = self.expr(a)?;
            if let (V::Rec(_), Tk::A(..)) = (&v, &*plain(&t)) { return self.settle(v, &t); }
            if let V::S(_) | V::Rec(_) | V::Case(..) = v { let k = self.slots.len(); self.slots.push(v); return Ok(V::Ref(Pl::Var(k, vec![]))); }
            return Ok(v);
        }
        let p = self.place(a)?;
        if let Pl::Var(..) = &p { let v = self.read(&p)?; if !matches!(v, V::S(_) | V::Rec(_) | V::Case(..) | V::Unit) { return Ok(v); } }
        if let Pl::Mem(q, t) = &p { if let Tk::A(..) = &*bare(t) { return self.load(*q, t); } }
        Ok(V::Ref(p))
    }
    /// An array value gets memory, so that it can be reached by a number.
    pub fn settle(&mut self, v: V, t: &Ty) -> R<V> {
        let (V::Rec(xs), Tk::A(_, el)) = (&v, &*plain(t)) else { return Ok(v) };
        let (s, a) = self.size(el)?;
        let p = self.room(s * xs.len() as u64, a);
        for (k, x) in xs.iter().enumerate() { let q = self.at(p, k as u64 * s); self.store(q, el, x)?; }
        Ok(V::Arr(p, xs.len() as u64, el.clone()))
    }
    /// A part of a slice or a view, where the index is a range.
    fn part(&mut self, e: &Ex) -> R<Option<V>> {
        let range = |x: &Ex| matches!(&x.k, K::Rng(..));
        match &e.k {
            K::Idx(a, x) if range(x) => {
                let K::Rng(op, lo, hi) = &x.k else { unreachable!() };
                let v = self.expr(a)?;
                let v = self.held(v)?;
                let us: Ty = Arc::new(Tk::N("usize".into(), vec![], None, None));
                let (lo, hi) = (self.as_ty(lo, &us)?, self.as_ty(hi, &us)?);
                let (lo, mut hi) = (self.num(lo)?, self.num(hi)?);
                if &**op != "..<" { let k = self.g.i64(1); hi = self.g.addx(X::U, hi, k); }
                let (p, el) = match v { V::Slice(p, _, t) => (p, t), V::Arr(p, _, t) => (p, t), _ => return Err(un("a part of this value")) };
                let q = self.index(p, lo, &el)?;
                let n = self.g.mk(Op::Sub(X::U), T::I64, &[hi, lo]);
                Ok(Some(V::Slice(q, n, el)))
            }
            K::Idxn(a, xs) if xs.iter().all(range) => {
                let v = self.expr(a)?;
                let V::View { mut p, step, el, .. } = self.held(v)? else { return Err(un("a part of this value")) };
                let mut ext = vec![];
                for (k, x) in xs.iter().enumerate() {
                    let K::Rng(op, lo, hi) = &x.k else { unreachable!() };
                    let (lo, mut hi) = (self.word(lo)?, self.word(hi)?);
                    if &**op != "..<" { let k = self.g.i64(1); hi = self.g.addx(X::U, hi, k); }
                    let o = self.g.mulx(X::U, lo, step[k]);
                    p = self.index(p, o, &el)?;
                    ext.push(self.g.mk(Op::Sub(X::U), T::I64, &[hi, lo]));
                }
                Ok(Some(V::View { p, ext, step, el }))
            }
            K::Gen(a, _) | K::Lend(a, _, _) => self.part(a),
            _ => Ok(None),
        }
    }
    pub fn place(&mut self, e: &Ex) -> R<Pl> {
        match &e.k {
            K::Id(n) => { let s = self.find(n).ok_or_else(|| un(format!("the place {n}")))?; if let V::Ref(p) = &self.slots[s] { return Ok(p.clone()); } Ok(Pl::Var(s, vec![])) }
            K::Un(op, a) if &**op == "*" => {
                if let V::Ref(p) = self.expr(a)? { return Ok(p); }
                self.place(a)
            }
            K::Un(op, a) if op.starts_with('&') => self.place(a),
            K::Gen(a, _) | K::Lend(a, _, _) => self.place(a),
            K::Fld(a, name) => {
                let t = behind(&self.ty(&a.ty));
                let p = match self.place(a) { Ok(p) => p, Err(_) => { let v = self.expr(a)?; if let V::Ref(p) = v { p } else { self.slots.push(v); Pl::Var(self.slots.len() - 1, vec![]) } } };
                let fs = self.fields(&t).ok_or_else(|| un(format!("the field {name} of {}", show(&t))))?;
                let k = fs.iter().position(|f| f.0 == name.as_ref()).ok_or_else(|| un(format!("the field {name}")))?;
                Ok(match p { Pl::Var(s, mut w) => { w.push(k); Pl::Var(s, w) } Pl::Mem(q, _) => Pl::Mem(self.at(q, fs[k].2), fs[k].1.clone()) })
            }
            K::Idx(a, x) => {
                // A list that is only a value has its elements by their number.
                if matches!(&a.k, K::Id(_) | K::Fld(..) | K::Idx(..)) && !matches!(&a.k, K::Fld(_, n) if &**n == "extents") {
                    if let Ok(Pl::Var(s, w)) = self.place(a) {
                        if let V::Rec(xs) = self.read(&Pl::Var(s, w.clone()))? {
                            let i = self.word(x)?;
                            let i = self.g.c(i).ok_or("an element by a number that is not known")? as usize;
                            if i >= xs.len() { return Err(un("an element outside")); }
                            let mut w = w; w.push(i);
                            return Ok(Pl::Var(s, w));
                        }
                    }
                }
                let v = self.expr(a)?;
                let v = self.held(v)?;
                let us: Ty = Arc::new(Tk::N("usize".into(), vec![], None, None));
                let i = self.as_ty(x, &us)?;
                let i = self.num(i)?;
                match v {
                    V::Slice(p, _, t) | V::Arr(p, _, t) => Ok(Pl::Mem(self.index(p, i, &t)?, t)),
                    V::Rec(xs) => {
                        let v = if let Some(i) = self.g.c(i) { xs.get(i as usize).cloned().ok_or("an element outside")? } else {
                            // One of a few.
                            let mut r = self.num(xs[xs.len() - 1].clone())?;
                            for (k, x) in xs.iter().enumerate().rev().skip(1) { let x = self.num(x.clone())?; let k = self.g.i64(k as u64); let c = self.g.eq(i, k); r = self.g.sel(c, x, r); }
                            V::S(r)
                        };
                        self.slots.push(v);
                        Ok(Pl::Var(self.slots.len() - 1, vec![]))
                    }
                    _ => Err(un("an element of this value")),
                }
            }
            K::Idxn(a, xs) => {
                let v = self.expr(a)?;
                match self.held(v)? {
                    V::View { p, step, el, .. } => {
                        let mut o = self.g.i64(0);
                        for (k, x) in xs.iter().enumerate() { let i = self.word(x)?; let i = self.g.zext(i, T::I64); let q = self.g.mulx(X::U, i, step[k]); o = self.g.addx(X::U, o, q); }
                        Ok(Pl::Mem(self.index(p, o, &el)?, el))
                    }
                    V::Arr(p, _, el) => {
                        let c = self.tile_dims(&self.ty(&a.ty)).ok_or("the shape of a tile")?.1;
                        let (i, j) = (self.word(&xs[0])?, self.word(&xs[1])?);
                        let c = self.g.i64(c);
                        let o = self.g.mulx(X::U, i, c);
                        let o = self.g.addx(X::U, o, j);
                        Ok(Pl::Mem(self.index(p, o, &el)?, el))
                    }
                    _ => Err(un("an element of this value")),
                }
            }
            _ => { let v = self.expr(e)?; if let V::Ref(p) = v { return Ok(p); } self.slots.push(v); Ok(Pl::Var(self.slots.len() - 1, vec![])) }
        }
    }

    pub fn case(&mut self, name: &str, args: &Args, t: &Ty) -> R<V> {
        let cs = case_types(self.p, &behind(t)).ok_or_else(|| un(format!("the case .{name}")))?;
        let k = cs.iter().position(|c| c.0 == name).ok_or_else(|| un(format!("the case .{name}")))?;
        let mut o = vec![];
        for (i, (_, fs)) in cs.iter().enumerate() {
            let mut p = vec![];
            for (j, (n, ft)) in fs.iter().enumerate() {
                p.push(if i == k { let a = args.iter().find(|a| a.0.as_deref() == Some(n)).or(args.get(j)).ok_or("a part of a case")?; self.as_ty(&a.1, ft)? } else { self.nothing(ft)? });
            }
            o.push(p);
        }
        Ok(V::Case(self.g.i32(k as u32), o))
    }
    /// Some value of a type, for what is not there.
    fn nothing(&mut self, t: &Ty) -> R<V> {
        if let Some(m) = self.t(t) { return Ok(V::S(self.g.k(m, 0))); }
        if let Tk::A(n, x) = &*plain(t) { let n = crate::emit::types::array_len(self.p, n).ok_or("the length of an array")?; let v = self.nothing(x)?; return Ok(V::Rec(vec![v; n as usize])); }
        if let Some(fs) = self.fields(t) { return Ok(V::Rec(fs.iter().map(|f| self.nothing(&f.1)).collect::<R<_>>()?)); }
        Ok(V::Unit)
    }
    pub fn approx(&mut self, f: Fn1, n: N) -> N { let t = self.g.ty(n); self.g.mk(Op::Approx(f), t, &[n]) }
}
