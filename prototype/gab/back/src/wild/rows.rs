//! Loops over places that follow each other, as a compiler runs them with several passes at once: loads and stores
//! that move with the counter, numbers that are gathered, conditions inside, and all that rows have instructions for.
use super::*;

impl Maker {
    /// Only what rows have an instruction for, most of the time.
    fn lean(&mut self, t: T, deep: usize) -> N {
        let have: Vec<N> = self.all.iter().copied().filter(|n| self.g.ty(*n) == t).collect();
        if deep == 0 || self.d.one(4) {
            return if have.is_empty() || self.d.one(4) { self.number(t) } else { let k = have.len() - 1 - self.d.below(have.len().min(6)); have[k] };
        }
        let deep = deep - 1;
        let s = self.d.one(2);
        let two = |m: &mut Self, u: T| { let a = m.lean(u, deep); let b = m.lean(u, deep); (a, b) };
        let n = if t == T::B {
            let u = [T::I8, T::I16, T::I32, T::I64, T::F32, T::F64][self.d.below(6)];
            let (a, b) = two(self, u);
            let op = if u.float() { [Op::Flt, Op::Fle, Op::Feq][self.d.below(3)] } else if self.d.one(3) { Op::Eq } else { Op::Lt { s } };
            let one = self.mk(op, t, &[a, b]);
            if self.d.one(3) { let other = self.lean(t, deep); { let k = self.d.below(3); self.mk([Op::And, Op::Or, Op::Xor][k], t, &[one, other]) } } else { one }
        } else if t.float() {
            match self.d.below(12) {
                0..=2 => { let (a, b) = two(self, t); self.mk(Op::Fadd(Rnd::Near), t, &[a, b]) }
                3 | 4 => { let (a, b) = two(self, t); self.mk(Op::Fmul(Rnd::Near), t, &[a, b]) }
                5 => { let (a, b) = two(self, t); { let k = self.d.below(3); self.mk([Op::Fdiv(Rnd::Near), Op::Fmin, Op::Fmax][k], t, &[a, b]) } }
                6 | 7 => { let (a, b) = two(self, t); let c = self.lean(t, deep); self.mk(Op::Fma(Rnd::Near), t, &[a, b, c]) }
                8 | 9 => { let a = self.lean(t, deep); { let k = self.d.below(3); self.mk([Op::Fneg, Op::Fabs, Op::Fsqrt(Rnd::Near)][k], t, &[a]) } }
                10 => { let u = if t == T::F32 { T::I32 } else { T::I64 }; let a = self.lean(u, deep); let v = self.mk(Op::Bits, t, &[a]); self.plain(v) }
                _ => { let c = self.lean(T::B, deep); let (a, b) = two(self, t); self.mk(Op::Sel, t, &[c, a, b]) }
            }
        } else {
            match self.d.below(16) {
                0..=2 => { let (a, b) = two(self, t); self.add(a, b) }
                3 | 4 => { let (a, b) = two(self, t); self.mk(Op::Sub(X::Wraps), t, &[a, b]) }
                5 => { let (a, b) = two(self, t); self.mul(a, b) }
                6 | 7 => { let (a, b) = two(self, t); { let k = self.d.below(3); self.mk([Op::And, Op::Or, Op::Xor][k], t, &[a, b]) } }
                8 | 9 => {
                    let a = self.lean(t, deep);
                    let by = if self.d.one(3) { let v = self.lean(t, deep); let m = self.k(t, t.bits() as u64 - 1); self.most(Op::And, t, &[v, m], t.bits() as u64 - 1) } else { let k = self.d.below(t.bits() as usize) as u64; self.k(t, k) };
                    match self.d.below(3) { 0 => self.mk(Op::Shl, t, &[a, by]), k => self.mk(Op::Shr { s: k == 1 && t != T::I64 }, t, &[a, by]) }
                }
                10 => { let (a, b) = two(self, t); let op = if self.d.one(2) { Op::Min { s } } else { Op::Max { s } }; self.mk(op, t, &[a, b]) }
                11 | 12 => { let c = self.lean(T::B, deep); let (a, b) = two(self, t); self.mk(Op::Sel, t, &[c, a, b]) }
                13 | 14 => {
                    let u = [T::B, T::I8, T::I16, T::I32, T::I64][self.d.below(5)];
                    let a = self.lean(u, deep);
                    if u == t { a } else if u.bits() > t.bits() { self.mk(Op::Trunc, t, &[a]) } else if s && u != T::B { self.mk(Op::Sext, t, &[a]) } else { self.most(Op::Zext, t, &[a], self.top(a).min(u.mask())) }
                }
                _ => { let u = [T::I8, T::I64][self.d.below(2)]; let a = self.lean(u, deep); let n = self.most(Op::Popc, T::I32, &[a], u.bits() as u64); if t.bits() > 32 { self.most(Op::Zext, t, &[n], 64) } else if t.bits() < 32 { self.mk(Op::Trunc, t, &[n]) } else { n } }
            }
        };
        self.all.push(n);
        n
    }
    /// The place `from + i * size` for a counter `i`.
    fn follows(&mut self, from: N, i: N, size: u64) -> N {
        let x = self.long(i);
        let by = self.k(T::I64, size);
        let far = if self.d.one(3) && size > 1 { let k = self.k(T::I64, size.trailing_zeros() as u64); self.most(Op::Shl, T::I64, &[x, k], self.top(x) * size) } else { self.mul(x, by) };
        self.add(from, far)
    }
    pub(super) fn abreast(&mut self, b: B) -> B {
        let size_of = |t: T| t.bits() as u64 / 8;
        let whole = [T::I8, T::I16, T::I32, T::I32, T::I64, T::I64, T::F32, T::F64];
        let was = self.all.len();
        let writes: Vec<T> = (0..self.d.below(3)).map(|_| whole[self.d.below(8)]).collect();
        let reads: Vec<T> = (0..self.d.below(3) + if writes.is_empty() { 1 } else { 0 }).map(|_| whole[self.d.below(8)]).collect();
        // Each write has a quarter of the bytes of the lane.
        let room = writes.iter().map(|t| 128 / size_of(*t)).min().unwrap_or(100);
        let ct = [T::I32, T::I64][self.d.below(2)];
        let step = if self.d.one(8) { 2 } else { 1 };
        let count = if self.d.one(3) { let v = 1 + self.d.below(room as usize) as u64; self.k(ct, v) } else {
            let from = self.base(SMALL);
            let v = 8 * self.d.below(500) as u64; let k = self.k(T::I64, v);
            let a = self.add(from, k);
            let v = self.act(b, Op::Load { sp: Sp::Global, r: R[1] }, T::I64, &[a]);
            let most = if room >= 64 { 63 } else if room >= 32 { 31 } else { 15 };
            let m = self.k(T::I64, most);
            let v = self.most(Op::And, T::I64, &[v, m], most);
            if ct == T::I64 { v } else { self.most(Op::Trunc, ct, &[v], most) }
        };
        let most = self.top(count);
        let own = self.own(Sp::Global);
        let from = self.base(READ);
        let starts: Vec<N> = reads.iter().map(|_| { let v = 8 * self.d.below(300) as u64; let k = self.k(T::I64, v); self.add(from, k) }).collect();
        let places: Vec<N> = (0..writes.len()).map(|k| { let d = self.k(T::I64, 128 * k as u64); self.add(own, d) }).collect();
        // The loop: a test in front, then the passes with the test at their end.
        let (h, out) = (self.g.block(), self.g.block());
        let zero = self.k(ct, 0);
        let i = self.g.param(h, ct);
        self.keep(i, most.saturating_sub(1));
        if self.d.one(2) { self.g.rng[i as usize].1 = most.saturating_sub(1); }
        let gathered: Vec<(T, usize)> = (0..self.d.below(3) + if writes.is_empty() { 1 } else { 0 }).map(|_| ([T::I8, T::I16, T::I32, T::I64, T::I64][self.d.below(5)], self.d.below(8))).collect();
        let begins: Vec<N> = gathered.iter().map(|(t, _)| self.value(*t, 1)).collect();
        let olds: Vec<N> = gathered.iter().map(|(t, _)| { let p = self.g.param(h, *t); self.keep(p, u64::MAX); p }).collect();
        let lasts: Vec<N> = gathered.iter().map(|(t, _)| { let p = self.g.param(out, *t); self.keep(p, u64::MAX); p }).collect();
        let some = self.mk(Op::Lt { s: false }, T::B, &[zero, count]);
        let mut first = vec![zero];
        first.extend(&begins);
        self.g.b[b].t = Term::Br(some, Edge { to: h, a: first }, Edge { to: out, a: begins.clone() });
        let inside = self.all.len();
        if self.d.one(2) { self.all.push(i); }
        for (t, at) in reads.iter().zip(&starts) {
            let a = self.follows(*at, i, size_of(*t));
            let v = self.act(h, Op::Load { sp: Sp::Global, r: R[0] }, *t, &[a]);
            let v = self.plain(v);
            self.all.push(v);
        }
        let spots: Vec<N> = writes.iter().zip(&places).map(|(t, at)| self.follows(*at, i, size_of(*t))).collect();
        for (t, a) in writes.iter().zip(&spots) { if self.d.one(2) { let v = self.act(h, Op::Load { sp: Sp::Global, r: R[2] }, *t, &[*a]); let v = self.plain(v); self.all.push(v); } }
        for (t, a) in writes.iter().zip(&spots) { let v = self.lean(*t, 3); let v = self.plain(v); self.act(h, Op::Store { sp: Sp::Global, r: R[2] }, T::None, &[*a, v]); }
        // The sums, some of them only where a condition holds, as a choice or as a way of its own.
        let mut news = vec![];
        for ((t, k), old) in gathered.iter().zip(&olds) {
            let x = self.lean(*t, 2);
            let s = *k == 5;
            let op = match k { 0..=2 => Op::Add(X::Wraps), 3 => Op::And, 4 => Op::Or, 5 | 6 if *t != T::I64 => if self.d.one(2) { Op::Min { s } } else { Op::Max { s } }, _ => Op::Xor };
            let v = if self.d.one(2) { [*old, x] } else { [x, *old] };
            news.push(self.mk(op, *t, &v));
        }
        let mut e = h;
        if !news.is_empty() && self.d.one(3) {
            let c = self.lean(T::B, 2);
            if self.d.one(2) { news = news.iter().zip(&olds).map(|(n, o)| { let t = self.g.ty(*n); self.mk(Op::Sel, t, &[c, *n, *o]) }).collect(); } else {
                let (then, join) = (self.g.block(), self.g.block());
                let params: Vec<N> = gathered.iter().map(|(t, _)| { let p = self.g.param(join, *t); self.keep(p, u64::MAX); p }).collect();
                self.g.b[h].t = Term::Br(c, Edge { to: then, a: vec![] }, Edge { to: join, a: olds.clone() });
                self.g.b[then].t = Term::Jump(Edge { to: join, a: news });
                news = params;
                e = join;
            }
        }
        let by = self.k(ct, step);
        let next = self.most(Op::Add(X::U), ct, &[i, by], most.saturating_sub(1) + step);
        let more = self.mk(Op::Lt { s: false }, T::B, &[next, count]);
        let mut back = vec![next];
        back.extend(&news);
        self.g.b[e].t = Term::Br(more, Edge { to: h, a: back }, Edge { to: out, a: news });
        self.all.truncate(inside.max(was));
        self.all.extend(lasts);
        out
    }
}
