//! A whole function: from what holds at its entry to its clauses at each end.
use super::*;

/// The place that a parameter reaches at the call, for one that the body sets to another.
pub(super) fn given_as(st: &St, n: &str) -> Str {
    let own: Str = format!("{n}@").into();
    if st.env.contains_key(&own) { own } else { n.into() }
}
/// `.copies_exactly(y)` or `.reliable_memory` after `needs`: the name of the line.
fn line_of(c: &Ex) -> Option<Str> {
    match &c.k {
        K::Call(c) => line_of(&c.f),
        K::Dot(n) => Some(n.clone()),
        _ => None,
    }
}
impl Vc {
    /// A `&mut` parameter that the body sets to another place leaves the first one under a name of its own; the clauses
    /// speak about that.
    fn keep_borrows(&mut self, b: &Blk, st: &mut St) {
        let p = self.p.clone();
        let Some(sig) = p.d(self.d).sig.as_ref() else { return };
        let mods = self.sh.borrow_mut().sets.mods(&p, b);
        for (n, t) in sig.0.iter().filter(|x| is_mut(&x.1)) {
            if !matches!(mods.get(&vec![n.clone()]), Some(Some(t)) if matches!(&**t, Tk::R(..))) {
                continue;
            }
            let own: Str = format!("{n}@").into();
            let Some(v) = st.env.insert(n.clone(), Val::Ref(own.clone(), Rc::new(vec![]))) else { continue };
            st.env.insert(own.clone(), v);
            st.ty.insert(own, Some(t.clone()));
        }
    }
    pub fn run(&mut self) -> R<()> {
        let p = self.p.clone();
        let d = p.d(self.d);
        let sg = d.sig.clone().ok_or("signature")?;
        let mut st = St::new(d.m);
        let endless = d.on.as_ref().map_or(false, |o| {
            let mut r = false;
            if let K::Call(c) = &o.k {
                r = c.a.iter().any(|x| x.0.as_deref() == Some("endless"));
            }
            r
        });
        self.never = ntype(&sg.1) == "never" || endless;
        let mut gs = d.gens.clone();
        if let Some(i) = d.imp {
            if let Some((_, g)) = p.d(i).fns.iter().find(|x| x.0 == d.name) {
                gs.extend(p.d(*g).gens.iter().cloned());
            }
        }
        for (g, bs) in &gs {
            st.gb.insert(g.clone(), bs.clone());
            if bs.first().map_or(false, |b| is_int(b.split(' ').next().unwrap_or(""))) {
                let v = cst(&format!("gen:{g}"), Sort::Int);
                st.gen(g, v);
                self.entry.insert(v, Entry::Gen(g.clone()));
                self.fact(between(int(0), v, pow2(64)));
            }
            if super::value::int_kind(bs).is_some() {
                // The ends of the type a parameter stands for, with what every admitted type gives them.
                let bs = bs.clone();
                self.end_facts(g, &bs);
            }
        }
        self.top = st.clone();
        self.selected = self.clauses(self.d, "needs").iter().filter_map(line_of).collect();
        let cx = st.cx.clone();
        for (i, (n, t)) in sg.0.iter().enumerate() {
            let v = self.named(&some(t), n, &[], &cx);
            self.entries(&v, i, &mut vec![])?;
            st.env.insert(n.clone(), v);
            st.ty.insert(n.clone(), Some(deref(t)));
            if matches!(&**t, Tk::R(m, _) if &**m == "out") {
                self.empty(n, &mut st);
            }
        }
        for x in self.clauses(self.d, "range").into_iter().chain(self.clauses(self.d, "requires")) {
            let g = self.evb(&x, &mut st.clause())?;
            if !is_true(g) {
                st.pc.push(g);
            }
        }
        if of_group(d) {
            let alike = |n: &str| d.cl.iter().any(|(k, c)| &**k == "requires" && txt(c).contains(&format!("uniform({n}, .group)")));
            for (n, t) in &sg.0 {
                if is_mut(t) && alike(n) {
                    self.grouped.insert(n.clone(), n.to_string());
                }
            }
        }
        if let (Some(o), true) = (&d.on, on_grid(d)) {
            self.on_facts(o, &st)?;
        }
        if let Some(K::Call(c)) = d.on.as_ref().map(|o| &o.k) {
            if let (K::Id(n), Some((_, x))) = (&c.f.k, c.a.first()) {
                if &**n == "vertices" {
                    if let Some(v) = (0..p.decls_len()).find(|&qi| &*p.d(qi).name == "lane" && &*p.m(p.d(qi).m).name == "gabbro.core")
                    {
                        let n = self.at_int(x, &st)?;
                        let v = self.ent(v)?;
                        let us = Some(crate::vc::prog::named("usize"));
                        let i = self.field(&v, "index", &us, &cx, &None)?;
                        let i = self.int(&i)?;
                        self.fact(between(int(0), i, n));
                    }
                }
            }
        }
        // For the emitter: the conditions seeded here (clauses, type
        // ranges, grid and vertex bounds) hold at every place below: the
        // path conditions and the solver facts built while the parameters
        // were read (their type ends live only there).
        {
            let mut fs = vec![];
            for &t in &st.pc {
                fs.extend(facts_of(t));
            }
            for &t in &self.so.facts {
                if !matches!(node(t).op, Op::All(_)) {
                    fs.extend(facts_of(t));
                }
            }
            // The ends of a parameter's own type (`usize in 1 ..< 9`) ride
            // on its value, not in the conditions: read them as `rng` does.
            for (i, (_, t)) in sg.0.iter().enumerate() {
                let v = self.entry.iter().find(|(_, e)| matches!(e, Entry::Arg(j, at) if *j == i && at.is_empty())).map(|(t, _)| *t);
                let Some(v) = v else { continue };
                let cx = st.cx.clone();
                if let Ok(r) = self.rng(t, v, &cx) {
                    fs.extend(facts_of(r));
                }
            }
            if !fs.is_empty() {
                self.sh.borrow_mut().entry_facts.push((self.d, fs));
            }
        }
        let b = d.body.clone().ok_or("body")?;
        self.keep_borrows(&b, &mut st);
        self.top = st.clone();
        for mut q in self.block(&b, vec![st])? {
            self.leave(&mut q, d.line, None, None)?;
        }
        if !self.unroll {
            self.two()?;
        }
        Ok(())
    }
    /// the numbers that a parameter consists of, so that a condition over them can be said by the caller
    pub(super) fn entries(&mut self, v: &Val, i: usize, at: &mut Vec<Str>) -> R<()> {
        match v {
            Val::T(t) => {
                self.entry.insert(*t, Entry::Arg(i, at.clone()));
            }
            Val::Arr(a) => {
                if matches!(node(a.len).op, Op::Const(_)) && !self.entry.contains_key(&a.len) {
                    at.push("#len".into());
                    self.entry.insert(a.len, Entry::Arg(i, at.clone()));
                    at.pop();
                }
            }
            Val::Uni(u) => {
                at.push("#tag".into());
                self.entry.insert(u.tag, Entry::Arg(i, at.clone()));
                at.pop();
            }
            Val::Rec(r) if at.len() < 4 => {
                let ns: Vec<Str> = r.ft.iter().map(|x| x.0.clone()).collect();
                for n in ns {
                    let x = r.f(self, &n)?;
                    at.push(n);
                    self.entries(&x, i, at)?;
                    at.pop();
                }
            }
            _ => {}
        }
        Ok(())
    }
    pub(super) fn on_facts(&mut self, o: &Ex, st: &St) -> R<()> {
        let K::Call(c) = &o.k else { return Ok(()) };
        let p = self.p.clone();
        let us = Some(crate::vc::prog::named("usize"));
        let cx = st.cx.clone();
        let named = |n: &str, t: &str| obj(&format!("const:gabbro.core.{n}"), cx_ty(t, &p));
        let (ln, gr, sg) = (named("lane", "lane_id"), named("group", "group_id"), named("subgroup", "subgroup_id"));
        let mut ds = vec![];
        for (n, x) in &c.a {
            if n.is_none() {
                ds.push(self.at_int(x, st)?);
            }
        }
        let f = |vc: &mut Vc, o: &Val, n: &str| -> R<T> {
            let v = vc.field(o, n, &us, &cx, &None)?;
            vc.int(&v)
        };
        let mut tot = int(1);
        for (n, v) in places(ds.len()).iter().zip(&ds) {
            let x = f(self, &ln, n)?;
            self.fact(lt(x, *v));
        }
        ds.iter().for_each(|v| tot = mul(tot, *v));
        let ix = f(self, &ln, "index")?;
        self.fact(lt(ix, tot));
        let g = c.a.iter().find(|x| x.0.as_deref() == Some("group")).map(|x| x.1.clone());
        let mut gs = None;
        if let Some(g) = &g {
            match &g.k {
                K::Dot(_) => {}
                K::Arr(v) => {
                    let mut t = int(1);
                    for (n, x) in places(v.len()).iter().zip(v) {
                        // The group of a place, and with it the place in the group.
                        let s = self.at_int(x, st)?;
                        let (at, of) = (f(self, &ln, n)?, f(self, &gr, n)?);
                        self.fact(and(vec![le(mul(of, s), at), lt(at, add(mul(of, s), s))]));
                        t = mul(t, s);
                    }
                    gs = Some(t);
                }
                _ => gs = Some(self.at_int(g, st)?),
            }
        }
        let size = f(self, &gr, "size")?;
        let lane = f(self, &gr, "lane")?;
        if let Some(g) = gs {
            self.fact(eq(size, g));
        }
        self.fact(lt(lane, size));
        let (a, b) = (f(self, &sg, "lane")?, f(self, &sg, "size")?);
        self.fact(lt(a, b));
        let pr = f(self, &gr, "present")?;
        self.fact(and(vec![lt(lane, pr), le(pr, size)]));
        // The lanes of the groups before.
        let first = f(self, &gr, "first")?;
        if ds.len() == 1 {
            self.fact(le(add(first, pr), tot));
            self.fact(eq(ix, add(first, lane)));
            if let Some(g) = gs {
                let i = f(self, &gr, "index")?;
                self.fact(eq(first, mul(i, g)));
            }
        }
        Ok(())
    }
    /// no two lanes touch one place, one of them writing; group memory is read after it was written
    pub(super) fn two(&mut self) -> R<()> {
        if !self.touch.iter().any(|t| t.w) && self.gt.is_empty() {
            return Ok(());
        }
        let p = self.p.clone();
        let d = p.d(self.d);
        // What a kernel is given, all lanes have; of what another function is given, only what its header says.
        let params = &d.sig.as_ref().expect("signature").0;
        let alike = |n: &str| {
            let all = d.cl.iter().filter(|c| &*c.0 == "requires").map(|c| txt(&c.1)).collect::<String>();
            on_grid(d) || ["group", "grid"].iter().any(|s| all.contains(&format!("uniform({n}, .{s})")))
        };
        let keep: HashSet<Str> = params.iter().map(|x| x.0.clone()).filter(|n| alike(n)).collect();
        let own = params.iter().find(|x| ntype(&deref(&x.1)) == "group_id").map(|x| x.0.clone());
        let us = Some(crate::vc::prog::named("usize"));
        let cx = self.top.cx.clone();
        let keep2 = keep.clone();
        let mut mp: HashMap<T, T> = HashMap::default();
        let mut prime = move |t: T| {
            fn go(t: T, keep: &HashSet<Str>, m: &mut HashMap<T, T>) -> T {
                if let Some(r) = m.get(&t) {
                    return *r;
                }
                let n = node(t);
                let r = if let Op::Const(c) = &n.op {
                    let b = c.split(['.', '#', '[', '@', '|']).next().unwrap_or("");
                    if keep.contains(b)
                        || c.starts_with("when!")
                        || c.starts_with("gen:")
                        || c.starts_with("const:")
                            && !c.ends_with(".lane")
                            && !c.ends_with(".group")
                            && !c.ends_with(".subgroup")
                    {
                        t
                    } else {
                        cst(&format!("{c}'"), n.sort)
                    }
                } else if n.a.is_empty() {
                    t
                } else {
                    let a = n.a.iter().map(|x| go(*x, keep, m)).collect();
                    rebuild(&n, a)
                };
                m.insert(t, r);
                r
            }
            go(t, &keep, &mut mp)
        };
        let f = |vc: &mut Vc, n: &str, t: &str, k: &str| -> R<T> {
            let named = own.as_ref().filter(|_| n == "group").and_then(|g| vc.top.env.get(g).cloned());
            let o = named.unwrap_or_else(|| obj(&format!("const:gabbro.core.{n}"), cx_ty(t, &vc.p.clone())));
            let v = vc.field(&o, k, &us, &cx, &None)?;
            vc.int(&v)
        };
        let header: &[(Option<Str>, Ex)] = match d.on.as_ref().map(|o| &o.k) {
            Some(K::Call(c)) if on_grid(d) => &c.a,
            _ => &[],
        };
        let dims = header.iter().filter(|x| x.0.is_none()).count();
        let mut df = vec![];
        // One group is one place among the groups, in each dimension.
        let (mut one, mut around) = (vec![], vec![]);
        for (i, k) in places(dims).iter().enumerate() {
            let x = f(self, "lane", "lane_id", k)?;
            df.push(not(eq(x, prime(x))));
            let Some(K::Arr(sizes)) = header.iter().find(|x| x.0.as_deref() == Some("group")).map(|x| &x.1.k) else { continue };
            let extent = header.iter().filter(|x| x.0.is_none()).nth(i).ok_or("extent")?.1.clone();
            let top = self.top.clone();
            let (n, s) = (self.at_int(&extent, &top)?, self.at_int(&sizes[i], &top)?);
            let g = f(self, "group", "group_id", k)?;
            one.push(eq(g, prime(g)));
            around.push((x, mul(g, s), s, n));
        }
        let ix = f(self, "lane", "lane_id", "index")?;
        let differ = and(vec![if df.is_empty() { tru(true) } else { or(df) }, not(eq(ix, prime(ix)))]);
        let (lane, size, gi) = (
            f(self, "group", "group_id", "lane")?,
            f(self, "group", "group_id", "size")?,
            f(self, "group", "group_id", "index")?,
        );
        one.push(eq(gi, prime(gi)));
        let one = and(one);
        let facts = self.so.facts.clone();
        let mut so = Solver::new(self.so.limit, self.so.size);
        so.sums = self.so.sums.clone();
        for t in &facts {
            so.fact(*t);
            if !node(*t).quant {
                let q = prime(*t);
                so.fact(q);
            }
        }
        let touch = std::mem::take(&mut self.touch);
        let gt = std::mem::take(&mut self.gt);
        let out = |r: Ans| match r {
            Ans::Proved => Out::Proved,
            Ans::Refuted => Out::Refuted,
            _ => Out::Unknown,
        };
        for (i, a) in touch.iter().enumerate() {
            for b in &touch[i..] {
                if a.root != b.root || !(a.w || b.w) {
                    continue;
                }
                let mut pc = a.pc.clone();
                pc.extend(b.pc.iter().map(|t| prime(*t)));
                pc.push(if a.g && b.g && a.l == b.l { not(one) } else { differ });
                if a.g || b.g {
                    pc.push(eq(size, prime(size)));
                }
                for (x, y) in a.r.iter().zip(&b.r) {
                    if let (Some(x), Some(y)) = (x, y) {
                        pc.push(lt(x.0, prime(y.1)));
                        pc.push(lt(prime(y.0), x.1));
                    }
                }
                let r = so.prove(&pc, tru(false));
                self.note("lanes", a.l, out(r), format!("{} at {} and {}", a.root, a.l, b.l));
            }
        }
        for (i, a) in gt.iter().enumerate() {
            for b in &gt[i..] {
                if a.root != b.root || a.root.ends_with(" atomic") || !(a.w || b.w) || !self.meets(a.phase, b.phase) {
                    continue;
                }
                let mut pc = a.pc.clone();
                pc.extend(b.pc.iter().map(|t| prime(*t)));
                pc.extend([
                    not(eq(lane, prime(lane))),
                    differ,
                    eq(size, prime(size)),
                    lt(lane, size),
                    lt(prime(lane), size),
                    one,
                ]);
                if a.one && b.one && a.l == b.l {
                    continue;
                }
                let (ai, bi) = (a.i, prime(b.i));
                pc.push(match (a.rng, b.rng.map(|x| prime(x))) {
                    (None, None) => eq(ai, bi),
                    (Some(h), None) => between(ai, bi, h),
                    (None, Some(h)) => between(bi, ai, h),
                    (Some(g), Some(h)) => and(vec![lt(ai, h), lt(bi, g)]),
                });
                let r = so.prove(&pc, tru(false));
                self.note("lanes", a.l, out(r), format!("{} at {} and {}", a.root, a.l, b.l));
            }
            // An element of a part has contents, those of the array.
            if a.w || a.root.starts_with("part ") {
                continue;
            }
            let mut pc = a.pc.clone();
            let mut any = false;
            for b in &gt {
                if b.root != a.root || !b.w || b.phase >= a.phase {
                    continue;
                }
                any = true;
                // Another lane of the group: any with a place in it.
                let (mut m, mut v, mut zs) = (HashMap::default(), vec![], vec![]);
                for (x, low, s, n) in &around {
                    let z = bound(Sort::Int);
                    m.insert(*x, z);
                    v.extend([le(*low, z), lt(z, add(*low, *s)), lt(z, *n)]);
                    zs.push(z);
                }
                if around.is_empty() {
                    let z = bound(Sort::Int);
                    m.insert(lane, z);
                    m.insert(ix, add(mul(gi, size), z));
                    v.extend([le(int(0), z), lt(z, size)]);
                    zs.push(z);
                }
                let mut names = vec![];
                let mut seen = HashSet::default();
                b.pc.iter().chain([&b.i]).for_each(|t| unknowns(*t, &mut seen, &mut names));
                for c in names.into_iter().filter(|t| self.counters.contains(t)) {
                    let z = bound(Sort::Int);
                    m.insert(c, z);
                    zs.push(z);
                }
                for q in &b.pc {
                    if self.given.contains(q) && own_of_lane(replace(*q, &mut m), &keep2, dims > 1) {
                        continue;
                    }
                    let r = replace(*q, &mut m);
                    v.push(r);
                }
                let y = replace(b.i, &mut m);
                // What else tells lanes apart is unknown for the other one: then this is no write to rely on.
                let top = b.rng.map(|h| replace(h, &mut m));
                if v.iter().chain([&y]).chain(&top).any(|t| own_of_lane(*t, &keep2, dims > 1)) {
                    continue;
                }
                let hit = match top {
                    None => eq(y, a.i),
                    Some(h) => between(y, a.i, h),
                };
                if let Some(mut m) = solved(y, a.i, &zs, &around.iter().map(|x| x.1).collect::<Vec<_>>()) {
                    pc.push(imp(and(v.iter().map(|t| replace(*t, &mut m)).collect()), not(replace(hit, &mut m))));
                }
                pc.push(forall(zs, imp(and(v), not(hit))));
            }
            let r = if any { so.prove(&pc, tru(false)) } else { Ans::Refuted };
            self.note("unwritten", a.l, out(r), format!("{} read at {}", a.root, a.l));
        }
        Ok(())
    }
}

/// The names of a lane's place, the slowest first, as in a view.
fn places(dims: usize) -> &'static [&'static str] {
    match dims {
        2 => &["row", "column"],
        3 => &["plane", "row", "column"],
        _ => &[],
    }
}
/// The places of the lane that writes `target`: the index is a sum of them with constants, and the one with the largest
/// is found first, as a quotient; the rest goes to the others.
fn solved(index: T, target: T, places: &[T], low: &[T]) -> Option<HashMap<T, T>> {
    let n = node(index);
    // Places turned in a circle, `(z + k) % n`: the lane is `k` places before the target.
    if let (Op::Mod, [a, size], [z]) = (&n.op, &n.a[..], places) {
        let turned = sub(*a, *z);
        let mut seen = HashSet::default();
        let mut names = vec![];
        unknowns(turned, &mut seen, &mut names);
        if *a != *z && !names.contains(z) {
            return Some([(*z, rem(add(sub(target, turned), *size), *size))].into_iter().collect());
        }
    }
    let parts: Vec<T> = if matches!(n.op, Op::Add) { n.a.to_vec() } else { vec![index] };
    let (mut of, mut left) = (vec![], target);
    for p in parts {
        let q = node(p);
        let (c, x) = match (&q.op, &q.a[..]) {
            (Op::Mul, [c, x]) if small(*c).is_some() => (small(*c)?, *x),
            _ => (1, p),
        };
        let rest = matches!(node(x).op, Op::Mod);
        let x = if rest { node(x).a[0] } else { x };
        if let (true, Some(k)) = (c > 0, places.iter().position(|p| *p == x)) {
            of.push((c, x, if rest { low.get(k).copied() } else { None }));
        } else {
            left = sub(left, p);
        }
    }
    of.sort_by_key(|x| -x.0);
    let mut m = HashMap::default();
    for (c, x, low) in &of {
        let v = if *c == 1 { left } else { div(left, int(*c)) };
        m.insert(*x, low.map_or(v, |l| add(l, v)));
        left = if *c == 1 { int(0) } else { rem(left, int(*c)) };
    }
    (!of.is_empty() && m.len() == places.len()).then_some(m)
}
/// Does the formula speak of something that each lane has for itself?
fn own_of_lane(t: T, keep: &HashSet<Str>, more: bool) -> bool {
    let n = node(t);
    if let Op::Const(c) = &n.op {
        let b = c.split(['.', '#', '[', '@', '|']).next().unwrap_or("");
        let shared = keep.contains(b) || c.starts_with("when!") || c.starts_with("gen:");
        return !shared && (!c.starts_with("const:") || c.ends_with(".lane") || c.ends_with(".subgroup"));
    }
    more && matches!(&n.op, Op::App(f) if f.ends_with("lane")) || n.a.iter().any(|x| own_of_lane(*x, keep, more))
}
