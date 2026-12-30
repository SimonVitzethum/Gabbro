//! Loops: what holds before each pass, found among candidates or given, and what falls.
use super::*;
use std::collections::BTreeSet;

/// What a loop changes: all of it, of that what it lends for writing, and the names whose `&mut` moves.
pub(super) struct Changed {
    all: Mods,
    lent: Mods,
    moved: BTreeSet<Str>,
}
/// A borrow of a slice that a pass sets; its length stands among the numbers that change.
fn slice_set(t: &Option<Ty>) -> bool {
    matches!(t.as_deref(), Some(Tk::R(_, x)) if matches!(&**x, Tk::S(_)))
}
/// A term as another pass has it: what was made after `mark` gets another name.
fn other_pass(t: T, mark: u32, m: &mut HashMap<T, T>) -> T {
    if let Some(r) = m.get(&t) {
        return *r;
    }
    let n = node(t);
    let new = |c: &str| {
        let made = c.split('!').skip(1).filter_map(|s| {
            let digits: String = s.chars().take_while(char::is_ascii_digit).collect();
            digits.parse::<u32>().ok()
        });
        made.max().is_some_and(|x| x > mark)
    };
    let a: Vec<T> = n.a.iter().map(|x| other_pass(*x, mark, m)).collect();
    let r = match &n.op {
        Op::Const(c) if new(c) => cst(&format!("{c}'"), n.sort),
        Op::App(c) if new(c) => app(&format!("{c}'"), a, n.sort),
        _ if n.a.is_empty() => t,
        _ => rebuild(&n, a),
    };
    m.insert(t, r);
    r
}

impl Vc {
    pub(super) fn path_val(&mut self, st: &St, q: &[Str]) -> R<Val> {
        let mut v = self.look(&q[0], st)?;
        for x in &q[1..] {
            v = match &v {
                Val::Rec(r) if r.has(x) => r.f(self, x)?,
                _ => return bad(x.to_string()),
            };
        }
        Ok(v)
    }
    /// Is the value of a variable whole here: nothing in it is owed, or what its record owes holds.
    fn whole_here(&mut self, n: &Str, st: &St) -> R<bool> {
        let Ok(v) = self.look(n, st) else { return Ok(false) };
        if clean_here(&v, st) {
            return Ok(true);
        }
        let Val::Rec(r) = &v else { return Ok(false) };
        for (f, _) in r.ft.clone().iter() {
            if !clean_here(&r.f(self, f)?, st) {
                return Ok(false);
            }
        }
        let cx = st.cx.clone();
        let q = self.reached(r, st)?;
        let owed = and(self.invs(&q, &cx)?);
        let whole = self.prove(st, owed) == Ans::Proved;
        if whole {
            r.clean.asked(st);
        }
        Ok(whole)
    }
    /// The record at a field path, behind the borrows on the way to it.
    pub(super) fn path_rec(&mut self, st: &St, q: &[Str]) -> R<Rc<Rec>> {
        let mut v = self.look(&q[0], st)?;
        for x in &q[1..] {
            v = self.val(v, st)?;
            v = match &v {
                Val::Rec(r) if r.has(x) => r.f(self, x)?,
                _ => return bad(x.to_string()),
            };
        }
        match self.val(v, st)? {
            Val::Rec(r) => Ok(r),
            _ => bad("record"),
        }
    }
    pub(super) fn path_int(&mut self, st: &St, q: &[Str]) -> R<T> {
        let v = if q[0].starts_with('#') { st.env.get(&q[0]).cloned().ok_or("i")? } else { self.path_val(st, q)? };
        if let Val::Arr(a) = v { Ok(a.len) } else { self.int(&v) }
    }
    pub(super) fn at(&mut self, e: &Ex, st: &St) -> R<Val> {
        let mut s = st.clause();
        self.evv(e, &mut s)
    }
    pub(super) fn at_int(&mut self, e: &Ex, st: &St) -> R<T> {
        let v = self.at(e, st)?;
        self.int(&v)
    }
    pub(super) fn tag_of(&mut self, st: &St, q: &[Str]) -> R<Rc<Uni>> {
        if let Val::Uni(u) = self.path_val(st, q)? {
            Ok(u)
        } else {
            bad("tag")
        }
    }
    /// The number that the pass `i` of the loop stands for: a loop downwards counts its passes upwards all the same.
    fn place_of(x: &Loop, st: &St, i: T, hi: Option<T>) -> R<T> {
        let (true, Some(Val::T(lo))) = (x.down, st.env.get("#lo")) else { return Ok(i) };
        Ok(sub(add(*lo, hi.ok_or("end")?), add(i, int(1))))
    }
    pub(super) fn cands(&mut self, x: &Loop, st: &St, v: &Mods) -> Vec<Cand> {
        let mut r: Vec<Cand> = vec![];
        let mut roots: Vec<Str> = v.keys().map(|p| p[0].clone()).collect();
        roots.sort();
        roots.dedup();
        let isfor = &*x.kind == "for";
        for n in roots {
            // The invariants of the root and of the records in its fields: the head assumes them whole.
            let mut todo: Vec<(Vec<Str>, Val)> = vec![];
            let mut seen: HashSet<usize> = HashSet::default();
            if let Ok(v) = self.look(&n, st) {
                todo.push((vec![n.clone()], v));
            }
            while let Some((path, v)) = todo.pop() {
                let v = match self.val(v.clone(), st) {
                    Ok(v) => v,
                    Err(_) => continue,
                };
                let Val::Rec(q) = &v else { continue };
                if !seen.insert(ptr(&v)) {
                    continue;
                }
                let cx = self.top.cx.clone();
                let Ok(q) = self.reached(q, st) else { continue };
                for k in 0..self.invs(&q, &cx).map_or(0, |x| x.len()) {
                    let pth = path.clone();
                    r.push(Box::new(move |vc, s| {
                        let q = vc.path_rec(s, &pth)?;
                        let cx = vc.top.cx.clone();
                        let q = vc.reached(&q, s)?;
                        vc.invs(&q, &cx)?.get(k).copied().ok_or_else(|| "invariant".into())
                    }));
                }
                if path.len() < 4 {
                    for (f, _) in q.ft.iter() {
                        if let Ok(x) = q.f(self, f) {
                            let mut p2 = path.clone();
                            p2.push(f.clone());
                            todo.push((p2, x));
                        }
                    }
                }
            }
        }
        let ints: Vec<Path> = v
            .iter()
            .filter(|(p, t)| (int_of(t).is_some() || slice_set(t)) && !p.iter().any(|x| &**x == "[]"))
            .map(|x| x.0.clone())
            .collect();
        let filled = |p: &Path| Some(super::written::mark(&p[0])).filter(|m| st.env.contains_key(m)).map(|m| vec![m]);
        let mut ints = ints;
        ints.extend(v.keys().filter_map(filled).collect::<BTreeSet<Path>>());
        let mut ts: Vec<(String, Rc<dyn Fn(&mut Vc, &St) -> R<T>>)> = vec![];
        for q in &ints {
            if let Ok(v0) = self.path_int(st, q) {
                ts.push((format!("init {}", q.join(".")), Rc::new(move |_, _| Ok(v0))));
            }
        }
        fn ops(e: &Ex, o: &mut Vec<Ex>) {
            if let K::Bin(k, a, b) = &e.k {
                if matches!(&**k, "&&" | "||") {
                    ops(a, o);
                    ops(b, o);
                } else if matches!(&**k, "<" | "<=" | ">" | ">=" | "==" | "!=") {
                    o.push(a.clone());
                    o.push(b.clone());
                }
            }
        }
        let mut es = vec![];
        if let Some(c) = &x.c {
            ops(c, &mut es);
        }
        if let Some(K::Rng(_, a, b)) = x.src.as_ref().map(|s| &s.k) {
            es.push(a.clone());
            es.push(b.clone());
        }
        for y in es {
            ts.push((txt(&y), Rc::new(move |vc, s| vc.at_int(&y, s))));
        }
        // A remainder by a constant stands between 0 and the constant in every pass.
        let mut mods_k: Vec<i64> = vec![];
        walk(&x.b, &mut |a| {
            if let At::E(e) = a {
                if let K::Bin(o, _, b) = &e.k {
                    if &**o == "%" {
                        if let K::Lit(_, s, _) = &b.k {
                            if let Ok(k) = s.parse::<i64>() {
                                if k > 0 && !mods_k.contains(&k) {
                                    mods_k.push(k);
                                }
                            }
                        }
                    }
                }
            }
        });
        for &k in &mods_k {
            ts.push((format!("{k}"), Rc::new(move |_, _| Ok(int(k)))));
        }
        let mut ix = idxs(&x.b);
        if let Some(c) = &x.c {
            idxs_e(c, &mut ix);
        }
        for z in ix {
            if let K::Idx(a, i) = &z.k {
                let a = a.clone();
                if let Some(q) = ints.iter().find(|q| q.join(".") == txt(i)).cloned() {
                    let a = a.clone();
                    r.push(Box::new(move |vc, s| match vc.at(&a, s)? {
                        Val::Arr(v) => Ok(lt(vc.path_int(s, &q)?, v.len)),
                        _ => bad("array"),
                    }));
                }
                ts.push((
                    format!("{}.len", txt(&a)),
                    Rc::new(move |vc, s| if let Val::Arr(v) = vc.at(&a, s)? { Ok(v.len) } else { bad("array") }),
                ));
            }
        }
        let mut seen = HashSet::default();
        ts.retain(|t| seen.insert(t.0.clone()));
        for q in &ints {
            for (n, f) in &ts {
                if *n == q.join(".") {
                    continue;
                }
                let (q1, f1, q2, f2) = (q.clone(), f.clone(), q.clone(), f.clone());
                r.push(Box::new(move |vc, s| Ok(le(vc.path_int(s, &q1)?, f1(vc, s)?))));
                r.push(Box::new(move |vc, s| Ok(le(f2(vc, s)?, vc.path_int(s, &q2)?))));
            }
        }
        // A remainder by a constant is strictly below the constant in every pass.
        for q in &ints {
            for &k in &mods_k {
                let (q1, k1) = (q.clone(), k);
                r.push(Box::new(move |vc, s| Ok(lt(vc.path_int(s, &q1)?, int(k1)))));
            }
        }
        let mut vs = ints.clone();
        let named = isfor && matches!(x.v, Some(Bd::V(_)));
        let down = x.down;
        if named {
            vs.push(vec!["#i".into()]);
        }
        for (i, a) in vs.iter().enumerate() {
            for b in &vs[i + 1..] {
                let (Ok(x), Ok(y)) = (self.path_int(st, a), self.path_int(st, b)) else { continue };
                let d0 = sub(x, y);
                let (a, b) = (a.clone(), b.clone());
                r.push(Box::new(move |vc, s| Ok(eq(sub(vc.path_int(s, &a)?, vc.path_int(s, &b)?), d0))));
            }
        }
        if named {
            for q in v.keys() {
                let Some(k) = q.iter().position(|x| &**x == "[]") else { continue };
                let ap = q[..k].to_vec();
                let Ok(Val::Arr(a0)) = self.path_val(st, &ap) else { continue };
                let ap2 = ap.clone();
                r.push(Box::new(move |vc, s| {
                    let Val::Arr(a) = vc.path_val(s, &ap)? else { return bad("array") };
                    let j = bound(Sort::Int);
                    vc.bound.push(j);
                    let g = (|| {
                        let (x, y) = (a.get(vc, j)?, a0.get(vc, j)?);
                        vc.eq(&x, &y, 0)
                    })();
                    vc.bound.pop();
                    let i = vc.path_int(s, &["#i".into()])?;
                    let left = match (down, s.env.get("#lo"), s.env.get("#hi")) {
                        (true, Some(Val::T(lo)), Some(Val::T(hi))) => between(int(0), j, sub(add(*lo, *hi), i)),
                        _ => between(i, j, a0.len),
                    };
                    Ok(forall(vec![j], imp(left, g?)))
                }));
                r.push(Box::new(move |vc, s| {
                    let Val::Arr(a) = vc.path_val(s, &ap2)? else { return bad("array") };
                    let j = bound(Sort::Int);
                    vc.bound.push(j);
                    let v = a.get(vc, j);
                    vc.bound.pop();
                    let Val::Uni(u) = v? else { return bad("none") };
                    let i = vc.path_int(s, &["#i".into()])?;
                    let Some(Val::T(lo)) = s.env.get("#lo") else { return bad("none") };
                    let done = match (down, s.env.get("#hi")) {
                        (true, Some(Val::T(hi))) => between(sub(add(*lo, *hi), i), j, *hi),
                        _ => between(*lo, j, i),
                    };
                    Ok(forall(vec![j], imp(done, eq(u.tag, int(1)))))
                }));
            }
        }
        for q in v.keys() {
            if let Ok(u) = self.tag_of(st, q) {
                let n = u.ty.as_ref().and_then(tdecl).map_or(0, |d| self.p.d(d).cases.len());
                for c in 0..n {
                    let q = q.clone();
                    r.push(Box::new(move |vc, s| Ok(eq(vc.tag_of(s, &q)?.tag, int(c as i64)))));
                }
            }
        }
        if isfor {
            let p = self.p.clone();
            let sums = summands(&p, &x.b, &mut |y| self.known_step(y, v, st));
            for (q, (least, most)) in sums {
                let Ok(v0) = self.path_int(st, &q) else { continue };
                let passes = |s: &St| match (s.env.get("#i"), s.env.get("#lo")) {
                    (Some(Val::T(i)), Some(Val::T(lo))) => Ok(sub(*i, *lo)),
                    _ => bad("passes"),
                };
                let q2 = q.clone();
                r.push(Box::new(move |vc, s| Ok(le(vc.path_int(s, &q)?, add(v0, mul(most, passes(s)?))))));
                r.push(Box::new(move |vc, s| Ok(le(add(v0, mul(least, passes(s)?)), vc.path_int(s, &q2)?))));
            }
        }
        // What the function promises of its places: a loop that keeps it need not say so again.
        let roots: HashSet<&Str> = v.keys().map(|q| &q[0]).collect();
        for k in ["ensures", "ensures else"] {
            for x in self.clauses(self.d, k) {
                let text = txt(&x);
                let said: Vec<&str> = text.split(|c: char| !c.is_alphanumeric() && c != '_').collect();
                if ["result", "error", "written"].iter().any(|n| said.contains(n)) {
                    continue;
                }
                let top = self.top.clone();
                let mut own = said.iter().filter(|n| top.env.contains_key(**n)).map(|n| super::whole::given_as(st, n));
                if own.any(|n| roots.contains(&n)) {
                    r.push(Box::new(move |vc, s| vc.promised(&x, s)));
                }
            }
        }
        r
    }
    /// An `ensures` of the function, read as if it returned here.
    fn promised(&mut self, x: &Ex, st: &St) -> R<T> {
        let p = self.p.clone();
        let Some(sg) = p.d(self.d).sig.as_ref() else { return bad("signature") };
        let mut t = St::new(p.d(self.d).m);
        t.cx.gen = self.top.cx.gen.clone();
        t.clause = true;
        t.old = Some(Rc::new(self.top.clause()));
        for (n, ty) in &sg.0 {
            let v = if is_mut(ty) { self.look(&super::whole::given_as(st, n), st)? } else { self.top.env[n].clone() };
            t.env.insert(n.clone(), v);
        }
        self.evb(x, &mut t)
    }
    pub(super) fn head(&mut self, x: &Loop, st: &St, v: &Changed, lo: Option<T>, hi: Option<T>, act: &[&Cand]) -> R<St> {
        let mut h = st.clone();
        for (q, t) in &v.all {
            let w = h.env.get(&q[0]).cloned().ok_or("root")?;
            self.reached_changed(&w, &q[1..], &mut h)?;
            let n = if let (1, Some(Tk::R(..))) = (q.len(), t.as_deref()) {
                self.fresh(t, &h.cx.clone())
            } else if let Val::Ref(..) = &w {
                continue;
            } else if q.len() > 1 {
                self.havocp(&w, &q[1..], &h)?
            } else {
                let t = h.ty.get(&q[0]).cloned().flatten().or_else(|| t.clone());
                self.havoc(&w, &t)?
            };
            h.env.insert(q[0].clone(), n);
            let own = super::written::mark(&q[0]).to_string();
            let fronts: Vec<Str> = h
                .env
                .keys()
                .filter(|k| &***k == own.as_str() || k.starts_with(&format!("{own}.")))
                .cloned()
                .collect();
            for m in fronts {
                let w = fresh("w", Sort::Int);
                h.pc.push(le(int(0), w));
                h.env.insert(m, Val::T(w));
            }
        }
        if let (Some(lo), Some(hi)) = (lo, hi) {
            let i = fresh("i", Sort::Int);
            self.counted.insert(i);
            h.env.insert("#i".into(), Val::T(i));
            h.pc.push(le(lo, i));
            h.pc.push(or(vec![le(i, hi), eq(i, lo)]));
            if let Some(n) = counter(x) {
                let at = Self::place_of(x, &h, i, Some(hi))?;
                h.env.insert(n.clone(), Val::T(at));
            }
        }
        for (k, c) in &x.cl {
            if &**k == "invariant" {
                let g = self.evb(c, &mut h.clause())?;
                h.pc.push(g);
            }
        }
        for c in act {
            if let Ok(g) = c(self, &h) {
                if !is_true(g) {
                    h.pc.push(g);
                }
            }
        }
        // A `&mut` that was set in an earlier pass still writes to what is lent in the loop: nothing is kept of that.
        for q in v.lent.keys() {
            let w = st.env.get(&q[0]).cloned().ok_or("root")?;
            self.reached_changed(&w, &q[1..], &mut h)?;
            if !matches!(w, Val::Ref(..)) && (q.len() > 1 || !v.moved.contains(&q[0])) {
                let w = h.env.get(&q[0]).cloned().ok_or("root")?;
                let n = self.havocp(&w, &q[1..], &h)?;
                h.env.insert(q[0].clone(), n);
            }
        }
        for n in &v.moved {
            let w = st.env.get(n).cloned().ok_or("root")?;
            self.reached_changed(&w, &[], &mut h)?;
        }
        Ok(h)
    }
    /// Forgets what a value reaches: the place of a borrow, and those behind the `&mut` parts of a record.
    fn reached_changed(&mut self, w: &Val, rest: &[Str], h: &mut St) -> R<()> {
        let mut written = vec![];
        self.parts_written(w, 0, &mut written)?;
        self.forget(&written, h)?;
        if let Val::Ref(r, c) = w {
            let (r, c) = &self.behind(h, r, c)?;
            let inner = self.getp(h, r, c)?;
            let mut written = vec![];
            self.parts_written(&inner, 0, &mut written)?;
            self.forget(&written, h)?;
            let mut k: Path = c.iter().map(|s| if let Step::F(f) = s { f.clone() } else { "[]".into() }).collect();
            k.extend(rest.iter().cloned());
            let b = h.env.get(r).cloned().ok_or("root")?;
            let n = if k.is_empty() {
                let t = h.ty.get(r).cloned().flatten();
                self.havoc(&b, &t)?
            } else {
                self.havocp(&b, &k, h)?
            };
            h.env.insert(r.clone(), n);
        }
        Ok(())
    }
    /// The value at a changed path, behind the borrows on the way to it.
    fn written_at(&mut self, st: &St, q: &[Str]) -> R<Val> {
        let mut v = st.env.get(&q[0]).cloned().ok_or("root")?;
        for x in &q[1..] {
            v = match self.val(v, &mut st.clone())? {
                Val::Rec(r) if r.has(x) => r.f(self, x)?,
                _ => return bad(x.to_string()),
            };
        }
        Ok(v)
    }
    /// What the passes of a loop change, and which `&mut` they move to another place.
    fn changed(&mut self, x: &Loop, all: Mods, st: &St) -> R<Changed> {
        let p = self.p.clone();
        let mut moved = BTreeSet::new();
        for (q, t) in &all {
            let mut parts = vec![];
            // Only what holds a `&mut` itself, not what lies behind one, can hold another one afterwards.
            match self.written_at(st, q) {
                Ok(at) => self.parts_written(&at, 0, &mut parts)?,
                _ => self.parts_written(st.env.get(&q[0]).ok_or("root")?, 0, &mut parts)?,
            }
            let holds = |t: &Ty| matches!(&**t, Tk::R(..) | Tk::N(..) | Tk::Tup(..)) && !targets(&p, t, 0).is_empty();
            if !parts.is_empty() || t.as_ref().is_some_and(holds) {
                moved.insert(q[0].clone());
            }
        }
        let mut lent = if moved.is_empty() { Mods::new() } else { self.sh.borrow_mut().sets.lent(&p, &x.b) };
        lent.retain(|q, _| all.keys().any(|k| k[0] == q[0]));
        Ok(Changed { all, lent, moved })
    }
    pub(super) fn pass(
        &mut self,
        x: &Loop,
        l: i64,
        mut h: St,
        hi: Option<T>,
        arr: &Option<Rc<Arr>>,
        bounded: bool,
        owed: &[Str],
    ) -> R<(Vec<St>, Vec<St>, Option<St>)> {
        let isfor = &*x.kind == "for";
        let rng = matches!(x.src.as_ref().map(|s| &s.k), Some(K::Rng(..)));
        if isfor {
            let Some(Val::T(i)) = h.env.get("#i").cloned() else { return bad("i") };
            h.pc.push(lt(i, hi.ok_or("end")?));
            let i = Self::place_of(x, &h, i, hi)?;
            let v = x.v.as_ref().ok_or("variable")?;
            if !rng {
                let s = x.src.as_ref().ok_or("source")?;
                if let Some(a) = arr {
                    let cur = if matches!(s.k, K::Call(_)) { Val::Arr(a.clone()) } else { self.evv(s, &mut h)? };
                    let c = if let Val::Arr(c) = &cur { c.clone() } else { a.clone() };
                    let w = if matches!(s.ty.as_deref(), Some(Tk::R(m, _)) if &**m == "mut") {
                        let y = if let K::Un(_, y) = &s.k { y } else { s };
                        match self.place(y, &mut h)? {
                            Some((r, mut c)) => {
                                c.push(Step::I(i));
                                Val::Ref(r, Rc::new(c))
                            }
                            None => c.get(self, i)?,
                        }
                    } else {
                        c.get(self, i)?
                    };
                    self.bind(v, w, &mut h, &None)?;
                } else {
                    let plain = x.each.as_ref().and_then(|t| match &**t {
                        Tk::R(m, t) => m.is_empty().then(|| t.clone()),
                        _ => Some(t.clone()),
                    });
                    let u = if plain.is_some() { self.fresh(&plain, &h.cx.clone()) } else { self.unknown() };
                    self.bind(v, u, &mut h, &None)?;
                }
            }
        }
        let mut exit = None;
        let begin = h.clone();
        if let Some(c) = &x.c {
            let c = self.evb(c, &mut h)?;
            let mut e = h.clone();
            e.pc.push(not(c));
            exit = Some(e);
            h.pc.push(c);
        }
        let s0 = self.phase;
        self.loops.push(LoopSt {
            defers: self.defers.len(),
            label: x.label.clone(),
            brk: vec![],
            cont: vec![],
            bp: vec![],
            cp: vec![],
            owed: owed.to_vec(),
        });
        
        let ms = if self.q == 0 && !isfor && !bounded { self.measures(x, &begin)? } else { None };
        let (i, ends) = (h.env.get("#i").cloned(), self.ends.len());
        let r = self.block(&x.b, vec![h]);
        let lp = self.loops.pop().expect("loop");
        if let (true, Some(Val::T(i))) = (isfor && lp.brk.is_empty() && self.ends.len() == ends, i) {
            // Every number of the range has its pass.
            self.counters.insert(i);
        }
        {
            let e = self.phase;
            for q in lp.cp.iter().chain([&e]) {
                self.edges.push((*q, s0));
            }
            if e != s0 || lp.bp.iter().any(|q| *q != s0) {
                let mut v = lp.bp.clone();
                v.push(s0);
                self.fork(&v);
            }
        }
        let mut nx = r?;
        nx.extend(lp.cont);
        // What the head assumes whole is owed at the end of the pass, on each way.
        for q in &mut nx {
            for name in owed {
                if q.env.contains_key(name) {
                    let v = self.look(name, q)?;
                    self.check_inv(&v, q, l, "at the end of a pass")?;
                }
            }
        }
        nx = self.join(nx.into_iter().map(|s| (None, s)).collect())?;
        if let Some(m) = ms {
            self.measure(m, &nx, l);
        }
        if isfor {
            for q in &mut nx {
                let Some(Val::T(i)) = q.env.get("#i").cloned() else { return bad("i") };
                let i = add(i, int(1));
                q.env.insert("#i".into(), Val::T(i));
                if let Some(n) = counter(x) {
                    let at = Self::place_of(x, q, i, hi)?;
                    q.env.insert(n.clone(), Val::T(at));
                }
            }
        }
        Ok((nx, lp.brk, exit))
    }
    pub(super) fn looped(&mut self, x: &Loop, l: i64, mut st: St) -> R<Vec<St>> {
        let p = self.p.clone();
        let mut v = self.sh.borrow_mut().sets.mods(&p, &x.b);
        let isfor = &*x.kind == "for";
        let rng = matches!(x.src.as_ref().map(|s| &s.k), Some(K::Rng(..)));
        if let (true, false, Some(s)) = (isfor, rng, &x.src) {
            if matches!(s.ty.as_deref(), Some(Tk::R(m, _)) if &**m == "mut") {
                if let Some(mut q) = path(s) {
                    q.push("[]".into());
                    v.insert(q, None);
                }
            }
        }
        let locs: HashSet<Str> = st.env.keys().cloned().collect();
        v.retain(|q, _| locs.contains(&q[0]));
        let changed = self.changed(x, v.clone(), &st)?;
        // Owed at the end of a pass: every root the pass touches. A root already
        // broken at the entry keeps its obligation: the pass begins again from
        // it, so what stands at the end of one pass is what the next pass reads.
        let mut owed: Vec<Str> = vec![];
        for q in changed.all.keys().chain(changed.lent.keys()) {
            let whole = changed.all.keys().chain(changed.lent.keys()).any(|x| x.len() == 1 && x[0] == q[0]);
            // The head takes a value that a pass replaces as whole, so it is whole before the first pass too.
            if whole && !owed.contains(&q[0]) {
                if let Ok(v) = self.look(&q[0], &st) {
                    self.check_inv(&v, &mut st, l, "at the start of a loop")?;
                }
            }
            let _ = self.whole_here(&q[0], &st)?;
            if !owed.contains(&q[0]) {
                owed.push(q[0].clone());
            }
        }
        for n in &changed.moved {
            if !owed.contains(n) {
                owed.push(n.clone());
            }
        }
        let outer = (st.env.get("#i").cloned(), st.env.get("#lo").cloned(), st.env.get("#hi").cloned());
        let (mut lo, mut hi, mut arr) = (None, None, None);
        if isfor {
            let s = x.src.as_ref().ok_or("source")?;
            let (a, b) = if rng {
                self.part(s, &mut st)?
            } else {
                self.whole(s, &mut st)?;
                match self.evv(s, &mut st)? {
                    Val::Arr(a) => {
                        let n = a.len;
                        arr = Some(a);
                        (int(0), n)
                    }
                    _ => {
                        let n = fresh("n", Sort::Int);
                        self.fact(le(int(0), n));
                        // `left` is a `usize` that every pass makes smaller.
                        self.fact(le(n, word::limits(64, false).1));
                        (int(0), n)
                    }
                }
            };
            lo = Some(a);
            hi = Some(b);
            if rng {
                // The counter counts in the type of its ends, so each end must lie in it. The step
                // itself is no operation of that type: the expansion breaks before it at the last
                // pass (section 22.9), so the largest end may stand in an inclusive range.
                if let K::Rng(op, ae, be) = &s.k {
                    let sym = self.sym_ends(&ae.ty, &st).or_else(|| self.sym_ends(&be.ty, &st));
                    let ends = sym.clone().or_else(|| self.ends_of(&ae.ty, &st)).or_else(|| self.ends_of(&be.ty, &st));
                    if let Some(ends) = ends {
                        // An end already of the counter type stands in it by its own facts; a literal
                        // or a parameter end is asked.
                        let counter = int_of(&ae.ty).or_else(|| int_of(&be.ty));
                        let need = |e: &Ex, counter: &Option<Str>| {
                            sym.is_some() || (counter.is_some() && int_of(&e.ty) != *counter)
                        };
                        let b_end = if &**op == "..=" { sub(b, int(1)) } else { b };
                        if need(ae, &counter) {
                            self.ob(&mut st, "overflow", l, and(vec![le(ends.0, a), le(a, ends.1)]), txt(s));
                        }
                        if need(be, &counter) {
                            self.ob(&mut st, "overflow", l, and(vec![le(ends.0, b_end), le(b_end, ends.1)]), txt(s));
                        }
                    }
                }
            }
            st.env.insert("#i".into(), Val::T(a));
            st.env.insert("#lo".into(), Val::T(a));
            st.env.insert("#hi".into(), Val::T(b));
            if let Some(n) = counter(x) {
                let at = Self::place_of(x, &st, a, hi)?;
                st.env.insert(n.clone(), Val::T(at));
                st.ty.insert(n.clone(), None);
            }
        }
        let bounded = x.cl.iter().any(|c| &*c.0 == "bounded");
        let mut out;
        if self.unroll && self.q == 0 {
            // A literal bound of at most 16 passes is unrolled whole: every
            // way reaches its exit, its break or its used-up passes, so the
            // exploration is complete for this loop.
            let full = if bounded && !isfor { bound_lit(x) } else { None };
            if full.is_none() {
                self.full_unroll = false;
            }
            let mut cur = vec![st];
            out = vec![];
            for _ in 0..full.unwrap_or(3) {
                let mut nx = vec![];
                for h in cur {
                    if isfor {
                        let mut q = h.clone();
                        let Some(Val::T(i)) = q.env.get("#i").cloned() else { return bad("i") };
                        q.pc.push(le(hi.expect("end"), i));
                        out.push(q);
                    }
                    let (n, b, e) = self.pass(x, l, h, hi, &arr, bounded, &owed)?;
                    out.extend(b);
                    out.extend(e);
                    nx.extend(n);
                }
                cur = nx;
            }
            if let (true, Some(e)) = (bounded, &x.e) {
                // At the next head the condition is asked first: where it is
                // false the loop exits without the else, and where it holds
                // with the passes used up the else block runs (SYNTAX 9.3).
                // Split the remaining states both ways.
                let mut els = vec![];
                for mut q in cur {
                    if let Some(c) = &x.c {
                        if !bound_zero(x) {
                            let cv = self.evb(c, &mut q)?;
                            let mut qx = q.clone();
                            qx.pc.push(not(cv));
                            out.push(qx);
                            q.pc.push(cv);
                        }
                    }
                    els.push(q);
                }
                let r = self.block(e, els)?;
                out.extend(r);
            }
        } else {
            self.full_unroll = false;
            for (k, c) in &x.cl {
                if &**k == "bounded" {
                    self.ev(c, &mut st)?;
                }
            }
            for (k, c) in &x.cl {
                if &**k == "invariant" {
                    let g = self.evb(c, &mut st.clause())?;
                    self.ob_of(c, &mut st, "loop start", l, g, txt(c));
                }
            }
            let cand = self.cands(x, &st, &v);
            // A candidate is a guess: a tenth of the steps of a clause is what it may cost.
            let of_clause = self.so.limit;
            self.so.limit = of_clause / 10;
            let mut act: Vec<&Cand> = vec![];
            for c in &cand {
                if let Ok(g) = c(self, &st) {
                    if self.prove(&st, g) == Ans::Proved {
                        act.push(c);
                    }
                }
            }
            self.q += 1;
            let r = (|| -> R<()> {
                for _ in 0..12 {
                    if act.is_empty() {
                        break;
                    }
                    let h = self.head(x, &st, &changed, lo, hi, &act)?;
                    let (nx, _, _) = self.pass(x, l, h, hi, &arr, bounded, &owed)?;
                    let n = act.len();
                    let mut keep = vec![];
                    for c in act.drain(..) {
                        let mut ok = true;
                        for q in &nx {
                            match c(self, q) {
                                Ok(g) if self.prove(q, g) == Ans::Proved => {}
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok {
                            keep.push(c);
                        }
                    }
                    act = keep;
                    if act.len() == n {
                        break;
                    }
                }
                Ok(())
            })();
            self.q -= 1;
            self.so.limit = of_clause;
            r?;
            let mark = number();
            let h = self.head(x, &st, &changed, lo, hi, &act)?;
            let at = h.env.get("#i").cloned();
            if x.meets != Meets::None {
                self.passes.push(Passes { meets: x.meets, outside: locs.clone(), did: vec![] });
            }
            let r = self.pass(x, l, h, hi, &arr, bounded, &owed);
            if x.meets != Meets::None {
                let f = self.passes.pop().expect("a loop");
                self.meet(f, mark, if let Some(Val::T(i)) = at { Some(i) } else { None });
            }
            let (mut nx, brk, exit) = r?;
            for q in &mut nx {
                for (k, c) in &x.cl {
                    if &**k == "invariant" {
                        let g = self.evb(c, &mut q.clause())?;
                        self.ob_of(c, q, "loop pass", l, g, txt(c));
                    }
                }
            }
            out = brk;
            out.extend(exit);
            if let (Some(lo), Some(hi)) = (lo, hi) {
                let mut h = self.head(x, &st, &changed, Some(lo), Some(hi), &act)?;
                let Some(Val::T(i)) = h.env.get("#i").cloned() else { return bad("i") };
                h.pc.push(eq(i, ite(le(lo, hi), hi, lo)));
                // Every lane that comes behind the loop has these: no condition of what follows.
                self.given.extend(h.pc[st.pc.len()..].iter().copied());
                out.push(h);
            }
            if let (true, Some(e)) = (bounded, &x.e) {
                let mut h = self.head(x, &st, &changed, lo, hi, &act)?;
                if let Some(c) = &x.c {
                    if !bound_zero(x) {
                        let cv = self.evb(c, &mut h)?;
                        h.pc.push(cv);
                    }
                }
                let r = self.block(e, vec![h])?;
                out.extend(r);
            }
        }
        for q in &mut out {
            for (n, o) in [("#i", &outer.0), ("#lo", &outer.1), ("#hi", &outer.2)] {
                match o {
                    Some(v) => {
                        q.env.insert(n.into(), v.clone());
                    }
                    None => {
                        q.env.remove(n);
                    }
                }
            }
            q.env.retain(|k, _| locs.contains(k));
        }
        Ok(out)
    }
    /// No two passes that run at the same time touch one place, one of them writing.
    fn meet(&mut self, f: Passes, mark: u32, at: Option<T>) {
        if !f.did.iter().any(|t| t.3) {
            return;
        }
        // What was made in the pass is another thing in the other one.
        let mut mp: HashMap<T, T> = HashMap::default();
        let mut prime = move |t: T| other_pass(t, mark, &mut mp);
        let facts = self.so.facts.clone();
        let mut so = Solver::new(self.so.limit, self.so.size);
        so.sums = self.so.sums.clone();
        for t in &facts {
            so.fact(*t);
            if !node(*t).quant {
                so.fact(prime(*t));
            }
        }
        let first = f.did.iter().position(|t| t.3).expect("a write");
        let kind = if f.meets == Meets::Jobs { "jobs" } else { "lanes" };
        for (n, a) in f.did.iter().enumerate() {
            for (m, b) in f.did.iter().enumerate() {
                if a.0 != b.0 || !(a.3 || b.3) {
                    continue;
                }
                // `a` in one pass, `b` in another; in lanes `a` in the earlier one.
                let (among, inside) = match f.meets {
                    Meets::Lanes if !a.3 && n < first => (false, false),
                    Meets::Lanes => (true, false),
                    Meets::Jobs => (n <= m, n < m),
                    _ => (n <= m, false),
                };
                let mut other = vec![];
                if among {
                    other.push(true);
                }
                if inside {
                    other.push(false);
                }
                for other in other {
                    let mut to = |t: T| if other { prime(t) } else { t };
                    let mut pc = a.2.clone();
                    pc.extend(b.2.iter().map(|t| to(*t)));
                    if let (true, Some(i)) = (other, at) {
                        let j = to(i);
                        pc.push(if f.meets == Meets::Lanes { lt(i, j) } else { not(eq(i, j)) });
                    }
                    let mut apart = false;
                    for (x, y) in a.1.iter().zip(&b.1) {
                        match (x, y) {
                            (Reg::F(x), Reg::F(y)) => apart |= x != y,
                            // The extents of a view are no element of it.
                            (Reg::F(_), Reg::I(_)) | (Reg::I(_), Reg::F(_)) => apart = true,
                            (Reg::I(x), Reg::I(y)) => {
                                for (x, y) in x.iter().zip(y) {
                                    if let (Some(x), Some(y)) = (x, y) {
                                        let (lo, hi) = (to(y.0), to(y.1));
                                        pc.push(lt(x.0, hi));
                                        pc.push(lt(lo, x.1));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if apart {
                        continue;
                    }
                    let r = match so.prove(&pc, tru(false)) {
                        Ans::Proved => Out::Proved,
                        Ans::Refuted => Out::Refuted,
                        _ => Out::Unknown,
                    };
                    self.so.total += so.took;
                    let l = if b.3 { b.4 } else { a.4 };
                    self.note(kind, l, r, format!("{} at {} and {}", a.0, a.4, b.4));
                }
            }
        }
    }
    pub(super) fn measures(&mut self, x: &Loop, h: &St) -> R<Option<Vec<(String, Meas, T)>>> {
        if self.never && self.loops.len() == 1 && self.under == 0 {
            return Ok(None);
        }
        let mut ms: Vec<(String, Meas)> = vec![];
        for (k, c) in &x.cl {
            if &**k == "decreases" {
                let e = c.clone();
                ms.push((txt(c), Box::new(move |vc, s| vc.at_int(&e, s))));
            }
        }
        fn go(e: &Ex, ms: &mut Vec<(String, Meas)>) {
            if let K::Bin(o, a, b) = &e.k {
                match &**o {
                    "&&" => {
                        go(a, ms);
                        go(b, ms)
                    }
                    "!=" => {
                        let a = a.clone();
                        ms.push((txt(&a), Box::new(move |vc, s| vc.at_int(&a, s))))
                    }
                    "<" | "<=" | ">" | ">=" => {
                        let (a, b) = if o.starts_with('>') { (b.clone(), a.clone()) } else { (a.clone(), b.clone()) };
                        ms.push((
                            format!("{} - {}", txt(&b), txt(&a)),
                            Box::new(move |vc, s| Ok(add(sub(vc.at_int(&b, s)?, vc.at_int(&a, s)?), int(1)))),
                        ))
                    }
                    _ => {}
                }
            }
        }
        if ms.is_empty() {
            if let Some(c) = &x.c {
                go(c, &mut ms);
            }
            for (_, c) in x.cl.iter().filter(|c| &*c.0 == "left") {
                let e = c.clone();
                ms.push((txt(c), Box::new(move |vc, s| vc.at_int(&e, s))));
            }
        }
        let mut o = vec![];
        for (n, f) in ms {
            if let Ok(v) = f(self, h) {
                o.push((n, f, v));
            }
        }
        Ok(Some(o))
    }
    pub(super) fn measure(&mut self, ms: Vec<(String, Meas, T)>, nx: &[St], l: i64) {
        for (n, f, v0) in &ms {
            let mut ok = true;
            for q in nx {
                match f(self, q) {
                    Ok(v) if self.prove(q, and(vec![lt(v, *v0), le(int(0), *v0)])) == Ans::Proved => {}
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                self.note("measure", l, Out::Proved, n.clone());
                return;
            }
        }
        let s = ms.iter().map(|m| m.0.clone()).collect::<Vec<_>>().join(", ");
        if s.is_empty() {
            self.note("measure", l, Out::Refuted, "nothing in it falls from pass to pass".into());
        } else {
            self.note("measure", l, Out::Refuted, format!("no measure among {s}"));
        }
    }
    pub fn range(&mut self, st: &mut St, t: &Option<Ty>, v: &Val, l: i64, n: &str) -> R<()> {
        self.coerce(st, t, v, l, n)
    }
    pub fn truth(&mut self, e: &Ex, st: &mut St) -> R<T> {
        self.evb(e, st)
    }
}

/// The literal `bounded n` of a loop, when n is at most 16.
fn bound_lit(x: &Loop) -> Option<usize> {
    let c = x.cl.iter().find(|c| &*c.0 == "bounded")?.1.clone();
    if let K::Lit(_, n, _) = &c.k {
        let v: i64 = n.replace('_', "").parse().ok()?;
        if (0..=16).contains(&v) {
            return Some(v as usize);
        }
    }
    None
}

/// A `bounded 0` loop uses up its passes before the condition is ever
/// asked, so its `else` runs unguarded.
fn bound_zero(x: &Loop) -> bool {
    x.cl.iter().any(|(k, c)| &**k == "bounded" && matches!(&c.k, K::Lit(_, n, _) if n.replace('_', "").parse::<i64>().unwrap_or(1) == 0))
}

/// The variable that is the number of the pass: that of a range, or the first of `for i, x in xs`.
fn counter(x: &Loop) -> Option<&Str> {
    match (x.src.as_ref().map(|s| &s.k), &x.v) {
        (Some(K::Rng(..)), Some(Bd::V(n))) => Some(n),
        _ => x.n.as_ref(),
    }
}
impl Vc {
    /// A number that stays the same in the whole loop: a summand, or how often a loop in it passes.
    fn known_step(&mut self, y: Asked, v: &Mods, st: &St) -> Option<T> {
        match y {
            Asked::Of(e) => {
                let q = path(e)?;
                let same = st.env.contains_key(&q[0]) && !v.keys().any(|c| c[0] == q[0]) && int_of(&e.ty).is_some();
                same.then(|| self.at_int(e, st).ok()).flatten()
            }
            Asked::Passes(x) => {
                let s = x.src.as_ref()?;
                match (&s.k, s.ty.as_ref().map(deref).as_deref()) {
                    (K::Rng(_, a, b), _) => {
                        self.known_step(Asked::End(a), v, st)?;
                        self.known_step(Asked::End(b), v, st)?;
                        let (lo, hi) = self.part(s, &mut st.clause()).ok()?;
                        let n = sub(hi, lo);
                        Some(if crate::vc::term::val(n).is_some_and(|n| !n.is_neg()) { n } else { ite(le(lo, hi), n, int(0)) })
                    }
                    (_, Some(Tk::A(n, _))) => self.num(n, &st.cx.clone()).ok(),
                    (_, Some(Tk::S(_))) => {
                        let q = path(s)?;
                        if !st.env.contains_key(&q[0]) || v.keys().any(|c| c[0] == q[0] && c.len() <= q.len()) {
                            return None;
                        }
                        let Ok(Val::Arr(a)) = self.at(s, st) else { return None };
                        Some(a.len)
                    }
                    _ => None,
                }
            }
            Asked::End(e) => match &e.k {
                K::Lit(..) => Some(int(0)),
                K::Bin(_, a, b) => {
                    self.known_step(Asked::End(a), v, st)?;
                    self.known_step(Asked::End(b), v, st)
                }
                K::Id(n) if !st.env.contains_key(n) && !v.keys().any(|c| c[0] == *n) => self.at_int(e, st).ok(),
                K::Fld(a, n) if &**n == "len" => {
                    let q = path(a)?;
                    let same = st.env.contains_key(&q[0]) && !v.keys().any(|c| c[0] == q[0] && c.len() <= q.len());
                    same.then(|| int(0))
                }
                _ => self.known_step(Asked::Of(e), v, st),
            },
        }
    }
}
/// What one `List.push` statement adds to the receiver's length: one, on the way that falls through.
fn push_step(p: &Prog, e: &Ex) -> Option<Summands> {
    match &e.k {
        K::Try(a) => push_step(p, a),
        K::Call(Call { fun: Some(g), recv: Some(r), .. }) => {
            let d = p.d(*g);
            let list = r.ty.as_ref().and_then(|t| tdecl(&deref(t))).is_some_and(|x| {
                let x = p.d(x);
                &*x.name == "List" && x.fields.iter().any(|(f, _)| &**f == "used")
            });
            if &*d.name != "push" || &*d.owner != "List" || !list {
                return None;
            }
            let mut q = path(r)?;
            q.push("used".into());
            Some([(q, (int(1), int(1)))].into())
        }
        _ => None,
    }
}
/// What `known_step` is asked for: a summand, the passes of a loop, an end of its range.
enum Asked<'a> {
    Of(&'a Ex),
    Passes(&'a Loop),
    End(&'a Ex),
}
/// The least and the most that one value of the expression can be, by its type or as a number of the text.
fn ends(e: &Ex) -> Option<(T, T)> {
    let e = if let K::As(x, _) = &e.k { x } else { e };
    if let K::Lit(_, n, _) = &e.k {
        let n = n.replace('_', "").parse().ok()?;
        return Some((int(n), int(n)));
    }
    let n = int_of(&e.ty.as_ref().map(deref))?;
    (&*n != "integer").then(|| word::limits(width(&n), n.starts_with('i')))
}
/// What one pass adds to each number at least and at most, by the statements `v += e` and `v -= e` of its body.
type Summands = std::collections::BTreeMap<Path, (T, T)>;
fn summands(p: &Prog, b: &Blk, passes: &mut dyn FnMut(Asked) -> Option<T>) -> Summands {
    let (on, off) = adds(p, b, passes);
    widest(on.into_iter().chain(off).collect())
}
fn widest(ways: Vec<Summands>) -> Summands {
    let mut all = Summands::new();
    for (q, _) in ways.iter().flatten() {
        let ends = |x: &Summands| x.get(q).copied().unwrap_or((int(0), int(0)));
        let mut r = ends(&ways[0]);
        for (lo, hi) in ways.iter().map(ends) {
            r = (ite(le(lo, r.0), lo, r.0), ite(le(r.1, hi), hi, r.1));
        }
        all.insert(q.clone(), r);
    }
    all
}
fn both(a: &Summands, b: &Summands) -> Summands {
    let mut all = a.clone();
    for (q, (lo, hi)) in b {
        let r = all.entry(q.clone()).or_insert((int(0), int(0)));
        *r = (add(r.0, *lo), add(r.1, *hi));
    }
    all
}
/// The ways of a block that reach its end, as one, and those that leave it.
fn adds(p: &Prog, b: &[S], passes: &mut dyn FnMut(Asked) -> Option<T>) -> (Option<Summands>, Vec<Summands>) {
    let (mut so_far, mut left) = (Summands::new(), vec![]);
    for s in b {
        let mut on = vec![];
        let mut blocks: Vec<&Blk> = vec![];
        let mut other = true;
        match &s.k {
            Sk::Assign(p, op, v, _) => {
                let part = if let K::As(y, _) = &v.k { y } else { v };
                let same = passes(Asked::Of(part)).map(|n| (n, n));
                if let (Some(q), Some((lo, hi))) = (path(p), same.or_else(|| ends(v))) {
                    match op.trim_end_matches('!') {
                        "+=" => drop(so_far = both(&so_far, &[(q, (lo, hi))].into())),
                        "-=" => drop(so_far = both(&so_far, &[(q, (sub(int(0), hi), sub(int(0), lo)))].into())),
                        _ => {}
                    }
                }
            }
            Sk::If(_, a, e) | Sk::When(_, a, e) => {
                other = e.is_none();
                blocks = std::iter::once(a).chain(e).collect();
            }
            Sk::Match(_, arms) => {
                other = false;
                blocks = arms.iter().map(|a| &a.1).collect();
            }
            Sk::Block(a) => {
                other = false;
                blocks = vec![a];
            }
            Sk::With(_, a, e) => {
                other = false;
                blocks = std::iter::once(a).chain(e).collect();
            }
            Sk::Break(_) | Sk::Continue(_) | Sk::Return(..) => {
                left.push(so_far);
                return (None, left);
            }
            Sk::Expr(e, _) | Sk::Let(_, _, Some(e), _) => {
                if let Some(step) = push_step(p, e) {
                    drop(so_far = both(&so_far, &step));
                }
            }
            Sk::Loop(x) => {
                if let Some(n) = passes(Asked::Passes(x)) {
                    // As many passes as are known, or fewer where a way leaves.
                    let (end, gone) = adds(p, &x.b, passes);
                    let whole = gone.is_empty();
                    let one = widest(end.into_iter().chain(gone).collect());
                    let all = one.into_iter().map(|(q, (lo, hi))| (q, (mul(lo, n), mul(hi, n)))).collect();
                    let all = if whole { all } else { widest(vec![Summands::new(), all]) };
                    so_far = both(&so_far, &all);
                }
            }
            _ => {}
        }
        if let Sk::Let(_, _, _, End::Block(_, a))
        | Sk::Assign(_, _, _, End::Block(_, a))
        | Sk::Expr(_, End::Block(_, a)) = &s.k
        {
            blocks.push(a);
        }
        if other {
            on.push(so_far.clone());
        }
        for a in blocks {
            let (end, gone) = adds(p, a, passes);
            on.extend(end.map(|x| both(&so_far, &x)));
            left.extend(gone.iter().map(|x| both(&so_far, x)));
        }
        if on.is_empty() {
            return (None, left);
        }
        so_far = widest(on);
    }
    (Some(so_far), left)
}
