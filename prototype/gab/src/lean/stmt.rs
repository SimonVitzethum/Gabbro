//! Statements. A block is translated together with what follows it, so every way ends in the value of the function (or
//! in how a pass of the loop around it ends).
use super::expr::Fails;
use super::types::*;
use super::*;

pub type Then<'k> = &'k dyn Fn(&mut Lx) -> R<()>;
/// What a block does, found by translating it once for nothing.
struct Look { wrote: Vec<usize>, left: bool, fell: bool }
type Arm<'k> = (String, Box<dyn Fn(&mut Lx, Then) -> R<()> + 'k>);

impl<'a> Lx<'a> {
    /// The value of the function on this way: `v`, or a failure. In loops it is wrapped once for each.
    pub fn finish(&mut self, v: Option<(&str, bool)>) -> R<String> {
        let s = self.shape.clone();
        let mut parts = vec![];
        let unit = self.ty(&s.res)? == "Unit";
        let (v, bad) = v.unwrap_or(("()", false));
        if s.fail.is_some() { parts.push(format!(".{} {}", if bad { "error" } else { "ok" }, paren(v))); } else if !unit || s.muts.is_empty() { parts.push(v.to_string()); }
        for &m in &s.muts { parts.push(self.vars[m].lean.clone()); }
        let n = self.loops.len();
        if parts.len() == 1 && n > 0 { parts[0] = paren(&parts[0]); }
        let t = if parts.len() == 1 { parts[0].clone() } else { format!("({})", parts.join(", ")) };
        Ok(self.wrap(n, t))
    }
    fn wrap(&self, n: usize, t: String) -> String { (0..n).fold(t, |t, _| format!(".ret {}", if t.starts_with('(') { t } else { paren(&t) })) }

    fn look(&mut self, f: &dyn Fn(&mut Lx, Then) -> R<()>) -> R<Look> {
        let (out, ind, n, fresh) = (std::mem::take(&mut self.out), self.ind, self.vars.len(), self.fresh);
        let (wrote, left, fell) = (std::mem::take(&mut self.wrote), std::mem::replace(&mut self.left, false), std::mem::replace(&mut self.fell, false));
        let r = f(self, &|l| { l.fell = true; Ok(()) });
        let look = Look { wrote: self.wrote.iter().copied().filter(|v| *v < n).collect(), left: self.left, fell: self.fell };
        self.out = out; self.ind = ind; self.vars.truncate(n); self.fresh = fresh;
        self.wrote = wrote; self.left = left; self.fell = fell;
        r.map(|_| look)
    }
    fn state(&self, v: &[usize]) -> String { match v { [] => "()".into(), [x] => self.vars[*x].lean.clone(), _ => format!("({})", v.iter().map(|x| self.vars[*x].lean.clone()).collect::<Vec<_>>().join(", ")) } }
    fn state_type(&mut self, v: &[usize]) -> R<String> { if v.is_empty() { return Ok("Unit".into()); } let mut o = vec![]; for x in v { let t = self.vars[*x].ty.clone(); let t = self.ty(&t)?; o.push(if v.len() > 1 { paren_prod(&t) } else { t }); } Ok(o.join(" × ")) }

    pub fn block(&mut self, b: &Blk, k: Then) -> R<()> { let n = self.vars.len(); let _ = n; self.steps(b, 0, k) }
    fn steps(&mut self, b: &Blk, i: usize, k: Then) -> R<()> {
        let Some(s) = b.get(i) else { return k(self) };
        let rest = |l: &mut Lx| l.steps(b, i + 1, k);
        self.step(s, &rest).map_err(|e| if e.contains(" (line ") { e } else { format!("{e} (line {})", s.l) })
    }

    /// Several ways of which one is taken. `head` opens them.
    fn ways(&mut self, head: String, arms: Vec<Arm>, k: Then) -> R<()> {
        let mut looks = vec![];
        for a in &arms { looks.push(self.look(&*a.1)?); }
        let mut wrote: Vec<usize> = looks.iter().flat_map(|l| l.wrote.iter().copied()).collect();
        wrote.sort(); wrote.dedup();
        let falls = looks.iter().filter(|l| l.fell).count();
        for l in &looks { self.left |= l.left; }
        self.wrote.extend(wrote.iter());
        let ifs = head.starts_with("if ");
        let base = self.vars.len();
        let emit = |l: &mut Lx, k: Then| -> R<()> {
            let n = l.vars.len();
            l.line(&head);
            for a in &arms {
                let ind = l.ind;
                if !a.0.is_empty() { l.line(&a.0); }
                l.ind += 1;
                (a.1)(l, k)?;
                l.ind = ind;
                l.vars.truncate(n);
            }
            Ok(())
        };
        let _ = (ifs, base);
        if falls <= 1 { return emit(self, k); }
        let st = self.state(&wrote);
        if looks.iter().all(|l| !l.left) {
            if wrote.is_empty() { return k(self); }
            let t = self.state_type(&wrote)?;
            self.line(if wrote.len() == 1 { format!("let {st} : {t} :=") } else { format!("let {st} :=") });
            let ind = self.ind;
            self.ind += 1;
            let give = st.clone();
            emit(self, &move |l| { l.line(&give); Ok(()) })?;
            self.ind = ind;
            return k(self);
        }
        // Some ways leave and more than one goes on: what follows gets a name.
        let next = self.tmp("next");
        let t = self.state_type(&wrote)?;
        self.line(format!("let {next} := fun {} =>", match wrote.len() { 0 => "(_ : Unit)".into(), 1 => format!("({st} : {t})"), _ => format!("(({}) : {t})", st.trim_matches(['(', ')'])) }));
        let ind = self.ind;
        self.ind += 1;
        k(self)?;
        self.ind = ind;
        let go = format!("{next} {st}");
        emit(self, &move |l| { l.line(&go); Ok(()) })
    }

    fn name(&mut self, b: &Bd, v: String, t: &Ty) -> R<()> {
        match b {
            Bd::Skip => Ok(()),
            Bd::V(n) => { let lt = self.ty(t)?; let k = self.bind(n, behind(t), None); let n = self.vars[k].lean.clone(); self.line(format!("let {n} : {lt} := {v}")); Ok(()) }
            Bd::Tup(bs) => {
                let Tk::Tup(ts) = &*bare(t) else { return Err("parts of something that is no tuple".into()) };
                let x = self.tmp("t");
                self.line(format!("let {x} := {v}"));
                for (k, (b, t)) in bs.iter().zip(ts).enumerate() { self.name(b, format!("{x}{}{}", ".2".repeat(k), if k + 1 < ts.len() { ".1" } else { "" }), &t.1)?; }
                Ok(())
            }
        }
    }

    /// The value of `x`, with what stands behind its `else`.
    fn ended(&mut self, x: &Ex, e: &End) -> R<String> {
        let fails = matches!(&x.k, K::Call(c) if c.failt.is_some()) || matches!(e, End::None);
        let v = self.val(x, &Fails::End(e))?;
        if fails { return Ok(v); }
        if x.ty.as_ref().and_then(optional).is_none() { return Ok(v); }
        match e {
            End::Val(y) => { let y = self.pure(y)?; Ok(format!("({}.getD {})", paren(&v), paren(&y))) }
            _ => {
                let End::Block(_, b) = e else { return Ok(v) };
                self.line(format!("match {v} with"));
                self.line("| none =>");
                self.ind += 1;
                let b = b.clone();
                self.block(&b, &|_| Err("an `else` that goes on".into()))?;
                self.ind -= 1;
                let n = self.tmp("v");
                self.line(format!("| some {n} =>"));
                self.ind += 1;
                Ok(n)
            }
        }
    }

    fn step(&mut self, s: &S, k: Then) -> R<()> {
        match &s.k {
            Sk::Let(b, t, v, e) => {
                let v = v.as_ref().ok_or("a name that gets its value later")?;
                let mut t = t.clone().or(v.ty.clone()).ok_or("a name without a type")?;
                if let (Bd::V(n), Tk::R(m, _)) = (b, &*plain(&t)) { if &**m == "mut" {
                    if !matches!(&v.k, K::Un(..) | K::Id(_)) { return Err("a borrow for writing that a call gives".into()); }
                    let p = self.place(v)?;
                    let p = self.still(p);
                    self.bind(n, behind(&t), Some(p));
                    return k(self);
                } }
                let x = self.ended(v, e)?;
                if !matches!(e, End::None) { if let Some(o) = optional(&t) { if !matches!(&v.k, K::Call(c) if c.failt.is_some()) { t = o; } } }
                if let Tk::Lit = &*t { t = named("i64"); }
                self.name(b, x, &t)?;
                k(self)
            }
            Sk::Assign(p, op, v, e) => {
                let t = p.ty.clone().ok_or("a place without a type")?;
                let op = op.strip_suffix('=').unwrap_or(op).to_string();
                let x = self.ended(v, e)?;
                let pl = self.place(p)?;
                let x = if op.is_empty() { x } else { let old = self.read(&pl); self.arith(&op, &old, &x, &Some(t))? };
                self.write(&pl, &x)?;
                k(self)
            }
            Sk::Expr(x, End::Block(n, b)) if matches!(&x.k, K::Call(c) if c.failt.is_some()) => {
                let K::Call(c) = &x.k else { unreachable!() };
                let r = self.val(x, &Fails::Raw)?;
                let ft = c.failt.clone().unwrap();
                let v = self.vars.len();
                let e = match n { Some(_) => self.tmp("e"), None => "_".into() };
                let (n, b, e2) = (n.clone(), b.clone(), e.clone());
                let arms: Vec<Arm> = vec![
                    (format!("| .error {e} =>"), Box::new(move |l, k| { if let Some(n) = &n { l.vars.push(Var { name: n.to_string(), lean: e2.clone(), ty: behind(&ft), alias: None }); } l.block(&b, &|l| { l.hide(v); k(l) }) })),
                    ("| .ok _ =>".into(), Box::new(move |_l, k| k(_l))),
                ];
                self.ways(format!("match {r} with"), arms, k)
            }
            Sk::Expr(x, e) => { let v = self.ended(x, e)?; let _ = v; if let K::Call(c) = &x.k { if c.never { return Ok(()); } } k(self) }
            Sk::Assert(_) => k(self),
            Sk::Block(b) => { let b = b.clone(); let n = self.vars.len(); self.block(&b, &move |l| { l.hide(n); k(l) }) }
            Sk::If(c, a, b) => {
                let c = self.prop_in(c, &Fails::Up)?;
                let (a, b) = (a.clone(), b.clone());
                let n = self.vars.len();
                let arms: Vec<Arm> = vec![
                    ("then".into(), Box::new(move |l, k| l.block(&a, &|l| { l.hide(n); k(l) }))),
                    ("else".into(), Box::new(move |l, k| match &b { Some(b) => l.block(b, &|l| { l.hide(n); k(l) }), None => k(l) })),
                ];
                self.ways(format!("if {c}"), arms, k)
            }
            Sk::When(c, a, b) => match self.number(c) { Some(0) => match b { Some(b) => self.block(b, k), None => k(self) }, Some(_) => self.block(a, k), None => Err("a `when` that is not known here".into()) },
            Sk::Return(v, e, r, _) => {
                self.left = true;
                if let Some(r) = r { let v = self.val(r, &Fails::None)?; let t = self.finish(Some((&v, true)))?; self.line(t); return Ok(()); }
                let v = match v { Some(v) => self.ended(v, e)?, None => "()".into() };
                let t = self.finish(Some((&v, false)))?;
                self.line(t);
                Ok(())
            }
            Sk::Break(l) | Sk::Continue(l) => {
                self.left = true;
                let i = match l { Some(l) => self.loops.iter().rposition(|x| x.label.as_deref() == Some(l)).ok_or("the label of a loop")?, None => self.loops.len().checked_sub(1).ok_or("a loop around this")? };
                let st = self.loops[i].state.clone();
                let t = format!(".{} {}", if matches!(&s.k, Sk::Break(_)) { "stop" } else { "go" }, self.state(&st));
                let t = self.wrap(self.loops.len() - 1 - i, t);
                self.line(t);
                Ok(())
            }
            Sk::Match(x, arms) => self.choose(x, arms, k),
            Sk::Loop(l) => self.pass(l, k),
            Sk::Defer(..) => Err("a `defer`".into()),
            Sk::With(..) => Err("a section".into()),
        }
    }
    /// The variables of an inner block have ended, but their names stay taken.
    fn hide(&mut self, n: usize) { for v in &mut self.vars[n..] { v.name.clear(); } }

    fn choose(&mut self, x: &Ex, arms: &[(Vec<Pat>, Blk)], k: Then) -> R<()> {
        let t = x.ty.as_ref().map(bare).ok_or("a choice over a value without a type")?;
        if matches!(&x.k, K::Un(o, _) if o.contains("mut")) { return Err("a choice that borrows for writing".into()); }
        let v = self.val(x, &Fails::Up)?;
        let n = self.vars.len();
        let by_case = optional(&t).is_some() || matches!(&*t, Tk::N(_, _, Some(d), _) if !self.p.d(*d).cases.is_empty());
        let mut out: Vec<Arm> = vec![];
        if by_case {
            let cases: Vec<(Str, Vec<(Str, Ty)>)> = if let Some(o) = optional(&t) { vec![("some".into(), vec![("value".into(), o)]), ("none".into(), vec![])] } else if let Tk::N(_, a, Some(d), _) = &*t { let g = self.p.d(*d).gens.clone(); let b: Bind = g.iter().map(|g| g.0.clone()).zip(a.iter().cloned()).collect(); self.p.d(*d).cases.iter().map(|c| (c.0.clone(), c.1.iter().map(|f| (f.0.clone(), self.p.subst(&f.1, &b))).collect())).collect() } else { unreachable!() };
            for (ps, b) in arms {
                let mut heads = vec![];
                let mut binds: Vec<(String, String, Ty)> = vec![];
                for p in ps {
                    match p {
                        Pat::Any => heads.push("_".to_string()),
                        Pat::Val(xs) => for x in xs { let K::Dot(c) = &x.k else { return Err("a pattern".into()) }; let w = cases.iter().find(|q| q.0 == *c).ok_or("a case")?.1.len(); heads.push(format!(".{}{}", word(c), " _".repeat(w))); },
                        Pat::Case(c, bs) => {
                            let fs = &cases.iter().find(|q| q.0 == *c).ok_or("a case")?.1;
                            let mut names = vec!["_".to_string(); fs.len()];
                            for (i, (f, b)) in bs.iter().enumerate() {
                                let i = f.as_ref().and_then(|f| fs.iter().position(|q| q.0 == *f)).unwrap_or(i);
                                match b { Bd::V(n) => { let x = word(n); let x = if self.vars.iter().any(|v| v.lean == x) { self.tmp(n) } else { x }; if !binds.iter().any(|b| b.0 == **n) { binds.push((n.to_string(), x.clone(), fs[i].1.clone())); } names[i] = x; } Bd::Skip => {} Bd::Tup(_) => return Err("a tuple in a pattern".into()) }
                            }
                            heads.push(format!(".{}{}", word(c), names.iter().map(|n| format!(" {n}")).collect::<String>()));
                        }
                    }
                }
                let b = b.clone();
                out.push((format!("| {} =>", heads.join(" | ")), Box::new(move |l, k| {
                    for (n, x, t) in &binds { l.vars.push(Var { name: n.clone(), lean: x.clone(), ty: behind(t), alias: None }); }
                    l.block(&b, &|l| { l.hide(n); k(l) })
                })));
            }
            return self.ways(format!("match {v} with"), out, k);
        }
        // Numbers: one question after the other.
        let name = self.tmp("c");
        let lt = self.ty(&t)?;
        self.line(format!("let {name} : {lt} := {v}"));
        let mut asks = vec![];
        for (ps, b) in arms {
            let mut q = vec![];
            for p in ps {
                match p {
                    Pat::Any => { q.clear(); q.push("True".to_string()); break; }
                    Pat::Val(xs) => for x in xs { q.push(if let K::Rng(op, lo, hi) = &x.k { let (lo, hi) = (self.pure(lo)?, self.pure(hi)?); format!("({lo} ≤ {name} ∧ {name} {} {hi})", if &**op == "..<" { "<" } else { "≤" }) } else { let y = self.pure(x)?; format!("{name} = {y}") }); },
                    Pat::Case(..) => return Err("a case of a number".into()),
                }
            }
            asks.push((q.join(" ∨ "), b.clone()));
        }
        self.asks(&asks, k)
    }
    fn asks(&mut self, a: &[(String, Blk)], k: Then) -> R<()> {
        let n = self.vars.len();
        if a.len() == 1 || a[0].0 == "True" { let b = a[0].1.clone(); return self.block(&b, &move |l| { l.hide(n); k(l) }); }
        let b = a[0].1.clone();
        let arms: Vec<Arm> = vec![("then".into(), Box::new(move |l, k| l.block(&b, &|l| { l.hide(n); k(l) }))), ("else".into(), Box::new(move |l, k| l.asks(&a[1..], k)))];
        self.ways(format!("if {}", a[0].0), arms, k)
    }

    /// A wrong measure would give a value the program never gives, so the reader is told where one was chosen.
    pub fn guessed(&mut self, what: &str, line: impl std::fmt::Display) {
        let n = format!("{}: the measure of {what} in {line} is chosen here, not by the program; write `decreases` to be sure", self.name_of(self.fun));
        if !self.notes.contains(&n) { self.notes.push(n); }
    }

    fn measure(&mut self, l: &Loop) -> R<String> {
        if let Some(m) = l.cl.iter().find(|c| &*c.0 == "decreases") { return self.pure(&m.1); }
        // As the checker does: a comparison of numbers in the condition.
        fn first<'e>(e: &'e Ex, to: &mut Vec<&'e Ex>) { if let K::Bin(o, a, b) = &e.k { if &**o == "&&" { first(a, to); first(b, to); } else if matches!(&**o, "<" | "<=" | ">" | ">=" | "!=") { to.push(e); } } }
        let mut found = vec![];
        if let Some(c) = &l.c { first(c, &mut found); }
        for c in found {
            let K::Bin(o, a, b) = &c.k else { continue };
            if self.int(&a.ty).is_none() && self.int(&b.ty).is_none() { continue; }
            let (x, y) = (self.pure(a)?, self.pure(b)?);
            self.guessed("a loop", format!("line {}", c.l));
            return Ok(match &**o { "<" => format!("{y} - {x}"), "<=" => format!("{y} + 1 - {x}"), ">" => format!("{x} - {y}"), ">=" => format!("{x} + 1 - {y}"), _ => format!("(Int.natAbs ({x} - {y}) : Int)") });
        }
        Err("a loop without `decreases` whose measure is not seen in its condition".into())
    }

    fn pass(&mut self, l: &Loop, k: Then) -> R<()> {
        if l.meets != Meets::None && l.meets != Meets::Lanes { return Err("passes that run at the same time".into()); }
        let most = match l.cl.iter().find(|c| &*c.0 == "bounded") { Some(b) => Some(self.pure(&b.1)?), None => None };
        // Over what it counts: lower end, upper end, the list whose elements it takes.
        let mut over = None;
        let mut at = None;
        if &*l.kind == "for" {
            let src = l.src.as_ref().ok_or("a loop without a source")?;
            if let K::Rng(op, lo, hi) = &src.k { let (lo, hi) = (self.pure(lo)?, self.pure(hi)?); over = Some((lo, if &**op == "..<" { hi } else { format!("{hi} + 1") }, None)); }
            else {
                let el = src.ty.as_ref().and_then(element).ok_or("a loop over this source")?;
                if matches!(l.each.as_deref(), Some(Tk::R(m, _)) if !m.is_empty()) { let p = self.place(src)?; at = Some(self.still(p)); }
                let v = self.pure(src)?;
                let xs = self.tmp("xs");
                self.line(format!("let {xs} := {v}"));
                over = Some(("0".into(), format!("Gab.len {xs}"), Some((xs, el))));
            }
            if most.is_some() { return Err("a counted loop with a bound".into()); }
        }
        let base = self.vars.len();
        let count = self.tmp("i");
        let body = |x: &mut Lx, k: Then| -> R<()> {
            if let Some((lo, hi, over)) = &over {
                let count = if l.down { let n = format!("{count}'"); x.line(format!("let {n} : Int := {} + {} - 1 - {count}", paren(lo), paren(hi))); n } else { count.clone() };
                match (over, &l.v) {
                    (None, Some(Bd::V(n))) => { let v = x.bind(n, l.each.clone().unwrap_or_else(|| named("usize")), None); let n = x.vars[v].lean.clone(); x.line(format!("let {n} : Int := {count}")); }
                    (Some(_), Some(Bd::V(n))) if at.is_some() => { let mut p = at.clone().unwrap(); p.way.push(Step::At(count.clone())); let t = l.each.clone().map(|t| behind(&t)).unwrap(); x.bind(n, t, Some(p)); }
                    (Some((xs, el)), Some(b)) => x.name(b, format!("Gab.get {xs} {count}"), el)?,
                    _ => {}
                }
                if let (Some(n), Some(_)) = (&l.n, over) { let v = x.bind(n, named("usize"), None); let n = x.vars[v].lean.clone(); x.line(format!("let {n} : Int := {count}")); }
            }
            if let Some(c) = &l.c {
                let c = x.prop_in(c, &Fails::Up)?;
                let i = x.loops.len() - 1;
                let st = x.loops[i].state.clone();
                let st = x.state(&st);
                x.line(format!("if ¬({c}) then .stop {st} else"));
            }
            let n = x.vars.len();
            x.block(&l.b, &|x| { x.hide(n); k(x) })
        };
        // What the passes change, and whether one leaves.
        self.loops.push(Lp { label: l.label.as_deref().map(|s| s.to_string()), state: vec![], exits: false });
        let kept = self.loops.clone();
        let look = self.look(&body)?;
        self.loops = kept;
        self.loops.pop();
        let state = look.wrote.clone();
        self.wrote.extend(state.iter());
        self.left |= look.left && !l.b.is_empty() && leaves(&l.b, 0);
        let st = self.state(&state);
        let t = self.state_type(&state)?;
        let plain_loop = over.is_some() && !look.left && l.e.is_none();
        let head = match (&over, &most) {
            (Some((lo, hi, _)), _) => format!("Gab.range{} {} {}", if plain_loop { "" } else { "X" }, paren(lo), paren(hi)),
            (None, Some(m)) => format!("Gab.rangeX 0 {}", paren(m)),
            _ => { let m = self.measure(l)?; format!("Gab.loop (σ := {t}) (fun {st} => {m})", ) }
        };
        let head = if state.is_empty() { head.replace("(fun () =>", "(fun (_ : Unit) =>") } else { head };
        let counted = over.is_some() || most.is_some();
        let arg = format!("fun{} {} =>", if counted { format!(" {count}") } else { String::new() }, if state.is_empty() { "(_ : Unit)".into() } else { st.clone() });
        let ind = self.ind;
        if plain_loop {
            if state.is_empty() { return k(self); }
            self.line(if state.len() == 1 { format!("let {st} : {t} :=") } else { format!("let {st} :=") });
            self.line(format!("  {head} {st} {arg}"));
            self.ind += 2;
            let give = st.clone();
            body(self, &move |x| { x.line(&give); Ok(()) })?;
            self.ind = ind;
            self.vars.truncate(base);
            return k(self);
        }
        let returns = leaves(&l.b, 0) || l.c.as_ref().is_some_and(|c| matches!(c.k, K::Try(_)));
        self.line(format!("match {head}{} {st} {arg}", if counted { format!(" (σ := {t})") } else { String::new() } + if returns { "" } else { " (ρ := _root_.Empty)" }));
        self.ind += 2;
        self.loops.push(Lp { label: l.label.as_deref().map(|s| s.to_string()), state: state.clone(), exits: true });
        let give = format!(".go {st}");
        body(self, &move |x| { x.line(&give); Ok(()) })?;
        self.out.truncate(self.out.trim_end().len());
        self.out.push_str(" with\n");
        self.ind = ind;
        self.loops.pop();
        self.vars.truncate(base);
        self.line(if returns { "| .ret r => r" } else { "| .ret r => nomatch r" });
        if let Some(e) = &l.e {
            // The `else` runs when the passes are used up.
            let e = e.clone();
            let (a, b) = (st.clone(), st.clone());
            let pa = if state.is_empty() { "_".to_string() } else { a };
            let pb = if state.is_empty() { "_".to_string() } else { b };
            let n = self.vars.len();
            let look = self.look(&|l, k| l.block(&e, k))?;
            if look.fell {
                let next = self.tmp("next");
                // The state is named again for what follows.
                self.out.push_str("");
                let _ = next;
                return Err("an `else` of a loop that goes on".into());
            }
            self.left = true;
            self.line(format!("| .fell {pa} =>"));
            self.ind += 1;
            self.block(&e, &|_| Err("unreachable".into()))?;
            self.vars.truncate(n);
            self.ind = ind;
            self.line(format!("| .broke {pb} =>"));
            self.ind += 1;
            return k(self);
        }
        let pat = if state.is_empty() { "_".to_string() } else { st };
        self.line(format!("| .fell {pat} | .broke {pat} =>"));
        self.ind += 1;
        k(self)
    }
}

/// Whether a way in `b` leaves the function or a loop further out than `depth` loops.
fn leaves(b: &Blk, depth: usize) -> bool {
    fn x(e: &Ex) -> bool { match &e.k { K::Try(_) => true, K::Un(_, a) | K::As(a, _) | K::Fld(a, _) | K::Gen(a, _) => x(a), K::Bin(_, a, b) | K::Idx(a, b) | K::Rep(a, b) | K::Orelse(a, b) => x(a) || x(b), K::Arr(v) => v.iter().any(x), K::Call(c) => c.a.iter().any(|a| x(&a.1)) || c.recv.as_ref().is_some_and(x), _ => false } }
    let end = |e: &End| matches!(e, End::Block(_, b) if leaves(b, depth));
    b.iter().any(|s| match &s.k {
        Sk::Return(..) => true,
        // A label may name an outer loop.
        Sk::Break(l) | Sk::Continue(l) => l.is_some(),
        Sk::Let(_, _, v, e) => v.as_ref().is_some_and(x) || end(e),
        Sk::Assign(_, _, v, e) => x(v) || end(e),
        Sk::Expr(v, e) => x(v) || end(e),
        Sk::Block(b) => leaves(b, depth),
        Sk::If(c, a, b) | Sk::When(c, a, b) => x(c) || leaves(a, depth) || b.as_ref().is_some_and(|b| leaves(b, depth)),
        Sk::Match(c, a) => x(c) || a.iter().any(|a| leaves(&a.1, depth)),
        Sk::Loop(l) => l.c.as_ref().is_some_and(x) || leaves(&l.b, depth + 1) || l.e.as_ref().is_some_and(|b| leaves(b, depth)),
        _ => false,
    })
}
