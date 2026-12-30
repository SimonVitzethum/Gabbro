//! Expressions become terms. What an expression does besides its value, a call that writes through a borrow or that may
//! fail, becomes a line in front of the statement.
use super::types::*;
use super::*;

/// What follows a failure.
pub enum Fails<'e> { None, End(&'e End), Up,
    /// The result as it is, failure or value.
    Raw }

fn p1(s: &str) -> String { if s.chars().all(|c| c.is_alphanumeric() || "_.'«»".contains(c)) || whole(s) { s.to_string() } else { format!("({s})") } }
/// Whether `s` stands in brackets of its own.
pub fn whole(s: &str) -> bool { (s.starts_with('(') && closes(s)) || (s.starts_with('[') && s.ends_with(']')) }
fn closes(s: &str) -> bool { let mut n = 0; for (i, c) in s.char_indices() { match c { '(' => n += 1, ')' => { n -= 1; if n == 0 { return i + 1 == s.len(); } } _ => {} } } false }
fn strip(e: &Ex) -> &Ex { match &e.k { K::Un(o, a) if o.starts_with('&') || &**o == "*" => strip(a), K::Gen(a, _) => strip(a), _ => e } }
/// `elements(x)` or `old(elements(x))`.
fn elements(e: &Ex) -> Option<(&Ex, bool)> { if let K::Call(c) = &e.k { if let (K::Id(n), 1) = (&c.f.k, c.a.len()) { if &**n == "elements" { return Some((&c.a[0].1, false)); } if &**n == "old" { return elements(&c.a[0].1).map(|x| (x.0, true)); } } } None }
fn truth(e: &Ex) -> bool { matches!(&e.k, K::Bin(o, ..) if matches!(&**o, "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "==>")) || matches!(&e.k, K::Un(o, _) if &**o == "!") || matches!(&e.k, K::Quant(..)) }

impl<'a> Lx<'a> {
    /// A term that does nothing but have a value.
    pub fn pure(&mut self, e: &Ex) -> R<String> {
        let (n, w) = (self.out.len(), self.writes);
        let s = self.val(e, &Fails::None)?;
        if self.out.len() != n || self.writes != w { return Err("an effect where only a value can stand".into()); }
        Ok(s)
    }
    /// Whether the evaluation of `e` may write or fail.
    fn acts(&self, e: &Ex) -> bool {
        match &e.k {
            K::Try(_) => true,
            K::Call(c) => {
                c.failt.is_some() || c.a.iter().any(|a| self.acts(&a.1)) || c.recv.as_ref().is_some_and(|r| self.acts(r))
                    || c.fun.and_then(|d| self.p.d(d).sig.clone()).is_some_and(|s| s.0.iter().any(|p| matches!(&*plain(&p.1), Tk::R(m, _) if !m.is_empty())))
            }
            K::Un(_, a) | K::As(a, _) | K::Fld(a, _) | K::Gen(a, _) => self.acts(a),
            K::Bin(_, a, b) | K::Rng(_, a, b) | K::Idx(a, b) | K::Orelse(a, b) | K::Rep(a, b) => self.acts(a) || self.acts(b),
            K::Arr(v) => v.iter().any(|x| self.acts(x)),
            _ => false,
        }
    }
    /// Values from left to right; one that a later one could change is kept under a name.
    fn many(&mut self, es: &[(Ex, Option<Ty>)], f: &Fails) -> R<Vec<String>> {
        let mut o = vec![];
        for (k, (e, t)) in es.iter().enumerate() {
            let v = self.val(e, f)?;
            if es[k + 1..].iter().any(|x| self.acts(&x.0)) && !matches!(e.k, K::Lit(..)) {
                let t = t.clone().or(e.ty.clone()).ok_or("a value without a type")?;
                let (n, lt) = (self.tmp("t"), self.ty(&t)?);
                self.line(format!("let {n} : {lt} := {v}"));
                o.push(n);
            } else { o.push(v); }
        }
        Ok(o)
    }
    pub fn number(&self, e: &Ex) -> Option<i128> {
        fn local(l: &Lx, e: &Ex) -> bool { match &e.k { K::Id(n) => l.find(n).is_some(), K::Un(_, a) | K::As(a, _) | K::Fld(a, _) | K::Gen(a, _) => local(l, a), K::Bin(_, a, b) => local(l, a) || local(l, b), K::Lit(..) => false, K::Call(_) | K::Idx(..) => true, _ => false } }
        if local(self, e) { return None; }
        crate::emit::types::const_int(self.p, e, &mut vec![])
    }
    pub fn int(&self, t: &Option<Ty>) -> Option<(u32, bool)> {
        let t = bare(t.as_ref()?);
        // A type of the declaration that stands for some whole number: its width is 0 here.
        if let Tk::G(n) = &*t { let x = self.p.d(self.fun); return x.gens.iter().find(|g| g.0 == *n).filter(|g| matches!(self.gen_of(n, &g.1, x.m), Ok(Gen::Word))).map(|_| (0, false)); }
        bits(ntype(&t))
    }

    pub fn val(&mut self, e: &Ex, f: &Fails) -> R<String> {
        if truth(e) { let s = self.prop_in(e, f)?; return Ok(format!("decide ({s})")); }
        match &e.k {
            K::Lit(kind, s, _) => {
                if matches!(&**s, "true" | "false") { return Ok(s.to_string()); }
                if kind.eq_ignore_ascii_case("string") { let s = s.trim_matches('"'); if s.contains(['\\', '{']) { return Err("a text with signs of its own".into()); } return Ok(format!("[{}]", s.bytes().map(|b| b.to_string()).collect::<Vec<_>>().join(", "))); }
                if &**s == "null" || &**kind == "null" { return Ok("none".into()); }
                if e.ty.as_ref().is_some_and(|t| is_float(ntype(&bare(t)))) { return Err("a number with a point".into()); }
                self.number(e).map(|n| if n < 0 { format!("({n})") } else { n.to_string() }).ok_or_else(|| format!("the literal {s} of the kind {kind}"))
            }
            K::Id(n) => {
                if let Some(v) = self.find(n) { let v = if let Some(b) = self.before.as_ref().filter(|_| false).and_then(|b| b.get(&**n)) { *b } else { v }; return Ok(self.read(&Place { var: v, way: vec![] })); }
                if let Some(k) = self.number(e) { return Ok(if k < 0 { format!("({k})") } else { k.to_string() }); }
                let d = self.p.decls_all().iter().find(|d| &*d.kind == "const" && &*d.name == &**n && d.m == self.p.d(self.fun).m).or_else(|| self.p.decls_all().iter().find(|d| &*d.kind == "const" && &*d.name == &**n)).and_then(|d| d.val.clone());
                if d.is_none() { if let Some(k) = self.p.decls_all().iter().position(|d| &*d.kind == "fn" && *d.name == **n && d.body.is_some() && d.owner.is_empty()) { let s = self.shape_of(k)?; if s.fail.is_some() || !s.muts.is_empty() { return Err(format!("{n} as a value, which writes or fails")); } self.function(k)?; return Ok(self.name_of(k)); } }
                match d { Some(v) => { let t = self.ty(e.ty.as_ref().ok_or("a constant without a type")?)?; Ok(format!("({} : {t})", self.pure(&v)?)) } None => Err(format!("the name {n}")) }
            }
            K::Un(op, a) if op.starts_with('&') || &**op == "*" => self.val(a, f),
            K::Un(op, a) => {
                if let Some(n) = self.number(e) { return Ok(if n < 0 { format!("({n})") } else { n.to_string() }); }
                let v = self.val(a, f)?;
                let (w, s) = self.int(&e.ty).ok_or("a sign in front of something that is no whole number")?;
                match &**op { "-" => Ok(format!("(-{})", p1(&v))), "~" => Ok(if s { format!("Gab.notS {}", p1(&v)) } else { format!("Gab.notU {w} {}", p1(&v)) }).map(|x| format!("({x})")), _ => Err(format!("the operator {op}")) }
            }
            K::As(a, _) => {
                if let Some(n) = self.number(e) { return Ok(if n < 0 { format!("({n})") } else { n.to_string() }); }
                let v = self.val(a, f)?;
                self.int(&e.ty).ok_or("a conversion to something that is no whole number")?;
                let from = a.ty.as_ref().map(bare).ok_or("a conversion")?;
                if ntype(&from) == "bool" { return Ok(format!("(Gab.ofBool {})", p1(&v))); }
                if self.int(&a.ty).is_none() && !matches!(&*from, Tk::Lit) { return Err(format!("the conversion of a {}", show(&from))); }
                Ok(v)
            }
            K::Gen(a, _) | K::Lend(a, _, _) => self.val(a, f),
            K::Bin(op, a, b) => {
                if let Some(n) = self.number(e) { return Ok(if n < 0 { format!("({n})") } else { n.to_string() }); }
                let v = self.many(&[(a.clone(), None), (b.clone(), None)], f)?;
                let t = if self.int(&a.ty).is_some() { a.ty.clone() } else if self.int(&b.ty).is_some() && !op.starts_with("<<") && !op.starts_with(">>") { b.ty.clone() } else { e.ty.clone() };
                self.arith(op, &v[0], &v[1], &t)
            }
            // A constant of another module.
            K::Fld(a, n) if matches!(&a.k, K::Id(m) if self.find(m).is_none()) => {
                if let Some(k) = self.number(e) { return Ok(if k < 0 { format!("({k})") } else { k.to_string() }); }
                let K::Id(m) = &a.k else { unreachable!() };
                let of = |d: &&Decl| &*d.kind == "const" && &*d.name == &**n && { let w = &*self.p.m(d.m).name; w == &**m || w.ends_with(&format!(".{m}")) };
                let found: Vec<&Decl> = self.p.decls_all().iter().filter(of).collect();
                let [d] = found[..] else { return Err(format!("the name {m}.{n}")) };
                let v = d.val.clone().ok_or("a constant without a value")?;
                if let Some(k) = self.number(&v) { return Ok(if k < 0 { format!("({k})") } else { k.to_string() }); }
                let t = self.ty(e.ty.as_ref().or(v.ty.as_ref()).ok_or("a constant without a type")?)?;
                Ok(format!("({} : {t})", self.pure(&v)?))
            }
            K::Fld(a, n) => {
                let t = a.ty.as_ref().map(bare).ok_or("a field of a value without a type")?;
                if element(&t).is_some() && &**n == "len" { let v = self.val(a, f)?; return Ok(format!("(Gab.len {})", p1(&v))); }
                if let Some(k) = self.number(e) { return Ok(if k < 0 { format!("({k})") } else { k.to_string() }); }
                let v = self.val(a, f)?;
                self.field(&v, &t, n)
            }
            K::Idx(a, i) => {
                let t = a.ty.as_ref().map(bare).ok_or("an element of a value without a type")?;
                if element(&t).is_none() { return Err(format!("an element of a {}", show(&t))); }
                if let K::Rng(..) = &i.k { let v = self.val(a, f)?; let (lo, hi) = self.ends(i, &v)?; return Ok(format!("(Gab.slice {} {} {})", p1(&v), p1(&lo), p1(&hi))); }
                let v = self.many(&[(a.clone(), None), (i.clone(), None)], f)?;
                Ok(format!("(Gab.get {} {})", p1(&v[0]), p1(&v[1])))
            }
            K::Arr(xs) => { let es: Vec<_> = xs.iter().map(|x| (x.clone(), None)).collect(); Ok(format!("[{}]", self.many(&es, f)?.join(", "))) }
            K::Rep(a, n) => { let v = self.many(&[(a.clone(), None), (n.clone(), None)], f)?; Ok(format!("(Gab.rep {} {})", p1(&v[0]), p1(&v[1]))) }
            K::Dot(n) => self.case(n, &vec![], e, f),
            K::Sum(n, r, b) => {
                let K::Rng(op, lo, hi) = &r.k else { return Err("a sum over something that is no range".into()) };
                let (lo, hi) = (self.pure(lo)?, self.pure(hi)?);
                let base = self.vars.len();
                let v = self.bind(n, named("usize"), None);
                let v = self.vars[v].lean.clone();
                let b = self.pure(b);
                self.vars.truncate(base);
                Ok(format!("(Gab.sum {} {} fun {v} => {})", p1(&lo), if &**op == "..<" { p1(&hi) } else { format!("({hi} + 1)") }, b?))
            }
            K::Try(a) => self.val(a, &Fails::Up),
            K::Orelse(a, b) => {
                if self.acts(b) { return Err("an effect in the value behind `else`".into()); }
                if a.ty.as_ref().and_then(optional).is_none() || matches!(&a.k, K::Call(c) if c.failt.is_some()) { let e = End::Val(b.clone()); return self.val(a, &Fails::End(&e)); }
                let v = self.many(&[(a.clone(), None), (b.clone(), None)], f)?;
                Ok(if e.ty.as_ref().and_then(optional).is_some() { format!("({}.or {})", p1(&v[0]), p1(&v[1])) } else { format!("({}.getD {})", p1(&v[0]), p1(&v[1])) })
            }
            K::Call(c) => self.call(c, e, f),
            K::Uninit => Err("memory without a value".into()),
            _ => Err("this form of an expression".into()),
        }
    }
    fn field(&mut self, v: &str, t: &Ty, n: &str) -> R<String> {
        match &**t {
            Tk::Tup(fs) => {
                let k = fs.iter().position(|f| &*f.0 == n).or_else(|| n.parse().ok()).ok_or("the part of a tuple")?;
                Ok(format!("{}{}{}", p1(v), ".2".repeat(k), if k + 1 < fs.len() { ".1" } else { "" }))
            }
            Tk::N(_, _, Some(d), _) if self.p.d(*d).fields.iter().any(|f| &*f.0 == n) => { self.ty(t)?; Ok(format!("{}.{}", p1(v), word(n))) }
            _ => Err(format!("the field {n} of a {}", show(t))),
        }
    }
    /// The ends of a part, the upper one excluded.
    fn ends(&mut self, i: &Ex, of: &str) -> R<(String, String)> {
        let K::Rng(op, lo, hi) = &i.k else { return Err("a range".into()) };
        let none = |e: &Ex| matches!(&e.k, K::Lit(k, s, _) if s.is_empty() || &**k == "none" || &**s == "None" || &**k == "open");
        let lo = if none(lo) { "0".into() } else { self.pure(lo)? };
        let hi = if none(hi) { format!("(Gab.len {})", p1(of)) } else { let h = self.pure(hi)?; if &**op == "..=" { format!("({h} + 1)") } else { h } };
        Ok((lo, hi))
    }

    pub fn arith(&mut self, op: &str, a: &str, b: &str, t: &Option<Ty>) -> R<String> {
        let (a, b) = (p1(a), p1(b));
        let (base, mode) = match op.strip_suffix(['%', '|', '?']) { Some(x) if !x.is_empty() => (x, &op[x.len()..]), _ => (op, "") };
        let (w, s) = self.int(t).ok_or_else(|| format!("the operator {op} on something that is no whole number"))?;
        if w == 0 && (!mode.is_empty() || matches!(base, "&" | "|" | "^")) { return Err(format!("the operator {op} on a number whose width is not known here")); }
        let r = match base {
            "+" | "-" | "*" => format!("{a} {base} {b}"),
            "/" => format!("Int.tdiv {a} {b}"),
            "%" => format!("Int.tmod {a} {b}"),
            "<<" => format!("Gab.shl {a} {b}"),
            ">>" => format!("Gab.shr {a} {b}"),
            "&" | "|" | "^" => format!("Gab.bit{} {w} ({}) {a} {b}", if s { "S" } else { "U" }, match base { "&" => "· &&& ·", "|" => "· ||| ·", _ => "· ^^^ ·" }),
            _ => return Err(format!("the operator {op}")),
        };
        Ok(match mode {
            "" => format!("({r})"),
            "%" => format!("(Gab.wrap{} {w} ({r}))", if s { "S" } else { "U" }),
            "|" => format!("(Gab.clamp {} ({r}))", if s { format!("(-2 ^ {}) (2 ^ {} - 1)", w - 1, w - 1) } else { format!("0 (2 ^ {w} - 1)") }),
            _ => return Err(format!("the operator {op}, which may fail")),
        })
    }

    pub fn prop(&mut self, e: &Ex) -> R<String> {
        let (n, w) = (self.out.len(), self.writes);
        let s = self.prop_in(e, &Fails::None)?;
        if self.out.len() != n || self.writes != w { return Err("an effect in a condition".into()); }
        Ok(s)
    }
    /// A condition as a proposition.
    pub fn prop_in(&mut self, e: &Ex, f: &Fails) -> R<String> {
        match &e.k {
            K::Bin(op, a, b) if matches!(&**op, "&&" | "||" | "==>") => {
                if self.acts(b) { return Err(format!("an effect behind `{op}`")); }
                let (a, b) = (self.prop_in(a, f)?, self.prop_in(b, f)?);
                Ok(format!("{} {} {}", p1(&a), match &**op { "&&" => "∧", "||" => "∨", _ => "→" }, p1(&b)))
            }
            K::Bin(op, a, b) if matches!(&**op, "==" | "!=" | "<" | "<=" | ">" | ">=") => {
                if [a, b].iter().any(|x| x.ty.as_ref().is_some_and(|t| is_float(ntype(&bare(t))))) { return Err("a comparison of floats".into()); }
                if let (true, K::Lit(..), Some(true)) = (matches!(&**op, "==" | "!="), &b.k, a.ty.as_ref().map(|t| ntype(&bare(t)) == "bool")) { let y = self.val(b, f)?; let x = self.prop_in(a, f)?; return Ok(if (y == "true") == (&**op == "==") { x } else { format!("¬{}", p1(&x)) }); }
                if &**op == "==" { if let (Some((x, i)), Some((y, j))) = (elements(a), elements(b)) { let (x, y) = (if i { self.old(x)? } else { self.pure(x)? }, if j { self.old(y)? } else { self.pure(y)? }); return Ok(format!("List.Perm {} {}", p1(&x), p1(&y))); } }
                let v = self.many(&[(a.clone(), None), (b.clone(), None)], f)?;
                Ok(format!("{} {} {}", p1(&v[0]), match &**op { "==" => "=", "!=" => "≠", "<=" => "≤", ">=" => "≥", o => o }, p1(&v[1])))
            }
            K::Un(op, a) if &**op == "!" => { let s = self.prop_in(a, f)?; Ok(format!("¬{}", p1(&s))) }
            K::Quant(all, names, over, body) => {
                if !self.clause { return Err("`forall` outside of a clause".into()); }
                let base = self.vars.len();
                let r = (|| {
                    let (q, sep) = if *all { ("∀", "→") } else { ("∃", "∧") };
                    if let (K::Rng(op, lo, hi), 1) = (&over.k, names.len()) {
                        let (lo, hi) = (self.pure(lo)?, self.pure(hi)?);
                        let v = self.bind(&names[0], named("usize"), None);
                        let v = self.vars[v].lean.clone();
                        let b = self.prop(body)?;
                        return Ok(format!("{q} {v} : Int, {lo} ≤ {v} {sep} {v} {} {hi} {sep} {}", if &**op == "..<" { "<" } else { "≤" }, p1(&b)));
                    }
                    let el = over.ty.as_ref().and_then(element);
                    if let (Some(el), 1) = (el, names.len()) {
                        let xs = self.pure(over)?;
                        let v = self.bind(&names[0], el, None);
                        let v = self.vars[v].lean.clone();
                        let b = self.prop(body)?;
                        return Ok(format!("{q} {v} ∈ {}, {}", p1(&xs), p1(&b)));
                    }
                    Err("this form of `forall`".to_string())
                })();
                self.vars.truncate(base);
                r
            }
            K::Call(c) if self.before.is_some() || matches!(&c.f.k, K::Id(n) if &**n == "unchanged") => {
                if let (K::Id(n), 1) = (&c.f.k, c.a.len()) {
                    if &**n == "unchanged" {
                        let x = &c.a[0].1;
                        if let K::Call(i) = &x.k { if matches!(&i.f.k, K::Id(n) if &**n == "elements") { let (new, old) = (self.pure(&i.a[0].1)?, self.old(&i.a[0].1)?); return Ok(format!("List.Perm {} {}", p1(&new), p1(&old))); } }
                        let (new, old) = (self.pure(x)?, self.old(x)?);
                        return Ok(format!("{} = {}", p1(&new), p1(&old)));
                    }
                }
                let v = self.val(e, f)?;
                Ok(format!("{} = true", p1(&v)))
            }
            K::Lit(_, s, _) if &**s == "true" => Ok("True".into()),
            K::Lit(_, s, _) if &**s == "false" => Ok("False".into()),
            _ => { if e.ty.as_ref().is_some_and(|t| ntype(&bare(t)) != "bool") { return Err(format!("a condition of the type {}", show(e.ty.as_ref().unwrap()))); } let v = self.val(e, f)?; Ok(format!("{} = true", p1(&v))) }
        }
    }
    /// `e` before the call.
    fn old(&mut self, e: &Ex) -> R<String> {
        let b = self.before.clone().ok_or("`old` outside of what a function ensures")?;
        let kept: Vec<_> = self.vars.iter().map(|v| v.lean.clone()).collect();
        for (n, k) in &b { for i in 0..self.vars.len() { if self.vars[i].name == *n { self.vars[i].lean = kept[*k].clone(); } } }
        let r = self.pure(e);
        for (v, k) in self.vars.iter_mut().zip(kept) { v.lean = k; }
        r
    }

    // ---- places

    pub fn place(&mut self, e: &Ex) -> R<Place> {
        match &e.k {
            K::Id(n) => { let v = self.find(n).ok_or_else(|| format!("the place {n}, which is no variable of the function"))?; Ok(self.vars[v].alias.clone().unwrap_or(Place { var: v, way: vec![] })) }
            K::Un(o, a) if o.starts_with('&') || &**o == "*" => self.place(a),
            K::Gen(a, _) => self.place(a),
            K::Fld(a, n) => { let t = a.ty.as_ref().map(bare).ok_or("a field")?; if !matches!(&*t, Tk::N(_, _, Some(_), _)) { return Err(format!("a write into a part of a {}", show(&t))); } let mut p = self.place(a)?; p.way.push(Step::Fld(word(n))); Ok(p) }
            K::Idx(a, i) => {
                if a.ty.as_ref().and_then(element).is_none() { return Err("a write into this place".into()); }
                let mut p = self.place(a)?;
                if let K::Rng(..) = &i.k { let v = self.read(&p); let (lo, hi) = self.ends(i, &v)?; p.way.push(Step::Part(p1(&lo), p1(&hi))); } else { let v = self.pure(i)?; p.way.push(Step::At(p1(&v))); }
                Ok(p)
            }
            _ => Err("a write into this place".into()),
        }
    }
    /// The same place whatever happens to the numbers in it later.
    pub fn still(&mut self, mut p: Place) -> Place {
        for s in &mut p.way {
            let mut keep = |l: &mut Self, x: &mut String| if x.parse::<i64>().is_err() { let n = l.tmp("i"); l.line(format!("let {n} : Int := {x}")); *x = n; };
            match s { Step::At(i) => keep(self, i), Step::Part(a, b) => { keep(self, a); keep(self, b); } _ => {} }
        }
        p
    }
    pub fn read(&self, p: &Place) -> String {
        if let (Some(a), true) = (&self.vars[p.var].alias, p.way.is_empty()) { return self.read(&a.clone()); }
        p.way.iter().fold(self.vars[p.var].lean.clone(), |s, w| match w { Step::Fld(f) => format!("{s}.{f}"), Step::At(i) => format!("(Gab.get {s} {i})"), Step::Part(a, b) => format!("(Gab.slice {s} {a} {b})") })
    }
    pub fn write(&mut self, p: &Place, v: &str) -> R<()> {
        fn put(cur: &str, way: &[Step], v: &str) -> String {
            match way.split_first() {
                None => p1(v),
                Some((Step::Fld(f), r)) => format!("{{ {cur} with {f} := {} }}", put(&format!("{cur}.{f}"), r, v)),
                Some((Step::At(i), r)) => format!("(Gab.set {cur} {i} {})", put(&format!("(Gab.get {cur} {i})"), r, v)),
                Some((Step::Part(a, b), r)) => format!("(Gab.splice {cur} {a} {})", put(&format!("(Gab.slice {cur} {a} {b})"), r, v)),
            }
        }
        let (n, t) = (self.vars[p.var].lean.clone(), self.vars[p.var].ty.clone());
        let t = self.ty(&t)?;
        let x = if p.way.is_empty() { v.to_string() } else { put(&n, &p.way, v) };
        self.line(format!("let {n} : {t} := {x}"));
        self.wrote.insert(p.var);
        self.writes += 1;
        Ok(())
    }

    // ---- calls

    fn case(&mut self, n: &str, a: &Args, e: &Ex, f: &Fails) -> R<String> {
        let t = e.ty.as_ref().map(bare).ok_or("a case without a type")?;
        let vs: Vec<_> = a.iter().map(|x| (x.1.clone(), None)).collect();
        let vs = self.many(&vs, f)?;
        if optional(&t).is_some() { return Ok(if n == "some" { format!("(some {})", p1(&vs[0])) } else { "none".into() }); }
        let Tk::N(_, _, Some(d), _) = &*t else { return Err(format!("the case {n} of a {}", show(&t))) };
        self.ty(&t)?;
        if !self.p.d(*d).cases.iter().any(|c| &*c.0 == n) { return Err(format!("the case {n} of a {}", show(&t))); }
        let s = format!("{}.{}", self.name_of(*d), word(n));
        Ok(if vs.is_empty() { s } else { format!("({s} {})", vs.iter().map(|v| p1(v)).collect::<Vec<_>>().join(" ")) })
    }

    fn call(&mut self, c: &Call, e: &Ex, f: &Fails) -> R<String> {
        let mut g = &c.f;
        while let K::Gen(x, _) = &g.k { g = x; }
        if let K::Dot(n) = &g.k { return self.case(n, &c.a, e, f); }
        if let (K::Id(n), 1, None) = (&g.k, c.a.len(), &c.recv) { if &**n == "old" && self.before.is_some() { return self.old(&c.a[0].1); } }
        // A function that is a value here.
        if let K::Id(n) = &g.k { if let Some(v) = self.find(n) { let es: Vec<_> = c.a.iter().map(|a| (a.1.clone(), None)).collect(); let vs = self.many(&es, f)?; return Ok(format!("({}{})", self.vars[v].lean, vs.iter().map(|v| format!(" {}", p1(v))).collect::<String>())); } }
        let Some(d) = c.fun else {
            let t = e.ty.as_ref().map(bare).ok_or("a call without a type")?;
            let Tk::N(_, _, Some(d), _) = &*t else { return Err("a call of this form".into()) };
            if &*self.p.d(*d).kind != "record" { return Err("a call of this form".into()); }
            self.ty(&t)?;
            let fs = self.p.d(*d).fields.clone();
            let mut es = vec![];
            for (k, (n, t)) in fs.iter().enumerate() { let a = c.a.iter().find(|a| a.0.as_deref() == Some(n)).or_else(|| c.a.get(k).filter(|a| a.0.is_none())).ok_or_else(|| format!("the field {n} without a value"))?; es.push((a.1.clone(), Some(t.clone()))); }
            let vs = self.many(&es, f)?;
            if fs.is_empty() { return Ok(format!("{}.mk", self.name_of(*d))); }
            let lt = self.ty(&t)?;
            return Ok(format!("({{ {} }} : {lt})", fs.iter().zip(vs).map(|(n, v)| format!("{} := {v}", word(&n.0))).collect::<Vec<_>>().join(", ")));
        };
        let x = self.p.d(d);
        // The arguments in the order of the parameters.
        let ps = x.sig.clone().ok_or_else(|| format!("the call of {}", x.name))?.0;
        let mut free = c.a.iter().filter(|a| a.0.is_none()).map(|a| a.1.clone());
        let mut args: Vec<Ex> = vec![];
        for (k, (n, _)) in ps.iter().enumerate() {
            let recv = c.recv.as_ref().filter(|_| k == 0 && c.a.len() + 1 == ps.len());
            args.push(match recv { Some(r) => r.clone(), None => c.a.iter().find(|a| a.0.as_deref() == Some(&**n)).map(|a| a.1.clone()).or_else(|| free.next()).ok_or_else(|| format!("the argument {n} of {}", x.name))? });
        }
        if x.body.is_none() || x.at.0.contains("SYNTAX") { return self.known(d, &args, e, f); }
        let s = self.shape_of(d)?;
        // A function that is given stands in the binding of the call, not at its place.
        for (a, (_, t)) in args.iter_mut().zip(&s.params) {
            if let (K::Uninit, Tk::G(g)) = (&a.k, &*behind(t)) {
                let to = c.b.get(g).map(|t| plain(t)).ok_or("a function that is given")?;
                let n: Str = match &*to { Tk::G(h) => self.vars.iter().find(|v| matches!(&*v.ty, Tk::G(x) if x == h)).map(|v| v.name.as_str().into()).ok_or("a function that is given")?, _ => show(&to).into() };
                *a = Arc::new(E { k: K::Id(n), l: a.l, ty: Some(t.clone()), steps: 0 });
            }
        }
        if d == self.fun {
            self.selfcall = true;
            self.selves.push(args.clone());
        } else if let Err(w) = self.function(d) { return Err(format!("{}, which it calls, is not translated: {w}", self.name_of(d).trim_start_matches("Prog."))); }
        let mut places = vec![];
        for &m in &s.muts { let p = self.place(&args[m])?; places.push(if s.muts.len() + s.fail.iter().count() > 0 { self.still(p) } else { p }); }
        let es: Vec<_> = args.iter().zip(&s.params).enumerate().map(|(k, (a, p))| (if s.muts.contains(&k) { strip(a).clone() } else { a.clone() }, Some(p.1.clone()))).collect();
        let vs = self.many(&es, f)?;
        let mut nums = String::new();
        for (g, b) in &x.gens { if let Gen::Number = self.gen_of(g, b, x.m)? {
            let t = c.b.get(g).ok_or_else(|| format!("the number {g} of the call"))?;
            let s = show(t);
            let k = match crate::emit::types::const_of(self.p, &s) { Some(k) => k.to_string(), None if self.gens.contains(&s) => s, None => return Err(format!("the number {g} of the call")) };
            nums.push(' '); nums.push_str(&k);
        } }
        let call = if d == self.fun { if vs.len() == 1 { format!("self {}", p1(&vs[0])) } else { format!("self ({})", vs.join(", ")) } } else { format!("{}{nums}{}", self.name_of(d), vs.iter().map(|v| format!(" {}", p1(v))).collect::<String>()) };
        let unit = self.ty(&s.res)? == "Unit";
        if s.muts.is_empty() && s.fail.is_none() { return Ok(format!("({call})")); }
        let mut names = vec![];
        let r = if s.fail.is_some() || !unit { let n = self.tmp("r"); names.push(n.clone()); Some(n) } else { None };
        let news: Vec<String> = places.iter().map(|_| self.tmp("m")).collect();
        names.extend(news.iter().cloned());
        self.line(format!("let {} := {call}", if names.len() == 1 { names[0].clone() } else { format!("({})", names.join(", ")) }));
        for (p, n) in places.iter().zip(&news) { self.write(p, n)?; }
        match (s.fail, r) { (Some(ft), Some(r)) => self.failing(&r, &ft, f, unit), (None, Some(r)) => Ok(r), _ => Ok("()".into()) }
    }

    /// A result that may be a failure: its value, after the lines that say what follows a failure.
    pub fn failing(&mut self, r: &str, ft: &Ty, f: &Fails, unit: bool) -> R<String> {
        let v = if unit { "_".to_string() } else { self.tmp("v") };
        let give = if unit { "()".to_string() } else { v.clone() };
        match f {
            Fails::Raw => Ok(r.to_string()),
            Fails::None | Fails::End(End::None) => Err("a failure without an answer".into()),
            Fails::End(End::Val(x)) => { let y = self.pure(x)?; Ok(format!("(match {r} with | .ok v => v | .error _ => {y})")) }
            Fails::End(End::Block(n, b)) => {
                self.line(format!("match {r} with"));
                let base = self.vars.len();
                let n = match n { Some(n) => { let k = self.bind(n, ft.clone(), None); self.vars[k].lean.clone() } None => "_".into() };
                self.line(format!("| .error {n} =>"));
                self.ind += 1;
                let b = b.clone();
                self.block(&b, &|_| Err("a failure whose answer goes on".into()))?;
                self.ind -= 1;
                self.vars.truncate(base);
                self.line(format!("| .ok {v} =>"));
                self.ind += 1;
                Ok(give)
            }
            Fails::Up => {
                let mine = self.shape.fail.clone().ok_or("`?` in a function that does not fail")?;
                if self.ty(&mine)? != self.ty(ft)? { return Err("a failure that becomes another one".into()); }
                self.line(format!("match {r} with"));
                self.left = true;
                let t = self.finish(Some(("e", true)))?;
                self.line(format!("| .error e => {t}"));
                self.line(format!("| .ok {v} =>"));
                self.ind += 1;
                Ok(give)
            }
        }
    }

    /// Operations of the language.
    fn known(&mut self, d: usize, args: &[Ex], e: &Ex, f: &Fails) -> R<String> {
        let x = self.p.d(d);
        let (owner, name) = x.known();
        let what = format!("{}{}{}", if owner.is_empty() { &self.p.m(x.m).name } else { owner }, ".", x.name);
        if (owner, name) == ("slice", "copy_from") || name == "copy_from" && args.len() == 2 {
            let p = self.place(&args[0])?;
            let v = self.val(&args[1], f)?;
            self.write(&p, &v)?;
            return Ok("()".into());
        }
        if name == "swap" && args.len() == 3 {
            let p = self.place(&args[0])?;
            let v = self.many(&[(args[1].clone(), None), (args[2].clone(), None)], f)?;
            let cur = self.read(&p);
            self.write(&p, &format!("Gab.swap {} {} {}", p1(&cur), p1(&v[0]), p1(&v[1])))?;
            return Ok("()".into());
        }
        if args.iter().any(|a| matches!(&a.k, K::Un(o, _) if o.contains("mut"))) { return Err(format!("the operation {what}")); }
        let es: Vec<_> = args.iter().map(|a| (a.clone(), None)).collect();
        let v: Vec<String> = self.many(&es, f)?.iter().map(|v| p1(v)).collect();
        let num = self.int(&e.ty).or_else(|| args.first().and_then(|a| self.int(&a.ty)));
        Ok(match (name, v.len(), num) {
            ("min" | "max", 2, Some(_)) => format!("({name} {} {})", v[0], v[1]),
            ("leading_zeros", 1, _) => { let (w, s) = self.int(&args[0].ty).filter(|w| w.0 > 0 && !w.1).ok_or("the zeros of this number")?; let _ = s; format!("((BitVec.ofInt {w} {}).clz.toNat : Int)", v[0]) }
            ("count_ones", 1, _) => { let (w, _) = self.int(&args[0].ty).filter(|w| w.0 > 0).ok_or("the ones of this number")?; format!("((BitVec.ofInt {w} {}).cpop.toNat : Int)", v[0]) }
            ("abs", 1, Some((w, _))) => { let _ = w; format!("(Int.natAbs {} : Int)", v[0]) }
            ("copy", 1, _) if owner == "value" => v[0].clone(),
            ("rotate_left" | "rotate_right", 2, Some((w, false))) => format!("(((BitVec.ofInt {w} {}).{} ({} : Int).toNat).toNat : Int)", v[0], if name == "rotate_left" { "rotateLeft" } else { "rotateRight" }, v[1]),
            ("is_none", 1, _) => format!("(decide ({} = none))", v[0]),
            ("is_some", 1, _) => format!("(decide ({} ≠ none))", v[0]),
            ("or", 2, _) if args[0].ty.as_ref().and_then(optional).is_some() => format!("({}.getD {})", v[0], v[1]),
            ("select", 3, _) => { let c = self.prop(&args[0])?; format!("(if {c} then {} else {})", v[1], v[2]) }
            ("wrap", 1, _) => { let (w, s) = self.int(&e.ty).ok_or("a cut value")?; format!("(Gab.wrap{} {w} {})", if s { "S" } else { "U" }, v[0]) }
            ("saturate", 1, _) => { let (w, s) = self.int(&e.ty).ok_or("a cut value")?; if s { format!("(Gab.clamp (-2 ^ {0}) (2 ^ {0} - 1) {1})", w - 1, v[0]) } else { format!("(Gab.clamp 0 (2 ^ {w} - 1) {})", v[0]) } }
            ("same_bits", 2, _) if self.before.is_some() || true => format!("decide ({} = {})", v[0], v[1]),
            _ => return Err(format!("the operation {what}{}", if x.body.is_some() { format!(" of {}", x.at.0) } else { String::new() })),
        })
    }
}
