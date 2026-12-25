//! The checker of the stage and its translation to core text. `sab` names a deliberate mistake; the tests have to notice each.
use super::{facts::*, syntax::*};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
#[derive(Clone)]
pub struct Set {
    pub sab: &'static str,
    pub own: std::sync::Arc<HashSet<String>>,
}
#[derive(Clone, PartialEq)]
pub enum K {
    Word(&'static str),
    Array,
    Pending,
}
#[derive(Clone)]
struct V {
    k: K,
    r: String,
    n: String,
    mu: bool,
    live: bool,
    max: i128,
}
#[derive(Clone)]
pub enum D {
    Domain,
    Party(u64),
    Channel(u64, S),
    Question(u64, S),
    Fn,
}
impl D {
    pub fn number(&self) -> Option<u64> {
        if let D::Channel(n, _) | D::Question(n, _) = self {
            Some(*n)
        } else {
            None
        }
    }
    fn word(&self) -> &'static str {
        match self {
            D::Domain => "domain",
            D::Party(_) => "party",
            D::Channel(..) => "channel",
            D::Question(..) => "question",
            D::Fn => "fn",
        }
    }
}
pub struct C<'a> {
    z: &'a Set,
    l: Vec<String>,
    n: usize,
    pub dl: BTreeMap<S, D>,
    used: HashSet<S>,
    mem: i128,
    v: BTreeMap<S, V>,
    f: Facts,
    ids: HashMap<String, u32>,
    tmp: Vec<u32>,
    asked: HashSet<S>,
    inside: usize,
    ways: Vec<Facts>,
    pub text: String,
}
const ROWS: [u32; 14] = [3, 7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 31, 56];
fn neg(o: &str, z: &Set) -> &'static str {
    match o {
        "<" => {
            if z.sab == "opposite of < is >" {
                ">"
            } else {
                ">="
            }
        }
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        "==" => "!=",
        _ => "==",
    }
}
fn bare(mut e: &E) -> &E {
    while let E::As(x, _) = e {
        e = x;
    }
    e
}
fn is(t: &Ty, n: &str) -> bool {
    &*t.n == n && t.a.is_empty()
}
fn word_ty(t: &Ty) -> Option<&'static str> {
    if is(t, "u64") {
        Some("u64")
    } else if is(t, "usize") {
        Some("usize")
    } else {
        None
    }
}
/// the comparisons of a condition, from left to right
pub fn parts(c: &E) -> Vec<&E> {
    if let E::And(a, b) = c {
        let mut v = parts(a);
        v.extend(parts(b));
        v
    } else {
        vec![c]
    }
}
pub fn check(src: &str, z: &Set) -> R<(String, BTreeMap<S, D>)> {
    let c = C::new(&read(src)?, z)?;
    Ok((c.text, c.dl))
}
impl<'a> C<'a> {
    fn new(p: &File, z: &'a Set) -> R<C<'a>> {
        let mut s = C {
            z,
            l: vec![],
            n: 0,
            dl: BTreeMap::new(),
            used: HashSet::new(),
            mem: 0,
            v: BTreeMap::new(),
            f: Facts::default(),
            ids: HashMap::new(),
            tmp: vec![],
            asked: HashSet::new(),
            inside: 0,
            ways: vec![],
            text: String::new(),
        };
        let (mut np, mut nk) = (0u64, 0u64);
        let mut order: Vec<S> = vec![];
        let mut dom = false;
        for (n, t, a, to) in &p.ds {
            if s.dl.contains_key(n) {
                return no("name-twice", &**n);
            }
            if z.own.contains(&**n) {
                return no("name-twice", &**n);
            }
            let named = |i: usize, w: &str| a.get(i).map_or(false, |x| x.0.as_deref() == Some(w));
            let public = named(0, "level") && a[0].1 == E::Dot("public".into());
            let d = if is(t, "domain") {
                if dom || to.is_some() || a.len() != 2 || !public || !named(1, "memory") {
                    return no("not-in-model", &**n);
                }
                let E::Int(m) = a[1].1 else { return no("not-in-model", &**n) };
                dom = true;
                s.mem = m as i128 / 8;
                D::Domain
            } else if is(t, "party") {
                if to.is_some() || a.len() != 1 || !public {
                    return no("not-in-model", &**n);
                }
                np += 1;
                D::Party(np)
            } else if t.a.iter().all(|x| is(x, "u64"))
                && (&*t.n == "channel" && t.a.len() == 1 || &*t.n == "question" && t.a.len() == 2)
            {
                let Some(E::Id(q)) = to else { return no("not-in-model", &**n) };
                if !a.is_empty() {
                    return no("not-in-model", &**n);
                }
                nk += 1;
                if &*t.n == "channel" {
                    D::Channel(nk, q.clone())
                } else {
                    D::Question(nk, q.clone())
                }
            } else {
                return no("not-in-model", format!("{t:?}"));
            };
            s.dl.insert(n.clone(), d);
            order.push(n.clone());
        }
        if np == 0 && z.sab != "no party needed" {
            return no("not-in-model", "no party");
        }
        let mut ch: Vec<String> = vec![];
        for n in &order {
            let q = match &s.dl[n] {
                D::Channel(_, q) | D::Question(_, q) => q.clone(),
                _ => continue,
            };
            let k = match s.dl.get(&q) {
                None => return no("name-unknown", &*q),
                Some(D::Party(k)) => *k,
                _ => return no("type-mismatch", &*q),
            };
            s.used.insert(q);
            let i = s.dl[n].number().expect("number");
            if z.sab != "channel not declared" || i != nk {
                ch.push(format!("channel {i} {} 0", if z.sab == "party of another channel" { k % np + 1 } else { k }));
            }
        }
        let e = match &p.on {
            E::Call(f, a) if **f == E::Id("start".into()) && a.len() == 1 && a[0].0.as_deref() == Some("domain") => {
                match &a[0].1 {
                    E::Id(e) => e.clone(),
                    _ => return no("not-in-model", "on"),
                }
            }
            _ => return no("not-in-model", "on"),
        };
        match s.dl.get(&e) {
            None => return no("name-unknown", &*e),
            Some(D::Domain) => {}
            _ => return no("type-mismatch", &*e),
        }
        if s.dl.contains_key(&p.name) {
            return no("name-twice", &*p.name);
        }
        if z.own.contains(&*p.name) {
            return no("name-twice", &*p.name);
        }
        s.used.insert(e);
        s.dl.insert(p.name.clone(), D::Fn);
        s.used.insert(p.name.clone());
        order.push(p.name.clone());
        if !s.block(&p.b)? {
            s.gone(None, "value-leaked")?;
        }
        if z.sab != "no last stop" {
            s.out("stop");
        }
        for n in &order {
            if !s.used.contains(n) {
                return no("value-unused", &**n);
            }
        }
        let mut h: Vec<String> = vec!["domain 0 0".into(), "level 0 0".into(), String::new()];
        h.extend(
            ROWS.iter()
                .filter(|r| !(z.sab == "row 13" && **r == 13 || z.sab == "row 27" && **r == 27))
                .map(|r| format!("row {r}")),
        );
        for i in 1..=np {
            h.push(format!("outside {i} 0"));
            if z.sab != "party in the domain of the program" {
                h.push(format!("domain {i} {i}"));
            }
            if z.sab != "no confined" {
                h.push(format!("confined {i}"));
            }
        }
        h.extend(ch);
        let mut q = "sends 0".to_string();
        for i in 1..=nk {
            q += &format!(" {i}");
        }
        h.push(q);
        let mut q = "asks 0".to_string();
        for n in &order {
            if let D::Question(k, _) = &s.dl[n] {
                q += &format!(" {k}");
            }
        }
        h.push(q);
        h.push(format!("entry 0 {}", h.len() + 1 + (z.sab == "entry one line late") as usize));
        let body = number(&s.l.join("\n"));
        let regs = body
            .split(|c: char| !c.is_ascii_alphanumeric())
            .filter_map(|w| w.strip_prefix('r')?.parse::<i128>().ok())
            .max()
            .map_or(0, |m| m + 1);
        let depth = body
            .chars()
            .fold((0i128, 0i128), |(d, m), c| match c {
                '(' => (d + 1, m.max(d + 1)),
                ')' => (d - 1, m),
                _ => (d, m),
            })
            .1;
        h[2] = format!(
            "memlimit 0 {}",
            s.mem
                + if z.sab == "no room for the image" {
                    0
                } else if z.sab == "no room for intermediate values" {
                    pages(regs)
                } else {
                    pages(regs + depth)
                }
        );
        if s.mem + pages(regs + depth) > 1i128 << 38 {
            return no("budget-exceeded", "memlimit");
        }
        s.l.clear();
        s.text = h.iter().map(|x| format!("declare {x}")).chain([body]).collect::<Vec<_>>().join("\n");
        if s.text.chars().count() > 1 << 24 {
            return no("limit-exceeded", "text");
        }
        Ok(s)
    }
    fn b(&self, n: &str) -> bool {
        self.z.sab == n
    }
    // ---- text
    fn reg(&mut self) -> String {
        self.n += 1;
        format!("${}", self.n)
    }
    fn out(&mut self, l: impl Into<String>) {
        self.l.push(l.into());
    }
    fn tx(&self, e: &E) -> String {
        match e {
            E::Int(n) => n.to_string(),
            E::Id(n) => self.v[n].r.clone(),
            E::Fld(a, _) => {
                if let E::Id(n) = &**a {
                    self.v[n].n.clone()
                } else {
                    String::new()
                }
            }
            E::As(a, _) => self.tx(a),
            E::Bin(o, a, b) => format!("({} {} {})", self.tx(a), &o[..1], self.tx(b)),
            _ => String::new(),
        }
    }
    fn txc(&self, c: &E) -> String {
        let E::Cmp(o, a, b) = c else { return String::new() };
        let (a, b) = (self.tx(a), self.tx(b));
        match *o {
            "==" => format!("({a} = {b})"),
            "!=" => format!("(({a} = {b}) = 0)"),
            "<" => format!("({a} < {b})"),
            "<=" => {
                if self.b("<= without equality") {
                    format!("({a} < {b})")
                } else {
                    format!("(({b} < {a}) = 0)")
                }
            }
            ">" => {
                if self.b("> not turned round") {
                    format!("({a} < {b})")
                } else {
                    format!("({b} < {a})")
                }
            }
            _ => format!("(({a} < {b}) = 0)"),
        }
    }
    fn test(&mut self, r: &str, c: &E) {
        for (i, x) in parts(c).into_iter().enumerate() {
            let t = self.txc(x);
            if self.b("&& computes both sides") {
                self.out(if i > 0 { format!("{r} = ({r} & {t})") } else { format!("{r} = {t}") });
                continue;
            }
            if i > 0 {
                self.out(format!("if {r} {{"));
            }
            self.out(format!("{r} = {t}"));
            if i > 0 {
                self.out("}");
            }
        }
    }
    // ---- types
    fn comparisons<'e>(&self, c: &'e E) -> R<Vec<&'e E>> {
        let v = parts(c);
        for x in &v {
            if !matches!(x, E::Cmp(..)) {
                self.own(x)?;
                return no("type-mismatch", "a number is no condition");
            }
        }
        Ok(v)
    }
    fn var(&self, n: &str) -> R<&V> {
        match self.v.get(n) {
            Some(v) => Ok(v),
            None => no(if self.dl.contains_key(n) { "type-mismatch" } else { "name-unknown" }, n),
        }
    }
    fn alive(&self, n: &str, k: K) -> R<&V> {
        let x = self.var(n)?;
        if x.k != k {
            return no("type-mismatch", n);
        }
        if !x.live && !self.b("two answers from one") {
            return no("used-after-move", n);
        }
        Ok(x)
    }
    fn own(&self, e: &E) -> R<Option<&'static str>> {
        match e {
            E::Int(_) => Ok(None),
            E::Id(n) => {
                if let K::Word(t) = self.var(n)?.k {
                    Ok(Some(t))
                } else {
                    no("type-mismatch", &**n)
                }
            }
            E::Fld(a, f) if &**f == "len" && matches!(**a, E::Id(_)) => {
                let E::Id(n) = &**a else { return no("not-in-model", "") };
                if self.b("length after free") {
                    self.var(n)?;
                } else {
                    self.alive(n, K::Array)?;
                }
                Ok(Some("usize"))
            }
            E::As(a, t) => {
                self.own(a)?;
                match word_ty(t) {
                    Some(t) => Ok(Some(t)),
                    None => no("not-in-model", ""),
                }
            }
            E::Bin(_, a, b) => self.same(a, b),
            _ => no("not-in-model", ""),
        }
    }
    fn same(&self, a: &E, b: &E) -> R<Option<&'static str>> {
        let (a, b) = (self.own(a)?, self.own(b)?);
        if a.is_some() && b.is_some() && a != b {
            return no("type-mismatch", "");
        }
        Ok(a.or(b))
    }
    fn typed(&self, e: &E, want: Option<&'static str>, none: Option<&'static str>) -> R<&'static str> {
        let t = self.own(e)?;
        if t.is_some() && want.is_some() && t != want {
            return no("type-mismatch", "");
        }
        t.or(want).or(none).ok_or_else(|| Er("type-needed", String::new()))
    }
    // ---- decisions
    fn id(&mut self, n: &str) -> u32 {
        let k = self.ids.len() as u32 + 1;
        *self.ids.entry(n.into()).or_insert(k)
    }
    fn temp(&mut self) -> u32 {
        let k = self.ids.len() as u32 + 1;
        self.ids.insert(format!("${k}#"), k);
        self.tmp.push(k);
        k
    }
    fn res(&mut self, cl: bool) -> R<Tm> {
        if cl {
            return no("not-in-model", "no term");
        }
        let n = self.temp();
        self.f.new_name(n);
        Ok((n, 0))
    }
    fn need(&self, p: bool, name: &'static str, cl: bool) -> R<()> {
        if !p && !self.f.bad {
            return no(if cl { "not-in-model" } else { name }, "");
        }
        Ok(())
    }
    fn term(&mut self, e: &E, cl: bool) -> R<Tm> {
        let (o, x, y) = match e {
            E::Int(n) => return Ok((0, *n as i128)),
            E::Id(n) => return Ok((self.id(n), 0)),
            E::Fld(a, _) => {
                let E::Id(n) = &**a else { return no("not-in-model", "") };
                return Ok((self.id(&format!("{n}.len")), 0));
            }
            E::As(a, _) => return self.term(a, cl),
            E::Bin(o, x, y) => (*o, x, y),
            _ => return no("not-in-model", ""),
        };
        let (a, b) = (self.term(x, cl)?, self.term(y, cl)?);
        let wrap = o.len() == 2;
        let o = &o[..1];
        let known = a.0 == 0 && b.0 == 0;
        if self.f.bad && !known {
            return self.res(false);
        }
        let (a0, a1, b0, b1) =
            if known { (a.1, a.1, b.1, b.1) } else { (self.f.lo(a), self.f.hi(a), self.f.lo(b), self.f.hi(b)) };
        let mu = |x: i128, y: i128| x.checked_mul(y).unwrap_or(i128::MAX);
        let ok = match o {
            "+" => a1 + b1 < M || self.b("overflow of +"),
            "-" => (if known { b.1 <= a.1 } else { self.f.le(b, a, 0) }) || self.b("overflow of -"),
            "*" => mu(a1, b1) < M || self.b("overflow of *"),
            "/" => b0 >= 1 || self.b("zero divisor"),
            _ => b0 >= 1 || self.b("zero remainder"),
        };
        if wrap && !ok {
            return self.res(cl);
        }
        if known && !ok {
            return no(
                if cl {
                    "not-in-model"
                } else if matches!(o, "/" | "%") {
                    "division-by-zero"
                } else {
                    "overflow-possible"
                },
                "of two numbers",
            );
        }
        self.need(ok, if matches!(o, "/" | "%") { "division-by-zero" } else { "overflow-possible" }, cl)?;
        if known {
            return Ok((
                0,
                match o {
                    "+" => a.1 + b.1,
                    "-" => a.1 - b.1 + self.b("constant with a wrong operator") as i128,
                    "*" => mu(a.1, b.1),
                    "/" => a.1 / b.1.max(1),
                    _ => a.1 % b.1.max(1),
                },
            ));
        }
        match o {
            "+" if b.0 == 0 => return Ok((a.0, a.1 + b.1)),
            "+" if a.0 == 0 => return Ok((b.0, a.1 + b.1)),
            "-" if b.0 == 0 => return Ok((a.0, a.1 - b.1)),
            "-" if a.0 == b.0 => return Ok((0, a.1 - b.1)),
            _ => {}
        }
        let (d0, d1) = if o == "-" {
            (self.f.get(b.0, a.0).map_or(0, |d| -d + a.1 - b.1), self.f.get(a.0, b.0).map(|d| d + a.1 - b.1))
        } else {
            (0, None)
        };
        let r = self.res(cl)?;
        let sh = |t: Tm, v: i128| (t.0, t.1 + v);
        let l = |v: i128| (0, v);
        let k: Vec<(Tm, Tm)> = match o {
            "+" => vec![
                (sh(a, b0), r),
                (r, sh(a, if self.b("sum too small") { b0 } else { b1 })),
                (sh(b, a0), r),
                (r, sh(b, a1)),
            ],
            "-" => {
                let mut k = vec![
                    (l(d0 + self.b("difference of two bounds") as i128), r),
                    (sh(a, -b1), r),
                    (r, sh(a, if self.b("difference too large") { -b1 } else { -b0 })),
                ];
                k.extend(d1.map(|d| (r, l(d))));
                k
            }
            "*" => {
                let mut k = vec![(l(mu(a0, b0)), r), (r, l(mu(a1, if self.b("product too small") { b0 } else { b1 })))];
                if b0 >= 1 {
                    k.push((a, r));
                }
                if a0 >= 1 {
                    k.push((b, r));
                }
                k
            }
            "/" => vec![
                (l(a0 / b1.max(1)), r),
                (r, l(a1 / if self.b("quotient too small") { b1 } else { b0 }.max(1))),
                (r, a),
            ],
            _ => vec![(r, a), (r, sh(b, if self.b("remainder reaches the divisor") { -2 } else { -1 }))],
        };
        for (x, y) in k {
            self.f.addle(x, y, 0);
        }
        Ok(r)
    }
    /// decides the comparisons from left to right; with a name each one has to follow
    fn cond<'e>(&mut self, c: &'e E, name: Option<&'static str>, assume: bool) -> R<Vec<&'e E>> {
        let v = self.comparisons(c)?;
        let wrong = self.b("unequal is less");
        for x in &v {
            let E::Cmp(o, a, b) = x else { continue };
            if self.same(a, b)?.is_none() {
                return no("type-needed", "");
            }
            let cl = name.is_some() || assume;
            let (a, b) = (self.term(a, cl)?, self.term(b, cl)?);
            if let Some(n) = name {
                if !self.f.follows(o, a, b) {
                    return no(n, self.txc(x));
                }
            }
            self.f.know(o, a, b, wrong);
        }
        Ok(v)
    }
    fn opposite(&mut self, v: &[&E]) -> R<()> {
        if let (Some(E::Cmp(o, a, b)), true) = (v.last(), v.len() == 1 || self.b("opposite of a conjunction")) {
            let (a, b) = (self.term(a, false)?, self.term(b, false)?);
            let w = self.b("unequal is less");
            self.f.know(neg(o, self.z), a, b, w);
        }
        Ok(())
    }
    // ---- blocks
    fn gone(&self, keep: Option<&HashSet<S>>, name: &'static str) -> R<()> {
        for (n, x) in &self.v {
            if !matches!(x.k, K::Word(_)) && x.live && !keep.map_or(false, |k| k.contains(n)) {
                return no(name, &**n);
            }
        }
        Ok(())
    }
    fn lives(&self) -> Vec<S> {
        self.v.iter().filter(|x| !matches!(x.1.k, K::Word(_)) && x.1.live).map(|x| x.0.clone()).collect()
    }
    fn tidy(&mut self) {
        for t in std::mem::take(&mut self.tmp) {
            self.f.forget(t);
        }
    }
    /// a block inside: none if it ends, else its ways, each with the facts
    fn inner(&mut self, b: &[St]) -> R<Option<Vec<Facts>>> {
        let had: HashSet<S> = self.v.keys().cloned().collect();
        let end = self.block(b)?;
        let mut ways = None;
        if !end {
            self.gone(Some(&had), "value-leaked")?;
            let mut w = std::mem::take(&mut self.ways);
            let more: Vec<S> = self.v.keys().filter(|n| !had.contains(*n)).cloned().collect();
            for n in more {
                let (a, b) = (self.id(&n), self.id(&format!("{n}.len")));
                for f in w.iter_mut().chain([&mut self.f]) {
                    f.forget(a);
                    f.forget(b);
                }
            }
            ways = Some(w);
        }
        if !self.b("names outlive their block") {
            self.v.retain(|n, _| had.contains(n));
        }
        Ok(ways)
    }
    fn block(&mut self, b: &[St]) -> R<bool> {
        self.ways = vec![self.f.clone()];
        for (i, x) in b.iter().enumerate() {
            if self.stmt(x)? {
                if i + 1 < b.len() {
                    return no("value-unused", "");
                }
                return Ok(true);
            }
            self.tidy();
            if !matches!(x, St::If(..)) {
                self.ways = vec![self.f.clone()];
            }
        }
        Ok(false)
    }
    fn give(&mut self, n: &S, v: V) -> R<()> {
        if self.v.contains_key(n) || self.dl.contains_key(n) {
            return no("name-twice", &**n);
        }
        if self.z.own.contains(&**n) {
            return no("name-twice", &**n);
        }
        self.v.insert(n.clone(), v);
        Ok(())
    }
    fn word(&mut self, n: &S, r: String, mu: bool, t: &'static str) -> R<()> {
        self.give(n, V { k: K::Word(t), r, n: String::new(), mu, live: true, max: 0 })?;
        let i = self.id(n);
        self.f.new_name(i);
        Ok(())
    }
    fn handler(&mut self, h: &Option<Bl>, flag: &str) -> R<()> {
        let Some(h) = h else { return no("failure-unhandled", "") };
        let (f, v) = (self.f.clone(), self.v.clone());
        self.out(format!("if {flag} {{"));
        if self.inner(h)?.is_some() {
            return no("handler-falls-through", "");
        }
        self.out("}");
        self.f = f;
        self.v = v;
        Ok(())
    }
    fn index(&mut self, a: &E, i: &E) -> R<(String, String)> {
        let E::Id(n) = a else { return no("not-in-model", "") };
        if self.b("access after free") {
            self.var(n)?;
        } else {
            self.alive(n, K::Array)?;
        }
        self.typed(i, None, Some("usize"))?;
        let t = self.term(i, false)?;
        let len = (self.id(&format!("{n}.len")), 0);
        if !self.f.le(t, len, if self.b("index one too large") { 0 } else { -1 }) {
            return no("index-unproven", "");
        }
        let r = self.reg();
        let x = self.tx(i);
        self.out(format!("{r} = {x}"));
        Ok((self.v[n].r.clone(), r))
    }
    fn load(&mut self, r: &str, a: &E, i: &E) -> R<()> {
        let (a, i) = self.index(a, i)?;
        self.out(format!("load {r} {a} {i} na 0 1"));
        Ok(())
    }
    fn stmt(&mut self, x: &St) -> R<bool> {
        match x {
            St::Return => {
                if !self.b("leak at return") {
                    self.gone(None, "value-leaked")?;
                }
                self.out("stop");
                return Ok(true);
            }
            St::Assert(e) => {
                let r = self.reg();
                if self.b("assert not decided") {
                    self.cond(e, None, true)?;
                } else {
                    self.cond(e, Some("assert-unproven"), false)?;
                }
                self.test(&r, e);
                self.out(format!("assert {r}"));
            }
            St::Let(mu, n, t, e, h) => self.lett(*mu, n, t.as_ref(), e, h)?,
            St::Set(p, e) => self.assign(p, e)?,
            St::Do(e) => self.does(e)?,
            St::If(c, a, b) => return self.iff(c, a, b.as_deref()),
            St::While(c, iv, d, b) => self.whil(c, iv, d, b)?,
        }
        Ok(false)
    }
    fn lett(&mut self, mu: bool, n: &S, t: Option<&Ty>, e: &E, h: &Option<Bl>) -> R<()> {
        if let E::Call(f, a) = e {
            return if let E::Gen(m, g) = &**f {
                self.alloc(mu, n, t, m, g, a, h)
            } else {
                self.askwait(mu, n, t, f, a, h)
            };
        }
        let r = self.reg();
        let w = t.map(|t| word_ty(t).ok_or(Er("not-in-model", String::new()))).transpose()?;
        if let E::Ix(a, i) = e {
            if w == Some("usize") {
                return no("type-mismatch", "");
            }
            self.load(&r, a, i)?;
            self.word(n, r, mu, "u64")?;
        } else {
            let ty = self.typed(e, w, None)?;
            let a = self.term(e, false)?;
            let x = self.tx(e);
            self.out(format!("{r} = {x}"));
            self.word(n, r, mu, ty)?;
            let i = self.id(n);
            self.f.know("==", (i, 0), a, false);
        }
        if h.is_some() {
            return no("value-unused", "");
        }
        Ok(())
    }
    fn assign(&mut self, p: &E, e: &E) -> R<()> {
        if let E::Ix(a, i) = p {
            let E::Id(n) = &**a else { return no("not-in-model", "") };
            if !self.alive(n, K::Array)?.mu {
                return no("assign-immutable", &**n);
            }
            if matches!(e, E::Ix(..) | E::Call(..)) {
                return no("not-in-model", "");
            }
            let (a, i) = self.index(a, i)?;
            self.typed(e, Some("u64"), None)?;
            self.term(e, false)?;
            let v = self.reg();
            let x = self.tx(e);
            self.out(format!("{v} = {x}"));
            self.out(format!("store {a} {i} {v} na 0 1"));
            return Ok(());
        }
        let E::Id(n) = p else { return no("not-in-model", "") };
        let x = self.var(n)?.clone();
        let K::Word(t) = x.k else { return no("not-in-model", "") };
        if !x.mu {
            return no("assign-immutable", &**n);
        }
        let i = self.id(n);
        if let E::Ix(a, j) = e {
            if t != "u64" {
                return no("type-mismatch", "");
            }
            self.load(&x.r, a, j)?;
            self.f.forget(i);
            self.f.new_name(i);
            return Ok(());
        }
        self.typed(e, Some(t), None)?;
        let a = self.term(e, false)?;
        let v = self.tx(e);
        self.out(format!("{} = {v}", x.r));
        let y = self.temp();
        self.f.new_name(y);
        self.f.know("==", (y, 0), a, false);
        if self.b("x = x - 1 keeps the old x") {
            self.f.forget(y);
        } else {
            self.f.become_(y, i);
        }
        Ok(())
    }
    fn does(&mut self, e: &E) -> R<()> {
        let E::Call(f, a) = e else { return no("not-in-model", "") };
        let E::Fld(x, m) = &**f else { return no("not-in-model", "") };
        let E::Id(n) = &**x else { return no("not-in-model", "") };
        if self.v.contains_key(n) && &**m == "free" && a.is_empty() {
            if self.b("free twice") {
                self.var(n)?;
            } else {
                self.alive(n, K::Array)?;
            }
            let x = self.v.get_mut(n).expect("name");
            x.live = false;
            let r = x.r.clone();
            self.out(format!("free {r}"));
            return Ok(());
        }
        if let (Some(D::Channel(k, _)), "send", [(None, v)]) = (self.dl.get(n), &**m, &a[..]) {
            let k = *k;
            self.used.insert(n.clone());
            self.typed(v, Some("u64"), None)?;
            self.term(v, false)?;
            let (w, z) = (self.reg(), self.reg());
            let x = self.tx(v);
            self.out(format!("{w} = {x}"));
            self.out(format!("{z} = {k}"));
            let c = k - self.b("question and channel swapped") as u64;
            self.out(if self.b("number in place of the level") {
                format!("send {z} {w} {c} 0 0")
            } else {
                format!("send {z} {w} 0 {c} 0")
            });
            return Ok(());
        }
        self.kind(n, m, &[("free", "array"), ("send", "channel")])?;
        no("not-in-model", "")
    }
    fn kind(&self, n: &str, m: &str, k: &[(&str, &str)]) -> R<()> {
        let q = match (self.v.get(n), self.dl.get(n)) {
            (Some(v), _) => match v.k {
                K::Word(_) => "word",
                K::Array => "array",
                K::Pending => "pending",
            },
            (_, Some(d)) => d.word(),
            _ => {
                if n == "memory" {
                    "memory"
                } else {
                    return no("name-unknown", n);
                }
            }
        };
        if k.iter().any(|x| x.0 == m && x.1 != q) {
            return no("type-mismatch", n);
        }
        Ok(())
    }
    fn iff(&mut self, c: &E, a: &[St], b: Option<&[St]>) -> R<bool> {
        let r = self.reg();
        let f0 = self.f.clone();
        let p = self.cond(c, None, false)?;
        self.tidy();
        self.test(&r, c);
        self.out(format!("if {r} {{"));
        let v0 = self.v.clone();
        let w1 = self.inner(a)?;
        self.tidy();
        let (f1, v1, l1) = (std::mem::replace(&mut self.f, f0), std::mem::replace(&mut self.v, v0), 0);
        let _ = l1;
        let l1: Vec<S> = v1.iter().filter(|x| !matches!(x.1.k, K::Word(_)) && x.1.live).map(|x| x.0.clone()).collect();
        self.opposite(&p)?;
        self.tidy();
        if b.is_some() {
            self.out("} else {");
        }
        let w2 = self.inner(b.unwrap_or(&[]))?;
        self.out("}");
        match (w1, w2) {
            (None, None) => return Ok(true),
            (None, Some(w)) => self.ways = w,
            (Some(w), None) => {
                self.f = f1;
                self.v = v1;
                self.ways = w;
            }
            (Some(mut w), Some(w2)) => {
                if l1 != self.lives() && !self.b("leak in one branch") {
                    return no("value-leaked", "");
                }
                self.f = if self.b("join keeps one side") { f1 } else { f1.meet(&self.f) };
                w.extend(w2);
                self.ways = w;
            }
        }
        Ok(false)
    }
    fn invariants(&mut self, iv: &[E]) -> R<()> {
        for p in iv {
            let r = self.reg();
            self.cond(p, Some("invariant-broken"), false)?;
            self.test(&r, p);
            self.out(format!("assert {r}"));
        }
        Ok(())
    }
    fn whil(&mut self, c: &E, iv: &[E], d: &E, b: &[St]) -> R<()> {
        self.invariants(iv)?;
        let g = self.reg();
        let mut ch = BTreeSet::new();
        changed(b, &mut ch);
        if !self.b("loop keeps old facts") {
            for n in ch {
                if self.v.contains_key(&n) {
                    let i = self.id(&n);
                    self.f.forget(i);
                    self.f.new_name(i);
                }
            }
        }
        for p in iv {
            self.cond(p, None, true)?;
        }
        let after = self.f.clone();
        let p = self.cond(c, None, false)?;
        self.tidy();
        self.test(&g, c);
        self.out(format!("while {g} {{"));
        self.typed(d, None, Some("u64"))?;
        let ab: Vec<&E> = if let E::Bin("-", a, b) = bare(d) { vec![a, b] } else { vec![bare(d)] };
        let two = ab.len() == 2;
        let mut old = vec![];
        for p in &ab {
            let t = self.term(p, true)?;
            let r = self.reg();
            let x = self.tx(p);
            self.out(format!("{r} = {x}"));
            let q = self.id(&format!("@{r}{}", self.inside));
            self.f.forget(q);
            self.f.new_name(q);
            self.f.know("==", (q, 0), t, false);
            old.push(((q, 0), r));
        }
        let (v0, l0) = (self.v.clone(), self.lives());
        self.inside += 1;
        let w = self.inner(b)?;
        self.inside -= 1;
        let ends = w.is_none();
        if let Some(mut w) = w {
            if self.lives() != l0 {
                return no("used-after-move", "");
            }
            let (n0, at) = (self.n, self.l.len());
            if self.b("measure of one way only") {
                w.truncate(1);
            }
            for f in w {
                self.f = f;
                self.n = n0;
                self.l.truncate(at);
                if self.b("invariant not needed at the end") {
                    let f = self.f.clone();
                    for p in iv {
                        let r = self.reg();
                        self.test(&r, p);
                        self.out(format!("assert {r}"));
                    }
                    self.f = f;
                } else {
                    self.invariants(iv)?;
                }
                let mut t = vec![];
                for p in &ab {
                    t.push(self.term(p, true)?);
                }
                let x: Vec<Tm> = old.iter().map(|o| o.0).collect();
                let a = self.tx(ab[0]);
                let l = |a, b, k| self.f.le(a, b, k);
                let ok;
                if two {
                    let ns = self.b("measure not strict");
                    ok = l(t[1], t[0], 0)
                        && l(t[0], x[0], 0)
                        && l(x[1], t[1], 0)
                        && (ns || l(t[0], x[0], -1) || l(x[1], t[1], -1));
                    let b = self.tx(ab[1]);
                    let (m, k) = (self.reg(), self.reg());
                    self.out(format!("{m} = (({a} < {b}) = 0)"));
                    self.out(format!("assert {m}"));
                    self.out(format!("{k} = (({a} - {b}) < ({} - {}))", old[0].1, old[1].1));
                    self.out(format!("assert {k}"));
                } else {
                    ok = l(t[0], x[0], if self.b("single measure not strict") { 0 } else { -1 });
                    let k = self.reg();
                    self.out(format!("{k} = ({a} < {})", old[0].1));
                    self.out(format!("assert {k}"));
                }
                if !ok {
                    return no("no-measure", "");
                }
            }
            if !self.b("no condition at the end of a pass") {
                self.test(&g, c);
            }
        }
        if !(ends && self.b("no brace after a body that ends")) {
            self.out("}");
        }
        self.f = after;
        self.v = v0;
        self.opposite(&p)
    }
    fn alloc(&mut self, mu: bool, n: &S, t: Option<&Ty>, m: &E, g: &Ty, a: &Args, h: &Option<Bl>) -> R<()> {
        let good =
            matches!(m, E::Fld(x, f) if &**f == "allocate_slice" && **x == E::Id("memory".into())) && is(g, "u64");
        let ([(None, e)], true, None, 0) = (&a[..], good, t, self.inside) else { return no("not-in-model", "") };
        self.typed(e, None, Some("usize"))?;
        let a = self.term(e, false)?;
        let [w, z, hd, st, q] = [0; 5].map(|_| self.reg());
        let x = self.tx(e);
        self.out(format!("{w} = {x}"));
        self.out(format!("{z} = ({w} + ({w} = 0))"));
        let zz = if self.b("length for the register of the size") { &w } else { &z };
        self.out(format!("allocS {hd} {st} {zz} 0 0 0"));
        self.out(format!("{q} = ({st} = {})", self.b("status turned") as u8));
        let own = |n: i128| if self.b("arrays not in whole pages") { n } else { pages(n) };
        let top = own(self.f.hi(a).max(1));
        let sum: i128 = self.v.values().filter(|x| x.k == K::Array && x.live).map(|x| own(x.max)).sum();
        if sum + top > self.mem && !self.b("budget") && (!self.f.bad || self.b("budget where nothing arrives")) {
            return no("budget-exceeded", &(sum + top).to_string());
        }
        self.handler(h, &q)?;
        self.give(n, V { k: K::Array, r: hd, n: w, mu, live: true, max: top })?;
        let i = self.id(&format!("{n}.len"));
        self.f.new_name(i);
        self.f.know("==", (i, 0), a, false);
        Ok(())
    }
    fn askwait(&mut self, mu: bool, n: &S, t: Option<&Ty>, f: &E, a: &Args, h: &Option<Bl>) -> R<()> {
        let E::Fld(x, m) = f else { return no("not-in-model", "") };
        let E::Id(x) = &**x else { return no("not-in-model", "") };
        if let (Some(D::Question(k, _)), "ask") = (self.dl.get(x), &**m) {
            let k = *k + self.b("question and channel swapped") as u64;
            let ([(None, v)], None, false, 0, false) = (&a[..], t, mu, self.inside, self.asked.contains(x)) else {
                return no("not-in-model", "");
            };
            self.asked.insert(x.clone());
            self.used.insert(x.clone());
            self.typed(v, Some("u64"), None)?;
            self.term(v, false)?;
            let (w, q) = (self.reg(), self.reg());
            let e = self.tx(v);
            self.out(format!("{w} = {e}"));
            self.out(format!("{q} = {k}"));
            let (a, b) = (format!("send {q} {w} 0 {k} 0"), format!("ask {q}"));
            if self.b("asks before it sends") {
                self.out(b);
                self.out(a);
            } else {
                self.out(a);
                self.out(b);
            }
            self.give(n, V { k: K::Pending, r: q, n: String::new(), mu: false, live: true, max: 0 })?;
            if h.is_some() {
                return no("value-unused", "");
            }
            return Ok(());
        }
        if &**m == "poll" && self.v.contains_key(x) {
            if t.map_or(false, |t| is(t, "usize")) {
                return no("type-mismatch", "");
            }
            let ([(None, E::Int(c))], true) = (&a[..], t.map_or(true, |t| is(t, "u64"))) else {
                return no("not-in-model", "");
            };
            if *c == 0 {
                return no("requires-unproven", "");
            }
            let p = self.alive(x, K::Pending)?.r.clone();
            self.v.get_mut(x).expect("name").live = false;
            let [l, pr, g, ms, q, r] = [0; 6].map(|_| self.reg());
            let c = if self.b("waits one step less") { (*c - 1).max(1) } else { *c };
            for t in [
                format!("{l} = {c}"),
                format!("{pr} = 0"),
                format!("{g} = 1"),
                format!("while {g} {{"),
                format!("take {ms} {p}"),
                format!("msgPresent {pr} {ms}"),
                format!("{l} = ({l} - 1)"),
                if self.b("looks again after the answer") {
                    format!("{g} = (0 < {l})")
                } else {
                    format!("{g} = (({pr} = 0) & (0 < {l}))")
                },
                "}".into(),
                format!("{q} = ({pr} = 0)"),
            ] {
                self.out(t);
            }
            self.handler(h, &q)?;
            self.out(format!("msgPayload {r} {ms}"));
            return self.word(n, r, mu, "u64");
        }
        self.kind(x, m, &[("ask", "question"), ("poll", "pending")])?;
        no("not-in-model", &**m)
    }
}
fn changed(b: &[St], o: &mut BTreeSet<S>) {
    for x in b {
        match x {
            St::Set(E::Id(n), _) => {
                o.insert(n.clone());
            }
            St::If(_, a, b) => {
                changed(a, o);
                if let Some(b) = b {
                    changed(b, o);
                }
            }
            St::While(_, _, _, b) => changed(b, o),
            St::Let(_, _, _, _, Some(h)) => changed(h, o),
            _ => {}
        }
    }
}
/// registers in the order of their first use
fn number(t: &str) -> String {
    let mut m: HashMap<&str, usize> = HashMap::new();
    let mut o = String::new();
    let mut r = t;
    while let Some(i) = r.find('$') {
        o += &r[..i];
        let e = r[i + 1..].bytes().take_while(|c| c.is_ascii_digit()).count() + i + 1;
        let k = m.len();
        o += &format!("r{}", m.entry(&r[i..e]).or_insert(k));
        r = &r[e..];
    }
    o + r
}
/// words in whole pages of the host
fn pages(n: i128) -> i128 {
    n.max(0).checked_add(511).map_or(n, |m| m / 512 * 512)
}
