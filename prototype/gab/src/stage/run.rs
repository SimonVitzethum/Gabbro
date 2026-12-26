//! Two meanings: the source, where every fault the language excludes stops the run, and the core text by the rules of
//! Decl/Form.lean, Decl/Ast.lean and Instr.lean, where a fault of the model stops it too.
use super::{check::*, facts::M, syntax::*};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
pub enum End {
    Stop,
    Fault(String),
    Fuel,
}
pub type Q<T> = Result<T, End>;
fn fault<T>(s: impl Into<String>) -> Q<T> {
    Err(End::Fault(s.into()))
}
pub type Seen = HashMap<(&'static str, &'static str), u64>;
#[derive(Clone, Debug, PartialEq)]
pub struct Env {
    pub answer: u64,
    pub refuse: Option<usize>,
    /// looks without an answer; none if it never comes
    pub late: Option<u64>,
}
type Out = Vec<(&'static str, S, Option<u64>)>;
enum W {
    N(i128),
    A(Option<Vec<u64>>),
    P,
}
struct Src<'a> {
    e: &'a Env,
    out: Out,
    n: usize,
    seen: &'a mut Seen,
    ctx: &'static str,
    fuel: u64,
}
pub fn source(f: &File, e: &Env, seen: &mut Seen, fuel: u64) -> Result<Out, End> {
    let mut s = Src { e, out: vec![], n: 0, seen, ctx: "", fuel };
    let mut v = HashMap::new();
    match s.block(&f.b, &mut v) {
        Ok(()) | Err(End::Stop) => Ok(s.out),
        Err(x) => Err(x),
    }
}
type Vs = HashMap<S, W>;
impl Src<'_> {
    fn count(&mut self, a: &'static str, b: &'static str) {
        *self.seen.entry((a, b)).or_default() += 1;
    }
    fn ev(&mut self, e: &E, v: &Vs, cl: bool) -> Q<i128> {
        match e {
            E::Int(n) => Ok(*n as i128),
            E::Id(n) => {
                if let Some(W::N(x)) = v.get(n) {
                    Ok(*x)
                } else {
                    fault("no number")
                }
            }
            E::As(a, _) => self.ev(a, v, cl),
            E::Fld(a, _) => {
                if let E::Id(n) = &**a {
                    if let Some(W::A(Some(x))) = v.get(n) {
                        Ok(x.len() as i128)
                    } else {
                        fault("length")
                    }
                } else {
                    fault("field")
                }
            }
            E::Ix(a, i) => {
                self.ctx = "index";
                self.count("load", "");
                let i = self.ev(i, v, false)?;
                let E::Id(n) = &**a else { return fault("array") };
                let Some(W::A(Some(x))) = v.get(n) else { return fault("read") };
                match usize::try_from(i).ok().and_then(|i| x.get(i)) {
                    Some(x) => Ok(*x as i128),
                    None => fault("read"),
                }
            }
            E::And(a, b) => {
                self.count(self.ctx, "&&");
                if self.ev(a, v, cl)? != 0 {
                    self.ev(b, v, cl)
                } else {
                    self.count("right not reached", "");
                    Ok(0)
                }
            }
            E::Cmp(o, a, b) => {
                let (a, b) = (self.ev(a, v, cl)?, self.ev(b, v, cl)?);
                self.count(self.ctx, o);
                Ok(match *o {
                    "==" => a == b,
                    "!=" => a != b,
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    _ => a >= b,
                } as i128)
            }
            E::Bin(o, a, b) => {
                let (a, b) = (self.ev(a, v, cl)?, self.ev(b, v, cl)?);
                self.count(self.ctx, o);
                if matches!(*o, "/" | "%") {
                    if b == 0 {
                        return fault("division");
                    }
                    return Ok(if *o == "/" { a.div_euclid(b) } else { a.rem_euclid(b) });
                }
                let Some(r) = (match &o[..1] {
                    "+" => a.checked_add(b),
                    "-" => a.checked_sub(b),
                    _ => a.checked_mul(b).or(if o.len() == 2 { Some(wrapped(a, b)) } else { None }),
                }) else {
                    return fault("overflow");
                };
                let r = if o.len() == 2 { r.rem_euclid(M) } else { r };
                if !cl && !(0..M).contains(&r) {
                    return fault("overflow");
                }
                Ok(r)
            }
            _ => fault("expression"),
        }
    }
    fn holds(&mut self, p: &E, v: &Vs, w: &'static str) -> Q<()> {
        if self.ev(p, v, true)? == 0 {
            return fault(w);
        }
        Ok(())
    }
    fn block(&mut self, b: &[St], v: &mut Vs) -> Q<()> {
        let had: HashSet<S> = v.keys().cloned().collect();
        for x in b {
            self.st(x, v)?;
        }
        v.retain(|n, _| had.contains(n));
        Ok(())
    }
    fn st(&mut self, x: &St, v: &mut Vs) -> Q<()> {
        let o = match x {
            St::Return => "return",
            St::Assert(_) => "assert",
            St::Let(..) => "let",
            St::Set(..) => "set",
            St::Do(_) => "do",
            St::If(..) => "if",
            St::While(..) => "while",
        };
        self.count(o, "");
        self.ctx = o;
        match x {
            St::Return => return Err(End::Stop),
            St::Assert(e) => self.holds(e, v, "assert")?,
            St::Let(_, n, _, E::Call(f, a), h) => match &**f {
                E::Gen(..) => {
                    self.n += 1;
                    self.count("allocate", "");
                    let k = self.ev(&a[0].1, v, false)?;
                    if self.e.refuse == Some(self.n) {
                        self.count("refused", "");
                        self.block(h.as_deref().unwrap_or(&[]), v)?;
                        return fault("fell through");
                    }
                    v.insert(n.clone(), W::A(Some(vec![0; k as usize])));
                }
                E::Fld(q, m) if &**m == "ask" => {
                    self.count("ask", "");
                    let E::Id(q) = &**q else { return fault("ask") };
                    let x = self.ev(&a[0].1, v, false)?;
                    self.out.push(("ask", q.clone(), Some(x as u64)));
                    v.insert(n.clone(), W::P);
                }
                _ => {
                    self.count("poll", "");
                    if self.e.late.is_none() {
                        self.count("late", "");
                        self.block(h.as_deref().unwrap_or(&[]), v)?;
                        return fault("fell through");
                    }
                    v.insert(n.clone(), W::N(self.e.answer as i128));
                }
            },
            St::Let(_, n, _, e, _) => {
                let x = self.ev(e, v, false)?;
                v.insert(n.clone(), W::N(x));
            }
            St::Set(E::Ix(a, i), e) => {
                self.count("store", "");
                self.ctx = "index";
                let i = self.ev(i, v, false)?;
                self.ctx = "store";
                let w = self.ev(e, v, false)?;
                let E::Id(n) = &**a else { return fault("array") };
                let Some(W::A(Some(x))) = v.get_mut(n) else { return fault("write") };
                match usize::try_from(i).ok().and_then(|i| x.get_mut(i)) {
                    Some(p) => *p = w as u64,
                    None => return fault("write"),
                }
            }
            St::Set(E::Id(n), e) => {
                let x = self.ev(e, v, false)?;
                v.insert(n.clone(), W::N(x));
            }
            St::Set(..) => return fault("place"),
            St::Do(E::Call(f, a)) => {
                let E::Fld(q, m) = &**f else { return fault("call") };
                let E::Id(q) = &**q else { return fault("call") };
                self.ctx = "send";
                if &**m == "send" {
                    self.count("send", "");
                    let x = self.ev(&a[0].1, v, false)?;
                    self.out.push(("send", q.clone(), Some(x as u64)));
                } else {
                    self.count("free", "");
                    if let Some(W::A(Some(_))) = v.get(q) {
                        v.insert(q.clone(), W::A(None));
                    } else {
                        return fault("free");
                    }
                }
            }
            St::Do(_) => return fault("call"),
            St::If(c, a, b) => {
                if self.ev(c, v, false)? != 0 {
                    self.block(a, v)?;
                } else if let Some(b) = b {
                    self.block(b, v)?;
                }
            }
            St::While(c, iv, d, b) => {
                self.inv(iv, v)?;
                while self.ev(c, v, false)? != 0 {
                    if self.fuel == 0 {
                        return Err(End::Fuel);
                    }
                    self.fuel -= 1;
                    self.ctx = "decreases";
                    self.count("decreases", "");
                    let m = self.ev(d, v, true)?;
                    self.block(b, v)?;
                    self.inv(iv, v)?;
                    self.ctx = "decreases";
                    let n = self.ev(d, v, true)?;
                    if !(0 <= n && n < m) {
                        return fault("measure");
                    }
                    self.ctx = "while";
                }
            }
        }
        Ok(())
    }
    fn inv(&mut self, iv: &[E], v: &Vs) -> Q<()> {
        self.ctx = "invariant";
        for p in iv {
            self.holds(p, v, "invariant")?;
        }
        self.ctx = "while";
        Ok(())
    }
}
fn wrapped(a: i128, b: i128) -> i128 {
    ((a.rem_euclid(M)) as u128).checked_mul(b.rem_euclid(M) as u128).map_or(0, |x| (x % M as u128) as i128)
}
// ---- core text
#[derive(Clone, Debug, PartialEq)]
pub enum I {
    Const(u32, u64),
    Arith(u8, u32, u32, u32),
    Jump(usize),
    Branch(u32, usize),
    Stop,
    Alloc(u32, u32, u32),
    Free(u32),
    Load(u32, u32, u32),
    Store(u32, u32, u32),
    Send(u32, u32, [u64; 3]),
    Ask(u32),
    Take(u32, u32),
    Assert(u32),
    Payload(u32, u32),
    Present(u32, u32),
}
#[derive(Debug, Clone)]
enum X {
    Lit(u64),
    Reg(u32),
    Bin(u8, Box<X>, Box<X>),
}
enum F {
    Empty,
    If(u32),
    While(u32),
    Else,
    End,
    Set(u32, X),
    Atom(I),
}
pub const TEMP: u32 = 1_000_000;
fn reg(w: &str) -> Q<u32> {
    w.strip_prefix('r').and_then(|d| d.parse().ok()).ok_or_else(|| End::Fault(format!("operand {w}")))
}
fn prec(o: u8) -> Option<u8> {
    Some(match o {
        b'|' => 1,
        b'&' => 2,
        b'=' | b'<' => 3,
        b'+' | b'-' => 4,
        b'*' | b'/' | b'%' => 5,
        _ => return None,
    })
}
fn expression(t: &str) -> Q<X> {
    let b = t.as_bytes();
    let mut v: Vec<&str> = vec![];
    let mut i = 0;
    while i < b.len() {
        if b[i] == b' ' {
            i += 1;
            continue;
        }
        let f = i;
        if word(b[i]) {
            while i < b.len() && word(b[i]) {
                i += 1;
            }
        } else {
            i += 1;
        }
        v.push(&t[f..i]);
    }
    fn prim(v: &[&str], i: &mut usize) -> Q<X> {
        let Some(x) = v.get(*i) else { return fault("no expression") };
        *i += 1;
        if *x == "(" {
            let e = climb(v, i, 0)?;
            if v.get(*i) != Some(&")") {
                return fault("no )");
            }
            *i += 1;
            return Ok(e);
        }
        if x.as_bytes()[0].is_ascii_digit() {
            return x.parse().map(X::Lit).map_err(|_| End::Fault("number".into()));
        }
        Ok(X::Reg(reg(x)?))
    }
    fn climb(v: &[&str], i: &mut usize, p: u8) -> Q<X> {
        let mut l = prim(v, i)?;
        while let Some(o) = v.get(*i).map(|x| x.as_bytes()[0]) {
            let Some(q) = prec(o).filter(|q| *q >= p) else { break };
            *i += 1;
            l = X::Bin(o, Box::new(l), Box::new(climb(v, i, q + 1)?));
        }
        Ok(l)
    }
    let mut i = 0;
    let e = climb(&v, &mut i, 0)?;
    if i != v.len() {
        return fault(format!("rest of an expression {t}"));
    }
    Ok(e)
}
fn compile(e: &X, d: u32, t: u32, o: &mut Vec<I>) {
    match e {
        X::Lit(n) => o.push(I::Const(d, *n)),
        X::Reg(r) => o.push(I::Arith(b'|', d, *r, *r)),
        X::Bin(q, a, b) => {
            compile(a, t, t + 2, o);
            compile(b, t + 1, t + 2, o);
            o.push(I::Arith(*q, d, t, t + 1));
        }
    }
}
/// the values that wait while an expression is computed
fn held(e: &X) -> u64 {
    if let X::Bin(_, a, b) = e {
        1 + held(a).max(held(b))
    } else {
        0
    }
}
fn size(e: &X) -> usize {
    if let X::Bin(_, a, b) = e {
        size(a) + size(b) + 1
    } else {
        1
    }
}
fn classify(l: &str) -> Q<F> {
    let w: Vec<&str> = l.split_whitespace().collect();
    let wrong = || fault(format!("no form {l}"));
    if l.contains(['{', '}']) {
        return Ok(match &w[..] {
            ["if", r, "{"] => F::If(reg(r)?),
            ["while", r, "{"] => F::While(reg(r)?),
            ["}", "else", "{"] => F::Else,
            ["}"] => F::End,
            _ => return wrong(),
        });
    }
    if let Some((a, e)) = l.split_once('=') {
        return Ok(F::Set(reg(a.trim())?, expression(e)?));
    }
    let n = |x: &str| x.parse::<u64>().map_err(|_| End::Fault(format!("operand {l}")));
    Ok(match &w[..] {
        [] => F::Empty,
        ["free", a] => F::Atom(I::Free(reg(a)?)),
        ["load", a, b, c, "na", x, y] => {
            if (n(x)?, n(y)?) != (0, 1) {
                return wrong();
            }
            F::Atom(I::Load(reg(a)?, reg(b)?, reg(c)?))
        }
        ["store", a, b, c, "na", x, y] => {
            if (n(x)?, n(y)?) != (0, 1) {
                return wrong();
            }
            F::Atom(I::Store(reg(a)?, reg(b)?, reg(c)?))
        }
        ["allocS", a, b, c, x, y, z] => {
            if (n(x)?, n(y)?, n(z)?) != (0, 0, 0) {
                return wrong();
            }
            F::Atom(I::Alloc(reg(a)?, reg(b)?, reg(c)?))
        }
        ["send", a, b, x, y, z] => F::Atom(I::Send(reg(a)?, reg(b)?, [n(x)?, n(y)?, n(z)?])),
        ["ask", a] => F::Atom(I::Ask(reg(a)?)),
        ["take", a, b] => F::Atom(I::Take(reg(a)?, reg(b)?)),
        ["assert", a] => F::Atom(I::Assert(reg(a)?)),
        ["msgPayload", a, b] => F::Atom(I::Payload(reg(a)?, reg(b)?)),
        ["msgPresent", a, b] => F::Atom(I::Present(reg(a)?, reg(b)?)),
        ["stop"] => F::Atom(I::Stop),
        _ => return wrong(),
    })
}
pub struct Core {
    pub head: Vec<Vec<String>>,
    pub h: usize,
    pub code: Vec<I>,
    pub regs: u64,
}
pub fn succ(i: &I, pc: usize) -> Vec<usize> {
    match i {
        I::Jump(q) => vec![*q],
        I::Branch(_, q) => vec![*q, pc + 1],
        I::Stop => vec![],
        _ => vec![pc + 1],
    }
}
/// Instr.flow: numbers written and read, handles written and read
fn flow(i: &I) -> (Vec<u32>, Vec<u32>, Vec<u32>, Vec<u32>) {
    let e = Vec::new;
    match i {
        I::Const(d, _) => (vec![*d], e(), e(), e()),
        I::Arith(_, d, a, b) => (vec![*d], vec![*a, *b], e(), e()),
        I::Branch(r, _) => (e(), vec![*r], e(), e()),
        I::Alloc(k, s, n) => (vec![*s], vec![*n], vec![*k], e()),
        I::Free(k) => (e(), e(), e(), vec![*k]),
        I::Load(r, k, o) => (vec![*r], vec![*o], e(), vec![*k]),
        I::Store(k, o, v) => (e(), vec![*o, *v], e(), vec![*k]),
        I::Send(q, p, _) => (e(), vec![*q, *p], e(), e()),
        I::Ask(q) | I::Take(_, q) => (e(), vec![*q], e(), e()),
        I::Assert(r) => (e(), vec![*r], e(), e()),
        I::Payload(r, _) | I::Present(r, _) => (vec![*r], e(), e(), e()),
        I::Jump(_) | I::Stop => (e(), e(), e(), e()),
    }
}
/// Code.WritesFirst: a register read at a place that some way, or the way straight on past every instruction, reaches from
/// the entry without a write to it
pub fn unwritten(code: &[I]) -> Option<(usize, u32)> {
    let fl: Vec<_> = code.iter().map(flow).collect();
    let mut all: BTreeSet<(bool, u32)> = BTreeSet::new();
    for f in &fl {
        all.extend(f.0.iter().chain(&f.1).map(|r| (false, *r)));
        all.extend(f.2.iter().chain(&f.3).map(|r| (true, *r)));
    }
    let mut d: Vec<BTreeSet<(bool, u32)>> = vec![BTreeSet::new(); code.len()];
    let mut w = vec![(0usize, all)];
    while let Some((pc, s)) = w.pop() {
        if pc >= code.len() || (s.is_subset(&d[pc]) && !(pc == 0 && d[0].is_empty())) {
            continue;
        }
        d[pc].extend(s);
        let f = &fl[pc];
        if let Some(r) =
            f.1.iter().find(|r| d[pc].contains(&(false, **r))).or(f.3.iter().find(|r| d[pc].contains(&(true, **r))))
        {
            return Some((pc, *r));
        }
        let mut o = d[pc].clone();
        for r in &f.0 {
            o.remove(&(false, *r));
        }
        for r in &f.2 {
            o.remove(&(true, *r));
        }
        if o.is_empty() {
            continue;
        }
        let mut q = succ(&code[pc], pc);
        q.push(pc + 1);
        for q in q {
            w.push((q, o.clone()));
        }
    }
    None
}
/// every line is read and every successor stands on an instruction
pub fn load(t: &str) -> Q<Core> {
    let l: Vec<&str> = t.split('\n').collect();
    let h = l.iter().take_while(|x| x.split_whitespace().next().map_or(true, |w| w == "declare")).count();
    let head = l[..h].iter().map(|x| x.split_whitespace().skip(1).map(String::from).collect()).collect();
    let mut f = vec![];
    for x in &l[h..] {
        f.push(classify(x)?);
    }
    let mut ad = vec![0];
    for x in &f {
        ad.push(
            ad[ad.len() - 1]
                + match x {
                    F::Set(_, e) => size(e),
                    F::If(_) | F::While(_) => 2,
                    F::Empty => 0,
                    _ => 1,
                },
        );
    }
    let close = |i: usize| -> Q<usize> {
        let mut d = 0;
        for (j, x) in f.iter().enumerate().skip(i + 1) {
            match x {
                F::If(_) | F::While(_) => d += 1,
                F::End if d == 0 => return Ok(j),
                F::End => d -= 1,
                F::Else if d == 0 => return Ok(j),
                _ => {}
            }
        }
        fault("open block")
    };
    let mut code = vec![];
    let mut opener: HashMap<usize, usize> = HashMap::new();
    for (i, x) in f.iter().enumerate() {
        match x {
            F::Empty => {}
            F::Set(d, e) => compile(e, *d, TEMP, &mut code),
            F::Atom(a) => code.push(a.clone()),
            F::Else => code.push(I::Jump(ad[close(i)?])),
            F::If(r) | F::While(r) => {
                let j = close(i)?;
                opener.insert(j, i);
                if let F::Else = f[j] {
                    if let F::While(_) = x {
                        return fault("else of a while");
                    }
                    opener.insert(close(j)?, i);
                }
                code.push(I::Branch(*r, ad[i] + 2));
                code.push(I::Jump(ad[j] + 1));
            }
            F::End => {
                let Some(o) = opener.get(&i) else { return fault("stray }") };
                code.push(I::Jump(if let F::While(_) = f[*o] { ad[*o] } else { ad[i] + 1 }));
            }
        }
    }
    for (pc, i) in code.iter().enumerate() {
        if succ(i, pc).iter().any(|q| *q >= code.len()) {
            return fault(format!("successor of {i:?}"));
        }
    }
    if let Some((pc, r)) = unwritten(&code) {
        return fault(format!("r{r} read at {pc} before it is written: {:?}", code[pc]));
    }
    let regs = t
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter_map(|w| w.strip_prefix('r')?.parse::<u64>().ok())
        .max()
        .map_or(0, |m| m + 1)
        + f.iter().map(|x| if let F::Set(_, e) = x { held(e) } else { 0 }).max().unwrap_or(0);
    Ok(Core { head, h, code, regs })
}
/// what `GabbroGoal` asks of the declarations of an accepted text of this stage
fn header(c: &Core) -> Q<HashMap<(String, u32), Vec<u64>>> {
    let mut rows: BTreeSet<u32> = [29, 30].into();
    let mut one: HashMap<(String, u32), Vec<u64>> = HashMap::new();
    let num = |s: &str| s.parse::<u32>().map_err(|_| End::Fault("header".into()));
    for w in &c.head {
        if w.is_empty() {
            continue;
        }
        match &*w[0] {
            "row" => {
                rows.insert(num(&w[1])?);
            }
            "confined" => {
                rows.insert(32 * num(&w[1])?);
            }
            "consttime" | "isolated" | "bounded" => return fault("row"),
            k => {
                if one.insert((k.into(), num(&w[1])?), w[2..].iter().filter_map(|x| x.parse().ok()).collect()).is_some()
                {
                    return fault("declared twice");
                }
            }
        }
    }
    let out: Vec<u32> = one.keys().filter(|k| k.0 == "outside").map(|k| k.1).collect();
    let mut need: BTreeSet<u32> = [3, 7, 18, 19, 24, 25, 26, 27, 29, 30, 31, 9, 13, 21, 22, 56].into();
    need.extend(out.iter().map(|c| 32 * c));
    if rows != need {
        return fault("rows");
    }
    let at = |k: &str, c: u32| one.get(&(k.to_string(), c)).map(|v| &v[..]);
    if out.iter().any(|c| at("domain", *c) != Some(&[*c as u64])) {
        return fault("party in the limited domain");
    }
    if at("sends", 0).is_none() || at("asks", 0).is_none() || at("entry", 0) != Some(&[c.h as u64]) {
        return fault("header");
    }
    if one.iter().any(|(k, l)| {
        (k.0 == "level" || k.0 == "outside" || *k == ("domain".to_string(), 0)) && l != &[0]
            || k.0 == "channel" && (l.len() != 2 || !out.contains(&(l[0] as u32)) || l[1] != 0)
    }) {
        return fault("label");
    }
    Ok(one)
}
/// how often each question is looked at
fn waits(b: &[St], p: &mut HashMap<S, S>, o: &mut HashMap<S, u64>) {
    for x in b {
        match x {
            St::Let(_, n, _, E::Call(f, a), h) => {
                if let E::Fld(q, m) = &**f {
                    if let E::Id(q) = &**q {
                        if &**m == "ask" {
                            p.insert(n.clone(), q.clone());
                        }
                        if let (true, Some((_, E::Int(k))), Some(q)) = (&**m == "poll", a.first(), p.get(q)) {
                            o.insert(q.clone(), *k);
                        }
                    }
                }
                if let Some(h) = h {
                    waits(h, p, o);
                }
            }
            St::If(_, a, b) => {
                waits(a, p, o);
                if let Some(b) = b {
                    waits(b, p, o);
                }
            }
            St::While(_, _, _, b) => waits(b, p, o),
            _ => {}
        }
    }
}
#[derive(Clone, Copy)]
enum G {
    N(u64),
    H(usize),
    Msg(bool),
}
pub fn core(c: &Core, f: &File, dl: &BTreeMap<S, D>, e: &Env, mut fuel: u64) -> Q<Out> {
    let one = header(c)?;
    let get = |k: &str| one.get(&(k.to_string(), 0)).cloned().unwrap_or_default();
    let lim = get("memlimit")
        .first()
        .copied()
        .unwrap_or(0)
        .checked_sub(c.regs.div_ceil(512) * 512)
        .ok_or_else(|| End::Fault("no room for the image".into()))?;
    let (sends, asks) = (get("sends"), get("asks"));
    let nm: HashMap<u64, S> = dl.iter().filter_map(|(n, d)| d.number().map(|k| (k, n.clone()))).collect();
    for d in dl.values() {
        if let D::Channel(k, q) | D::Question(k, q) = d {
            if !matches!((dl.get(q), one.get(&("channel".to_string(), *k as u32))), (Some(D::Party(p)), Some(c)) if c[0] == *p)
            {
                return fault("a channel lacks its party");
            }
        }
    }
    let mut steps = HashMap::new();
    waits(&f.b, &mut HashMap::new(), &mut steps);
    let mut r: HashMap<u32, G> = HashMap::new();
    let mut mem: Vec<Option<Vec<u64>>> = vec![None];
    let mut out: Out = vec![];
    let mut pc = 0;
    let mut asked = HashSet::new();
    let mut polls = 0;
    let mut done: HashMap<u64, bool> = HashMap::new();
    let mut last = 0;
    let any = |r: &HashMap<u32, G>, x: u32| {
        r.get(&x).copied().ok_or_else(|| End::Fault(format!("register {x} without a value")))
    };
    let n = |r: &HashMap<u32, G>, x: u32| if let G::N(v) = any(r, x)? { Ok(v) } else { fault("no word") };
    let hd = |r: &HashMap<u32, G>, x: u32| if let G::H(v) = any(r, x)? { Ok(v) } else { fault("no handle") };
    let msg = |r: &HashMap<u32, G>, x: u32| if let G::Msg(v) = any(r, x)? { Ok(v) } else { fault("no message") };
    loop {
        if fuel == 0 {
            return Err(End::Fuel);
        }
        fuel -= 1;
        let i = &c.code[pc];
        pc += 1;
        match i {
            I::Stop => break,
            I::Const(d, v) => {
                r.insert(*d, G::N(*v));
            }
            I::Jump(q) => pc = *q,
            I::Branch(x, q) => {
                if n(&r, *x)? != 0 {
                    pc = *q;
                }
            }
            I::Arith(o, d, a, b) => {
                let (a, b) = (n(&r, *a)?, n(&r, *b)?);
                if matches!(o, b'/' | b'%') && b == 0 {
                    return fault("division by zero in the core text");
                }
                let v = match o {
                    b'+' => a.wrapping_add(b),
                    b'-' => a.wrapping_sub(b),
                    b'*' => a.wrapping_mul(b),
                    b'/' => a / b,
                    b'%' => a % b,
                    b'=' => (a == b) as u64,
                    b'<' => (a < b) as u64,
                    b'&' => a & b,
                    _ => a | b,
                };
                r.insert(*d, G::N(v));
            }
            I::Alloc(h, s, k) => {
                let k = n(&r, *k)?;
                let m = mem.len();
                if e.refuse == Some(m) {
                    mem.push(None);
                    r.insert(*s, G::N(0));
                    r.remove(h);
                    continue;
                }
                let used: u64 = mem.iter().flatten().map(|a| (a.len() as u64).div_ceil(512) * 512).sum();
                if k < 1 || k.checked_next_multiple_of(512).and_then(|p| p.checked_add(used)).map_or(true, |t| t > lim)
                {
                    return fault("memory limit");
                }
                mem.push(Some(vec![0; k as usize]));
                r.insert(*h, G::H(m));
                r.insert(*s, G::N(1));
            }
            I::Free(h) => {
                if mem[hd(&r, *h)?].take().is_none() {
                    return fault("freed twice");
                }
            }
            I::Load(d, a, j) => {
                let (a, j) = (hd(&r, *a)?, n(&r, *j)?);
                let Some(v) = mem[a].as_ref().and_then(|a| a.get(usize::try_from(j).ok()?)).copied() else {
                    return fault("access");
                };
                r.insert(*d, G::N(v));
            }
            I::Store(a, j, v) => {
                let (a, j, v) = (hd(&r, *a)?, n(&r, *j)?, n(&r, *v)?);
                let Some(p) = mem[a].as_mut().and_then(|a| a.get_mut(usize::try_from(j).ok()?)) else {
                    return fault("access");
                };
                *p = v;
            }
            I::Ask(q) => {
                let k = n(&r, *q)?;
                if !asks.contains(&k) || !asked.insert(k) {
                    return fault("ask");
                }
                let Some(q) = nm.get(&k) else { return fault("ask") };
                match out.last_mut() {
                    Some(x) if x.0 == "asks" && x.1 == *q => x.0 = "ask",
                    _ => return fault("asks before it sends"),
                }
            }
            I::Send(z, w, l) => {
                let k = n(&r, *z)?;
                let v = n(&r, *w)?;
                let Some(name) = nm.get(&k) else { return fault("send") };
                if !sends.contains(&k) || *l != [0, k, 0] {
                    return fault("send");
                }
                out.push((if asks.contains(&k) { "asks" } else { "send" }, name.clone(), Some(v)));
            }
            I::Take(d, q) => {
                let k = n(&r, *q)?;
                if !asked.contains(&k) {
                    return fault("take");
                }
                if done.get(&k) == Some(&true) {
                    return fault("polled after the answer");
                }
                last = k;
                polls += 1;
                let there = e.late.map_or(false, |l| polls > l.min(steps.get(&nm[&k]).copied().unwrap_or(1) - 1));
                r.insert(*d, G::Msg(there));
            }
            I::Present(d, m) => {
                let p = msg(&r, *m)?;
                done.insert(last, p);
                r.insert(*d, G::N(p as u64));
            }
            I::Payload(d, m) => {
                if !msg(&r, *m)? {
                    return fault("no message");
                }
                r.insert(*d, G::N(e.answer));
                polls = 0;
            }
            I::Assert(x) => {
                if n(&r, *x)? == 0 {
                    return fault("assert");
                }
            }
        }
    }
    if mem.iter().any(|a| a.is_some()) {
        return fault("leak");
    }
    Ok(out)
}
