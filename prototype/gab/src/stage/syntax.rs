//! Tokens, tree and reader of a text of stage M0.0a (section 24.1).
use std::rc::Rc;
pub type S = Rc<str>;
#[derive(Debug, Clone)]
pub struct Er(pub &'static str, pub String);
pub type R<T> = Result<T, Er>;
pub fn no<T>(n: &'static str, w: impl Into<String>) -> R<T> {
    Err(Er(n, w.into()))
}
pub const KW: &str = " after as assert at backwards bounded break check const continue costs declare decreases defer dyn else ensures exists fail false fn for folder forall from if implement in interface invariant layout lend let loop match mut needs on out protocol pub record requires return static sum_of to true type uninit union use uses when while with ";
pub fn kw(w: &str) -> bool {
    KW.contains(&format!(" {w} "))
}
const PU: [&str; 28] = [
    "<=", ">=", "==", "!=", "&&", "::", "+%", "-%", "*%", "+", "-", "*", "/", "%", "<", ">", "=", "(", ")", "{", "}",
    "[", "]", ";", ":", ",", ".", "",
];
#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Int(u64),
    Id(S),
    Kw(S),
    P(&'static str),
    End,
}
pub fn word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}
pub fn lex(s: &str) -> R<Vec<Tok>> {
    if !s.is_ascii() {
        return no("syntax-error", "not ASCII");
    }
    let b = s.as_bytes();
    let mut i = 0;
    let mut o = vec![];
    loop {
        while i < b.len() {
            if matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
                i += 1;
            } else if b[i..].starts_with(b"//") {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            } else {
                break;
            }
        }
        if i == b.len() {
            o.push(Tok::End);
            return Ok(o);
        }
        let from = i;
        if word(b[i]) {
            while i < b.len() && word(b[i]) {
                i += 1;
            }
            let w = &s[from..i];
            if b[from].is_ascii_digit() {
                if w.split('_').any(|p| p.is_empty() || !p.bytes().all(|c| c.is_ascii_digit())) {
                    return no("syntax-error", w);
                }
                let d = w.replace('_', "");
                match d.parse::<u64>() {
                    Ok(n) => o.push(Tok::Int(n)),
                    Err(_) => return no("overflow-possible", w),
                }
            } else if b[from] == b'_' {
                return no("syntax-error", w);
            } else if kw(w) {
                o.push(Tok::Kw(w.into()))
            } else {
                o.push(Tok::Id(w.into()))
            }
        } else {
            match PU.iter().find(|p| !p.is_empty() && s[i..].starts_with(**p)) {
                Some(p) => {
                    i += p.len();
                    o.push(Tok::P(p));
                }
                None => return no("syntax-error", &s[i..(i + 9).min(s.len())]),
            }
        }
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Ty {
    pub n: S,
    pub a: Vec<Ty>,
}
pub type Args = Vec<(Option<S>, E)>;
#[derive(Debug, Clone, PartialEq)]
pub enum E {
    Int(u64),
    Id(S),
    Dot(S),
    Fld(Box<E>, S),
    As(Box<E>, Ty),
    Bin(&'static str, Box<E>, Box<E>),
    Cmp(&'static str, Box<E>, Box<E>),
    And(Box<E>, Box<E>),
    Call(Box<E>, Args),
    Ix(Box<E>, Box<E>),
    Gen(Box<E>, Ty),
}
#[derive(Debug, Clone)]
pub enum St {
    Let(bool, S, Option<Ty>, E, Option<Vec<St>>),
    Return,
    Assert(E),
    If(E, Vec<St>, Option<Vec<St>>),
    While(E, Vec<E>, E, Vec<St>),
    Set(E, E),
    Do(E),
}
pub type Bl = Vec<St>;
pub struct File {
    pub ds: Vec<(S, Ty, Args, Option<E>)>,
    pub name: S,
    pub on: E,
    pub b: Bl,
}
struct P {
    t: Vec<Tok>,
    i: usize,
}
pub fn read(s: &str) -> R<File> {
    P { t: lex(s)?, i: 0 }.file()
}
fn bx(e: E) -> Box<E> {
    Box::new(e)
}
impl P {
    fn at(&self, k: &str) -> bool {
        match &self.t[self.i] {
            Tok::P(p) => *p == k,
            Tok::Kw(w) => **w == *k,
            _ => false,
        }
    }
    fn eat(&mut self, k: &str) -> R<()> {
        if self.opt(k) {
            Ok(())
        } else {
            no("syntax-error", format!("{:?} for {k}", self.t[self.i]))
        }
    }
    fn opt(&mut self, k: &str) -> bool {
        let r = self.at(k);
        if r {
            self.i += 1;
        }
        r
    }
    fn id(&mut self) -> R<S> {
        if let Tok::Id(n) = &self.t[self.i] {
            self.i += 1;
            Ok(n.clone())
        } else {
            no("syntax-error", format!("{:?} for a name", self.t[self.i]))
        }
    }
    fn one(&mut self, k: &[&'static str]) -> Option<&'static str> {
        k.iter().copied().find(|k| self.opt(k))
    }
    fn file(mut self) -> R<File> {
        let mut ds = vec![];
        while self.opt("declare") {
            let n = self.id()?;
            self.eat(":")?;
            let t = self.ty()?;
            let a = if self.opt("(") { self.args()? } else { vec![] };
            let to = if self.opt("to") { Some(self.expr()?) } else { None };
            self.eat(";")?;
            ds.push((n, t, a, to));
        }
        self.eat("fn")?;
        let name = self.id()?;
        self.eat("(")?;
        self.eat(")")?;
        self.eat("on")?;
        let on = self.expr()?;
        let b = self.block()?;
        if self.t[self.i] != Tok::End {
            return no("syntax-error", "text after the function");
        }
        Ok(File { ds, name, on, b })
    }
    fn ty(&mut self) -> R<Ty> {
        let n = self.id()?;
        let mut a = vec![];
        if self.opt("[") {
            loop {
                a.push(self.ty()?);
                if !self.opt(",") {
                    break;
                }
            }
            self.eat("]")?;
        }
        Ok(Ty { n, a })
    }
    fn block(&mut self) -> R<Bl> {
        self.eat("{")?;
        let mut b = vec![];
        while !self.at("}") {
            b.push(self.stmt()?);
        }
        self.eat("}")?;
        Ok(b)
    }
    fn stmt(&mut self) -> R<St> {
        if self.opt("let") {
            let mu = self.opt("mut");
            let n = self.id()?;
            let t = if self.opt(":") { Some(self.ty()?) } else { None };
            self.eat("=")?;
            let e = self.expr()?;
            let h = if self.opt("else") {
                Some(self.block()?)
            } else {
                self.eat(";")?;
                None
            };
            return Ok(St::Let(mu, n, t, e, h));
        }
        if self.opt("return") {
            self.eat(";")?;
            return Ok(St::Return);
        }
        if self.opt("assert") {
            let e = self.expr()?;
            self.eat(";")?;
            return Ok(St::Assert(e));
        }
        if self.opt("if") {
            let c = self.expr()?;
            let a = self.block()?;
            let b = if self.opt("else") { Some(self.block()?) } else { None };
            return Ok(St::If(c, a, b));
        }
        if self.opt("while") {
            let c = self.expr()?;
            let mut iv = vec![];
            while self.opt("invariant") {
                iv.push(self.expr()?);
            }
            self.eat("decreases")?;
            let d = self.expr()?;
            return Ok(St::While(c, iv, d, self.block()?));
        }
        let e = self.expr()?;
        if self.opt("=") {
            let v = self.expr()?;
            self.eat(";")?;
            return Ok(St::Set(e, v));
        }
        self.eat(";")?;
        Ok(St::Do(e))
    }
    fn expr(&mut self) -> R<E> {
        let mut e = self.cmp()?;
        while self.opt("&&") {
            e = E::And(bx(e), bx(self.cmp()?));
        }
        Ok(e)
    }
    fn cmp(&mut self) -> R<E> {
        let e = self.sum()?;
        if let Some(o) = self.one(&["==", "!=", "<", "<=", ">", ">="]) {
            return Ok(E::Cmp(o, bx(e), bx(self.sum()?)));
        }
        Ok(e)
    }
    fn sum(&mut self) -> R<E> {
        let mut e = self.prod()?;
        while let Some(o) = self.one(&["+", "-", "+%", "-%"]) {
            e = E::Bin(o, bx(e), bx(self.prod()?));
        }
        Ok(e)
    }
    fn prod(&mut self) -> R<E> {
        let mut e = self.conv()?;
        while let Some(o) = self.one(&["*", "/", "%", "*%"]) {
            e = E::Bin(o, bx(e), bx(self.conv()?));
        }
        Ok(e)
    }
    fn conv(&mut self) -> R<E> {
        let e = self.post()?;
        if self.opt("as") {
            Ok(E::As(bx(e), self.ty()?))
        } else {
            Ok(e)
        }
    }
    fn args(&mut self) -> R<Args> {
        let mut a = vec![];
        loop {
            let mut n = None;
            if let (Tok::Id(m), Tok::P(":")) = (&self.t[self.i], &self.t[(self.i + 1).min(self.t.len() - 1)]) {
                n = Some(m.clone());
                self.i += 2;
            }
            a.push((n, self.expr()?));
            if !self.opt(",") {
                break;
            }
        }
        self.eat(")")?;
        Ok(a)
    }
    fn post(&mut self) -> R<E> {
        let mut e = match self.t[self.i].clone() {
            Tok::Int(n) => {
                self.i += 1;
                E::Int(n)
            }
            Tok::Id(n) => {
                self.i += 1;
                E::Id(n)
            }
            Tok::P(".") => {
                self.i += 1;
                E::Dot(self.id()?)
            }
            Tok::P("(") => {
                self.i += 1;
                let e = self.expr()?;
                self.eat(")")?;
                e
            }
            x => return no("syntax-error", format!("{x:?}")),
        };
        loop {
            e = if self.opt(".") {
                E::Fld(bx(e), self.id()?)
            } else if self.opt("(") {
                let a = if self.opt(")") { vec![] } else { self.args()? };
                E::Call(bx(e), a)
            } else if self.opt("[") {
                let i = self.expr()?;
                self.eat("]")?;
                E::Ix(bx(e), bx(i))
            } else if self.opt("::") {
                self.eat("[")?;
                let t = self.ty()?;
                self.eat("]")?;
                E::Gen(bx(e), t)
            } else {
                return Ok(e);
            };
        }
    }
}
