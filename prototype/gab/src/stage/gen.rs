//! Random programs of the stage, grown one accepted statement at a time at any place of the text.
use super::{check::*, syntax::*};
use std::collections::HashMap;
pub use crate::base::rng::Rng;
pub const HEAD: &str = "declare app: domain(level: .public, memory: 16384);\ndeclare peer: party(level: .public);\ndeclare log: channel[u64] to peer;\ndeclare first: question[u64, u64] to peer;\ndeclare second: question[u64, u64] to other;\ndeclare other: party(level: .public);\ndeclare audit: channel[u64] to other;\n";
#[derive(Clone)]
enum N {
    L(String),
    C(Vec<Pt>),
}
#[derive(Clone)]
enum Pt {
    L(String),
    B(Vec<N>),
}
enum New {
    No,
    Word(String, bool, bool),
    Array(String),
}
pub struct G {
    k: usize,
    words: Vec<String>,
    sizes: Vec<String>,
    arr: Vec<String>,
    mt: Vec<String>,
    b: Vec<N>,
    asked: bool,
}
fn l(s: impl Into<String>) -> N {
    N::L(s.into())
}
fn p(s: impl Into<String>) -> Pt {
    Pt::L(s.into())
}
fn flat(b: &[N], o: &mut String) {
    for x in b {
        match x {
            N::L(s) => {
                *o += s;
                o.push('\n');
            }
            N::C(v) => {
                for y in v {
                    match y {
                        Pt::L(s) => {
                            *o += s;
                            o.push('\n');
                        }
                        Pt::B(b) => flat(b, o),
                    }
                }
            }
        }
    }
}
fn blocks(b: &[N], at: &mut Vec<(usize, usize)>, o: &mut Vec<Vec<(usize, usize)>>) {
    o.push(at.clone());
    for (i, x) in b.iter().enumerate() {
        if let N::C(v) = x {
            for (j, y) in v.iter().enumerate() {
                if let Pt::B(b) = y {
                    at.push((i, j));
                    blocks(b, at, o);
                    at.pop();
                }
            }
        }
    }
}
fn at<'a>(mut b: &'a mut Vec<N>, w: &[(usize, usize)]) -> &'a mut Vec<N> {
    for (i, j) in w {
        let N::C(v) = &mut b[*i] else { unreachable!() };
        let Pt::B(c) = &mut v[*j] else { unreachable!() };
        b = c;
    }
    b
}
fn text(b: &[N]) -> String {
    let mut o = format!("{HEAD}fn main() on start(domain: app) {{\n");
    flat(b, &mut o);
    o + "xs.free();\n}\n"
}
macro_rules! r { ($g:expr, $($x:expr),+ $(,)?) => { { let v = [$($x.to_string()),+]; $g.of(&v) } } }
impl G {
    fn name(&mut self, c: char) -> String {
        self.k += 1;
        format!("{c}{}", self.k)
    }
    fn lit(&self, g: &mut Rng) -> String {
        let v: &[u64] =
            if g.x(0.3) { &[0, 1, 1, 2, 3, 7, 8, 8, 9, 63, 64, 1 << 63, u64::MAX] } else { &[0, 1, 2, 3, 8, 9] };
        g.of(v).to_string()
    }
    fn leaf(&self, g: &mut Rng, us: bool) -> String {
        if g.x(0.3) {
            return self.lit(g);
        }
        if us {
            return r!(
                g,
                g.of(&self.sizes),
                format!("{}.len", g.of(&self.arr)),
                format!("{} as usize", g.of(&self.words))
            );
        }
        if g.x(1.0 / 7.0) {
            return r!(
                g,
                format!("{}.len as u64", g.of(&self.arr)),
                format!("{} as u64", g.of(&self.sizes)),
                "5 as u64"
            );
        }
        g.of(&self.words)
    }
    fn num(&self, g: &mut Rng, d: u32, us: bool) -> String {
        if d > 2 || g.x(0.45) {
            return self.leaf(g, us);
        }
        let (mut a, mut b) = (self.num(g, d + 1, us), self.num(g, d + 1, us));
        let o = g.of(&["+", "-", "*", "/", "%", "+%", "-%", "*%"]);
        if matches!(o, "/" | "%") && g.x(0.6) {
            b = format!("({b} % 7 + 1)");
        }
        if matches!(o, "+" | "*") && g.x(0.6) {
            a = format!("({a}) % 99");
            b = format!("({b}) % 99");
        }
        if g.x(0.7) {
            format!("({a} {o} {b})")
        } else {
            format!("(({a})) {o} ({b})")
        }
    }
    fn term(&self, g: &mut Rng, us: bool) -> String {
        let a = self.leaf(g, us);
        if g.x(0.7) {
            a
        } else if g.x(0.8) {
            format!("{a} {} {}", g.of(&["+", "-"]), g.of(&[1, 2, 8]))
        } else if g.x(0.1) {
            format!("({a} + 1) * 1")
        } else {
            format!("{a} + 2 * 3")
        }
    }
    fn cmpn(&self, g: &mut Rng, cl: bool) -> String {
        let us = g.to(3) == 2;
        let t = cl || g.x(0.4);
        let f = |g: &mut Rng| if t { self.term(g, us) } else { self.num(g, 0, us) };
        let a = f(g);
        let o = g.of(&["==", "!=", "<", "<=", ">", ">="]);
        format!("{a} {o} {}", f(g))
    }
    fn cond(&self, g: &mut Rng, cl: bool, d: u32) -> String {
        let c = if g.x(0.5) || d > 2 {
            self.cmpn(g, cl)
        } else if g.x(0.3) && !cl {
            let mut all = self.words.clone();
            all.extend(self.sizes.clone());
            let v = g.of(&all);
            let q = r!(
                g,
                format!("{v} > 0"),
                format!("{v} != 0"),
                format!("0 < {v}"),
                format!("1 <= {v}"),
                format!("{v} >= 1")
            );
            let k = r!(
                g,
                format!("{} / {v} {} {}", self.lit(g), g.of(&["<", ">", "==", "!="]), g.of(&[0, 1, 2])),
                format!("{} % {v} < {v}", self.lit(g)),
                format!("{v} - 1 < 8")
            );
            let mut c = format!("{q} && {k}");
            if g.x(0.4) {
                c += &format!(" && {}", self.cond(g, cl, d + 1));
            }
            c
        } else {
            let a = self.cond(g, cl, d + 1);
            format!("{a} && {}", self.cond(g, cl, d + 1))
        };
        if g.x(0.25) {
            format!("({c})")
        } else {
            c
        }
    }
    fn ix(&self, g: &mut Rng) -> String {
        let a = g.of(&self.arr);
        let i = r!(
            g,
            self.num(g, 0, false),
            self.num(g, 0, true),
            format!("{} as usize % {a}.len", g.of(&self.words)),
            format!("{} % 8", g.of(&self.words)),
            format!("{a}.len - 1"),
            g.of(&self.words),
            g.of(&self.sizes)
        );
        format!("{a}[{i}]")
    }
    fn stmt(&mut self, g: &mut Rng) -> (N, New) {
        let us = g.to(4) == 3;
        let ty = if us { "usize" } else { "u64" };
        if g.x(0.12) {
            let (a, b) = (g.of(&self.words), g.of(&self.words));
            let (p1, q) = (g.of(&[1u64, 2, 7, 64, 1000]), g.of(&[1u64, 2, 3, 10]));
            let v = self.name('q');
            let h = r!(g, "", format!(" && {b} <= {}", q + g.of(&[0, 3, 90])));
            let f = |c: String, s: [String; 2]| {
                (N::C(vec![p(format!("if {c} {{")), Pt::B(s.map(l).into()), p("}")]), New::No)
            };
            return match g.to(4) {
                0 => f(
                    format!("{a} <= {p1} && {b} >= {q}{h}"),
                    [format!("let {v} = {a} / {b};"), format!("assert {v} <= {} && {v} <= {a};", p1 / q)],
                ),
                1 => f(
                    format!("{a} <= {p1} && {b} >= {q}{h}"),
                    [format!("let {v} = {a} % {b};"), format!("assert {v} < {b} && {v} <= {a};")],
                ),
                2 => f(
                    format!("{a} <= {p1} && 1 <= {b} && {b} <= {q}"),
                    [format!("let {v} = {a} * {b};"), format!("assert {a} <= {v} && {v} <= {};", p1 * q)],
                ),
                _ => {
                    let e = r!(g, format!("{a} * {b}"), format!("{b} * {a}"));
                    f(
                        format!("{a} >= {q} && {a} <= 99 && {b} >= {q} && {b} <= 99"),
                        [format!("let {v} = {e};"), format!("assert {v} >= {};", q * q)],
                    )
                }
            };
        }
        let x = g.to(100);
        if x < 12 {
            let v = self.name('v');
            let mu = g.x(0.6);
            let t = if g.x(0.6) { format!(": {ty}") } else { String::new() };
            return (
                l(format!("let {}{v}{t} = {};", if mu { "mut " } else { "" }, self.num(g, 0, us))),
                New::Word(v, mu, us),
            );
        }
        if x < 27 {
            let mut m = self.mt.clone();
            m.push("z".into());
            let v = g.of(&m);
            let z = v == "z";
            return (
                l(r!(
                    g,
                    format!("{v} = {};", self.num(g, 0, z)),
                    format!("{v} = {v} {} {};", g.of(&["+", "-"]), g.of(&[1, 1, 2])),
                    format!("{v} = {v} {} {};", g.of(&["+%", "-%", "*%"]), self.leaf(g, z))
                )),
                New::No,
            );
        }
        if x < 33 {
            return (l(format!("{} = {};", self.ix(g), self.num(g, 0, false))), New::No);
        }
        if x < 40 {
            let a = self.ix(g);
            let v = self.name('l');
            return if g.x(0.5) {
                (l(format!("let {}{v} = {a};", g.of(&["", "mut "]))), New::Word(v, false, false))
            } else {
                (l(format!("{} = {a};", g.of(&self.mt))), New::No)
            };
        }
        if x < 48 {
            return (l(format!("assert {};", self.cond(g, true, 0))), New::No);
        }
        if x < 52 {
            return (l(format!("{}.send({});", g.of(&["log", "audit"]), self.num(g, 0, false))), New::No);
        }
        let ends = |more: bool| {
            let mut v = vec![];
            if more {
                v.push(l("log.send(7);"));
            }
            v.push(l("xs.free();"));
            v.push(l("return;"));
            Pt::B(v)
        };
        if x < 60 {
            let a = self.name('a');
            let n = r!(g, self.lit(g), self.num(g, 0, true), "n as usize % 9");
            return (
                N::C(vec![
                    p(format!("let {}{a} = memory.allocate_slice::[u64]({n}) else {{", g.of(&["", "mut ", "mut "]))),
                    ends(g.x(0.3)),
                    p("}"),
                ]),
                New::Array(a),
            );
        }
        if x < 63 {
            return (l(format!("{}.free();", g.of(&self.arr))), New::No);
        }
        if x < 67 && !self.asked {
            let (q, v) = (self.name('p'), self.name('w'));
            return (
                N::C(vec![
                    p(format!(
                        "let {q} = second.ask({}); let {}{v}{} = {q}.poll({}) else {{",
                        self.num(g, 0, false),
                        g.of(&["", "mut "]),
                        g.of(&["", ": u64"]),
                        g.of(&[1, 1, 2, 5])
                    )),
                    ends(false),
                    p("}"),
                ]),
                New::Word(v, false, false),
            );
        }
        if x < 70 {
            return (l(g.of(&["return;", "xs.free(); return;"])), New::No);
        }
        if x < 85 {
            let mut v = vec![p(format!("if {} {{", self.cond(g, false, 0))), Pt::B(vec![])];
            if g.x(0.6) {
                v.push(p("} else {"));
                v.push(Pt::B(vec![]));
            }
            v.push(p("}"));
            return (N::C(v), New::No);
        }
        let i = g.of(&self.mt);
        let q = r!(g, g.of(&[3, 8]), g.of(&self.words), "n % 9");
        let lp = |h: String, b: N| (N::C(vec![p(h), Pt::B(vec![b]), p("}")]), New::No);
        match g.to(20) {
            0..=8 => {
                let z = r!(g, format!("{i} = 0; "), "");
                let v = r!(
                    g,
                    "",
                    format!("invariant {i} <= {q} "),
                    format!("invariant {} ", self.cond(g, true, 0)),
                    format!("invariant {} invariant {i} {} {q} + 1 ", self.cond(g, true, 0), g.of(&["<", "<=", "!="])),
                    format!(
                        "invariant {} {} {} * 1 as u64 + 1 ",
                        self.lit(g),
                        g.of(&[">", ">=", "!=", "==", "<"]),
                        self.lit(g)
                    ),
                    format!("invariant 0 <= {i} && {i} <= {q} ")
                );
                lp(
                    format!("{z}while {i} < {q} {v}decreases {q} - {i} {{"),
                    l(format!("{i} = {i} + {};", g.of(&[0, 1, 1, 1, 2]))),
                )
            }
            9..=13 => {
                let c = r!(
                    g,
                    format!("{i} > 0"),
                    format!("{i} >= 1"),
                    format!("{i} != 0"),
                    format!("{i} +% 1 > 1"),
                    format!("0 < {i} && {}", self.cond(g, false, 0))
                );
                lp(format!("while {c} decreases {i} {{"), l(format!("{i} = {i} - 1;")))
            }
            14 | 15 => lp(format!("while {i} > 0 decreases {i} {{"), l(format!("{i} = {i} / 2;"))),
            _ => {
                let k = g.of(&self.mt);
                lp(
                    format!("while {i} < {k} decreases {k} - {i} {{"),
                    N::C(vec![
                        p(format!("if {} {{", self.cond(g, false, 0))),
                        Pt::B(vec![l(format!("{i} = {i} + {};", g.of(&[0, 1, 1])))]),
                        p("} else {"),
                        Pt::B(vec![l(format!("{k} = {k} - 1;"))]),
                        p("}"),
                    ]),
                )
            }
        }
    }
}
pub fn grow(g: &mut Rng, n: usize, z: &Set, refused: &mut HashMap<String, usize>) -> String {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let q = "let s0 = second.ask(1); let s1 = s0.poll(1) else { xs.free(); return; }";
    let mut t = G {
        k: 0,
        words: s(&["n", "i", "j"]),
        sizes: s(&["z"]),
        arr: s(&["xs"]),
        mt: s(&["i", "j"]),
        asked: false,
        b: [
            "let f = first.ask(0);",
            "let n = f.poll(3) else { return; }",
            "let mut i: u64 = 0;",
            "let mut j = n % 9;",
            "let mut xs = memory.allocate_slice::[u64](8) else { return; }",
            "let mut z = xs.len;",
            q,
            "log.send(0);",
            "audit.send(1);",
        ]
        .map(l)
        .into(),
    };
    for _ in 0..n {
        let (x, e) = t.stmt(g);
        let two = match &x {
            N::L(s) => s.contains("second"),
            N::C(v) => matches!(&v[0], Pt::L(s) if s.contains("second")),
        };
        if two {
            t.b.remove(6);
        }
        let mut w = vec![];
        blocks(&t.b, &mut vec![], &mut w);
        let w = g.of(&w);
        let b = at(&mut t.b, &w);
        let lo = if w.is_empty() { b.len().min(9) } else { 0 };
        let i = lo + g.to(b.len() - lo + 1);
        b.insert(i, x);
        let hi = if let New::Array(a) = &e {
            let h = i + 1 + g.to(b.len() - i);
            b.insert(h, l(format!("{a}.free();")));
            Some(h)
        } else {
            None
        };
        match check(&text(&t.b), z) {
            Ok(_) => {
                match e {
                    New::Word(v, mu, us) => {
                        if mu && !us {
                            t.mt.push(v.clone());
                        }
                        if us {
                            t.sizes.push(v)
                        } else {
                            t.words.push(v)
                        }
                    }
                    New::Array(a) => t.arr.push(a),
                    New::No => {}
                }
                t.asked |= two;
            }
            Err(e) => {
                *refused.entry(e.0.into()).or_default() += 1;
                let b = at(&mut t.b, &w);
                if let Some(h) = hi {
                    b.remove(h);
                }
                b.remove(i);
                if two {
                    t.b.insert(6, l(q));
                }
            }
        }
    }
    text(&t.b)
}
/// some names of the program become words of the library; kept while the stage accepts
pub fn rename(t: &str, g: &mut Rng, pool: &[String], z: &Set, done: &mut usize) -> String {
    let split = |t: &str| -> Vec<String> {
        let b = t.as_bytes();
        let mut v = vec![];
        let mut i = 0;
        while i < b.len() {
            let f = i;
            i += 1;
            if word(b[f]) {
                while i < b.len() && word(b[i]) {
                    i += 1;
                }
            }
            v.push(t[f..i].to_string());
        }
        v
    };
    let mut body = t.to_string();
    let w = split(t);
    let mut names: Vec<String> = vec![];
    for i in 0..w.len() {
        if matches!(&*w[i], "let" | "declare" | "fn") {
            let k = if w.get(i + 2).map_or(false, |x| x == "mut") { i + 4 } else { i + 2 };
            if let Some(n) = w.get(k) {
                names.push(n.clone());
            }
        }
    }
    names.sort();
    names.dedup();
    for _ in 0..5 {
        let o = g.of(&names);
        let n = g.of(pool);
        let w = split(&body);
        if w.contains(&n) {
            continue;
        }
        let mut q = String::new();
        for i in 0..w.len() {
            let label = w.get(i + 1).map_or(false, |x| x == ":")
                && !matches!(
                    w.get(i + 3).map(|x| &**x),
                    Some("domain" | "party" | "channel" | "question" | "u64" | "usize")
                );
            q += if w[i] == o && (i == 0 || w[i - 1] != ".") && !label { &n } else { &w[i] };
        }
        if check(&q, z).is_ok() {
            body = q;
            *done += 1;
        }
    }
    body
}
