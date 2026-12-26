//! The parse tree: the rules of the grammar as nodes, the tokens as leaves.
use super::gram::{Grammar, Lexer, Sym, Tok};
use super::name::Name;
use std::sync::Arc;

pub struct Node {
    pub n: Name,
    pub c: Vec<X>,
    pub l: usize,
    /// A parameter written with `mut`; the word itself is no child.
    pub mutable: bool,
    /// The steps that `@clause_steps(n)` gives to a clause, 0 without one.
    pub steps: usize,
}
pub type Np = Arc<Node>;

#[derive(Clone)]
pub enum X {
    T(Tok),
    N(Np),
}

impl X {
    /// Is it one of these tokens?
    pub fn is(&self, kinds: &[&str]) -> bool {
        matches!(self, X::T(t) if kinds.contains(&t.t))
    }
    pub fn tok(&self) -> Option<&Tok> {
        match self {
            X::T(t) => Some(t),
            X::N(_) => None,
        }
    }
    pub fn node(&self) -> Option<&Np> {
        match self {
            X::N(n) => Some(n),
            X::T(_) => None,
        }
    }
    /// The text of a token, empty for a node.
    pub fn s(&self) -> Name {
        self.tok().map_or("", |t| t.s)
    }
    pub fn t(&self) -> Name {
        self.tok().map_or("", |t| t.t)
    }
    pub fn is_node(&self, n: &str) -> bool {
        self.node().is_some_and(|x| x.n == n)
    }
    pub fn text(&self) -> String {
        let mut r = String::new();
        self.write(&mut r);
        r
    }
    fn write(&self, r: &mut String) {
        match self {
            X::T(t) => r.push_str(t.s),
            X::N(n) => n.c.iter().for_each(|x| x.write(r)),
        }
    }
    fn write_first(&self, r: &mut String, budget: &mut usize) {
        match self {
            X::T(t) => {
                if *budget > 0 {
                    r.push_str(t.s);
                    *budget = budget.saturating_sub(t.s.chars().count());
                }
            }
            X::N(n) => {
                for x in &n.c {
                    if *budget == 0 {
                        break;
                    }
                    x.write_first(r, budget);
                }
            }
        }
    }
}

impl Node {
    pub fn all<'a>(&'a self, kinds: &'a [&'a str]) -> impl Iterator<Item = &'a Np> + 'a {
        self.c.iter().filter_map(|x| x.node()).filter(move |x| kinds.contains(&x.n))
    }
    pub fn list(&self, kind: &str) -> Vec<Np> {
        self.c.iter().filter_map(|x| x.node()).filter(|x| x.n == kind).cloned().collect()
    }
    pub fn one(&self, kind: &str) -> Option<&Np> {
        self.c.iter().filter_map(|x| x.node()).find(|x| x.n == kind)
    }
    pub fn the(&self, kind: &str) -> &Np {
        self.one(kind).unwrap_or_else(|| panic!("{} without {kind} in line {}", self.n, self.l))
    }
    pub fn has(&self, token: &str) -> bool {
        self.c.iter().any(|x| x.is(&[token]))
    }
    /// The names that stand in it directly.
    pub fn names(&self) -> Vec<Name> {
        self.c.iter().filter(|x| x.is(&["IDENT"])).map(X::s).collect()
    }
    pub fn text(&self) -> String {
        self.c.iter().map(X::text).collect()
    }
    /// The first `n` characters of the text, without writing the rest.
    pub fn text_first(&self, n: usize) -> String {
        let mut r = String::new();
        let mut budget = n;
        for x in &self.c {
            if budget == 0 {
                break;
            }
            x.write_first(&mut r, &mut budget);
        }
        r.chars().take(n).collect()
    }
    /// The text with a space between the tokens, so that it can be read again.
    pub fn spaced(&self) -> String {
        let of = |x: &X| x.node().map_or(x.s().to_string(), |n| n.spaced());
        self.c.iter().map(of).collect::<Vec<_>>().join(" ")
    }
    /// Walks all nodes below, this one included.
    pub fn visit(&self, f: &mut dyn FnMut(&Node)) {
        f(self);
        self.c.iter().filter_map(|x| x.node()).for_each(|x| x.visit(f));
    }
}

struct Open {
    rule: Name,
    line: usize,
    children: Vec<X>,
}

enum Work {
    Sym(Sym),
    Close,
}

/// What most often stands behind an error at this token.
fn hint(rule: Name, toks: &[Tok], i: usize) -> String {
    let at = |k: usize| toks.get(k).map_or("", |t| &*t.s);
    if at(i) == ";" && i > 0 && at(i - 1) == "}" || at(i) == "}" && at(i + 1) == ";" {
        return ": what ends with a block or with the } of a choice takes no ;".into();
    }
    if rule == "end" && at(i) == "," {
        return ": several parts of a result are bare names or are named, `count: n + 1, rest`".into();
    }
    if matches!(rule, "choice" | "match_stmt" | "act") && (at(i) == "=>" || at(i + 1) == "}") {
        return ": each arm of a `match` ends with ; or with a block".into();
    }
    let word = |k: usize| toks.get(k).is_some_and(|t| t.t == t.s && t.s.starts_with(|c: char| c.is_ascii_lowercase()));
    match [i, i + 1].into_iter().find(|k| word(*k) && matches!(at(k + 1), ":" | "=" | ",")) {
        Some(k) => format!(": {} is a reserved word and names nothing", at(k)),
        None => String::new(),
    }
}

/// Reads a text from the start symbol of the grammar.
pub fn parse(g: &Grammar, lexer: &Lexer, text: &str) -> Result<Np, String> {
    let mut toks = lexer.read(text)?;
    let mut kinds: Vec<u16> = vec![];
    for t in &toks {
        kinds.push(g.term(t.t).ok_or_else(|| format!("line {}: {} is no word of this grammar", t.l, t.s))?);
    }
    kinds.extend([Grammar::END; 2]);
    let place = |i: usize, toks: &[Tok]| toks.get(i).map_or("the end".into(), |t| format!("line {}", t.l));
    let mut open = vec![Open { rule: "$", line: 0, children: vec![] }];
    let (mut work, mut i) = (vec![Work::Sym(Sym::N(g.start))], 0);
    while let Some(w) = work.pop() {
        match w {
            Work::Close => close(&mut open),
            Work::Sym(Sym::T(t)) => {
                if kinds[i] != t {
                    let (want, got) = (g.terms[t as usize], g.terms[kinds[i] as usize]);
                    return Err(format!("{}: expected {want}, got {got}{}", place(i, &toks), hint("", &toks, i)));
                }
                open.last_mut().unwrap().children.push(X::T(toks[i]));
                i += 1;
            }
            Work::Sym(Sym::N(n)) => {
                let rule = &g.rules[n as usize];
                let Some(k) = g.choose(n, kinds[i], kinds[i + 1]) else {
                    let got = g.terms[kinds[i] as usize];
                    return Err(format!("{}: in {} unexpected {got}{}", place(i, &toks), rule.name, hint(rule.name, &toks, i)));
                };
                if g.is_name(n) {
                    toks[i].t = "IDENT";
                }
                if !rule.helper {
                    let line = toks.get(i).map_or(0, |t| t.l);
                    open.push(Open { rule: rule.name, line, children: vec![] });
                    work.push(Work::Close);
                }
                work.extend(rule.alts[k].iter().rev().map(|s| Work::Sym(*s)));
            }
        }
    }
    if kinds[i] != Grammar::END {
        return Err(format!("{}: the text goes on", place(i, &toks)));
    }
    let X::N(root) = open.pop().unwrap().children.remove(0) else { unreachable!() };
    Ok(root)
}

/// Closes the innermost node. A `clause` stands for its last part, and `mut` of a parameter becomes a mark.
fn close(open: &mut Vec<Open>) {
    let mut o = open.pop().unwrap();
    let parent = &mut open.last_mut().unwrap().children;
    if o.rule == "clause" {
        let last = o.children.pop().unwrap();
        let of = |x: &X| x.text().chars().filter(char::is_ascii_digit).collect::<String>().parse().ok();
        let marked = o.children.get(1).is_some_and(|x| x.s() == "clause_steps");
        let steps = o.children.iter().find(|x| x.is_node("arguments")).filter(|_| marked).and_then(of);
        parent.push(match (steps, last) {
            (Some(steps), X::N(e)) => X::N(Arc::new(Node { n: e.n, c: e.c.clone(), l: e.l, mutable: e.mutable, steps })),
            (_, last) => last,
        });
        return;
    }
    let mutable = o.rule == "param" && o.children.first().is_some_and(|x| x.s() == "mut");
    if mutable {
        o.children.remove(0);
    }
    parent.push(X::N(Arc::new(Node { n: o.rule, c: o.children, l: o.line, mutable, steps: 0 })));
}

/// Grammar and lexer together.
pub struct Reader {
    pub grammar: Grammar,
    pub lexer: Lexer,
}

impl Reader {
    pub fn new(grammar: Grammar) -> Reader {
        Reader { lexer: grammar.lexer(), grammar }
    }
    pub fn read(&self, text: &str) -> Result<Np, String> {
        parse(&self.grammar, &self.lexer, text)
    }
    /// A single clause, as the tools write some themselves.
    pub fn clause(&self, text: &str) -> Np {
        self.try_clause(text).expect("a clause")
    }
    pub fn try_clause(&self, text: &str) -> Option<Np> {
        let root = self.read(&format!("fn f() requires {text};")).ok()?;
        let mut found = None;
        root.visit(&mut |n| {
            if n.n == "clauses" && found.is_none() {
                found = n.one("expr").cloned();
            }
        });
        found
    }
}
