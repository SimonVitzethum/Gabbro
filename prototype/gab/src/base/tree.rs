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
    /// How many times the effort of one clause `@clause_effort(n)` gives to this clause, 0 without one.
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
    /// How a declaration or member is shown: 0 private, 1 `pub`, 2 `pub(folder)`.
    pub fn pub_vis(&self) -> u8 {
        match self.one("visible") {
            Some(v) if v.has("folder") => 2,
            Some(_) => 1,
            None => u8::from(self.has("pub")),
        }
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
    if matches!(at(i), "ensures" | "requires" | "invariant" | "assert") && at(i + 1) == "match"
        || at(i) == "match" && (rule.contains("clause") || rule.contains("formula"))
    {
        return ": a clause is a formula (22.7), not a match".into();
    }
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
    let (root, errs) = parse_all(g, lexer, text);
    match (root, errs.into_iter().next()) {
        (Some(root), None) => Ok(root),
        (_, Some(e)) => Err(e),
        (None, None) => Err("line 1: unreadable".into()),
    }
}

/// Words that start a declaration, for resynchronising after an error.
const DECL_START: [&str; 13] = [
    "pub", "fn", "use", "declare", "static", "record", "union", "interface", "type", "const", "implement",
    "layout", "@",
];

/// Reads a text, gathering every error it can find: after one, the rest of
/// the declaration is skipped to the next declaration at the outer level,
/// and reading goes on there. The tree of what could be read stands.
pub fn parse_all(g: &Grammar, lexer: &Lexer, text: &str) -> (Option<Np>, Vec<String>) {
    let mut toks = match lexer.read(text) {
        Ok(t) => t,
        Err(e) => return (None, vec![e]),
    };
    let mut kinds: Vec<u16> = vec![];
    for t in &toks {
        match g.term(t.t) {
            Some(k) => kinds.push(k),
            None => return (None, vec![format!("line {}: {} is no word of this grammar", t.l, t.s)]),
        }
    }
    kinds.extend([Grammar::END; 2]);
    let place = |i: usize, toks: &[Tok]| toks.get(i).map_or("the end".into(), |t| format!("line {}", t.l));
    let decl = g.rules.iter().position(|r| &*r.name == "item").map(|d| d as u16);
    let sync = |from: usize, toks: &[Tok]| -> Option<usize> {
        let (mut depth, mut k) = (0i32, from + 1);
        while k < toks.len() {
            let s = &*toks[k].s;
            match s {
                "{" => depth += 1,
                "}" => depth = (depth - 1).max(0),
                _ => {
                    if depth == 0 && (DECL_START.contains(&s) || s.starts_with('@')) {
                        return Some(k);
                    }
                }
            }
            k += 1;
        }
        None
    };
    let mut open = vec![Open { rule: "$", line: 0, children: vec![] }];
    let (mut work, mut i) = (vec![Work::Sym(Sym::N(g.start))], 0);
    let mut errs: Vec<String> = vec![];
    let mut aborted = false;
    while let Some(w) = work.pop() {
        let fail: Option<String> = match w {
            Work::Close => {
                if open.len() == 2 && kinds[i] != Grammar::END {
                    // More declarations stand after a recovered one: read the next.
                    if let Some(d) = decl {
                        work.push(Work::Close);
                        work.push(Work::Sym(Sym::N(d)));
                    } else {
                        close(&mut open);
                    }
                } else {
                    close(&mut open);
                }
                None
            }
            Work::Sym(Sym::T(t)) => {
                if kinds[i] != t {
                    let (want, got) = (g.terms[t as usize], g.terms[kinds[i] as usize]);
                    Some(format!("{}: expected {want}, got {got}{}", place(i, &toks), hint("", &toks, i)))
                } else {
                    open.last_mut().unwrap().children.push(X::T(toks[i]));
                    i += 1;
                    None
                }
            }
            Work::Sym(Sym::N(n)) => {
                let rule = &g.rules[n as usize];
                match g.choose(n, kinds[i], kinds[i + 1]) {
                    None => {
                        let got = g.terms[kinds[i] as usize];
                        Some(format!("{}: in {} unexpected {got}{}", place(i, &toks), rule.name, hint(rule.name, &toks, i)))
                    }
                    Some(k) => {
                        if g.is_name(n) {
                            toks[i].t = "IDENT";
                        }
                        if !rule.helper {
                            let line = toks.get(i).map_or(0, |t| t.l);
                            open.push(Open { rule: rule.name, line, children: vec![] });
                            work.push(Work::Close);
                        }
                        work.extend(rule.alts[k].iter().rev().map(|s| Work::Sym(*s)));
                        None
                    }
                }
            }
        };
        if let Some(e) = fail {
            errs.push(e);
            if errs.len() >= 50 {
                aborted = true;
                break;
            }
            let Some(d) = decl else { aborted = true; break };
            let Some(j) = sync(i, &toks) else { aborted = true; break };
            i = j;
            open.truncate(2.min(open.len()));
            if open.len() == 1 {
                open.push(Open { rule: g.rules[g.start as usize].name, line: 0, children: vec![] });
            }
            work.clear();
            work.push(Work::Close);
            work.push(Work::Sym(Sym::N(d)));
        }
    }
    if aborted {
        return (None, errs);
    }
    if kinds[i] != Grammar::END {
        errs.push(format!("{}: the text goes on", place(i, &toks)));
    }
    let mut kids: Vec<Np> = open
        .pop()
        .map(|dollar| dollar.children.into_iter().filter_map(|x| if let X::N(n) = x { Some(n) } else { None }).collect())
        .unwrap_or_default();
    if kids.is_empty() {
        return (None, errs);
    }
    let mut root = kids.remove(0);
    if !kids.is_empty() {
        let mut c = root.c.clone();
        for n in kids {
            c.extend(n.c.clone());
        }
        root = Arc::new(Node { n: root.n.clone(), c, l: root.l, mutable: root.mutable, steps: root.steps });
    }
    (Some(root), errs)
}

/// Closes the innermost node. A `clause` stands for its last part, and `mut` of a parameter becomes a mark.
fn close(open: &mut Vec<Open>) {
    let mut o = open.pop().unwrap();
    let parent = &mut open.last_mut().unwrap().children;
    if o.rule == "clause" {
        let last = o.children.pop().unwrap();
        let of = |x: &X| x.text().chars().filter(char::is_ascii_digit).collect::<String>().parse().ok();
        let marked = o.children.get(1).is_some_and(|x| x.s() == "clause_effort");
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
    /// A text read with every error found, and what could be read of it.
    pub fn read_all(&self, text: &str) -> (Option<Np>, Vec<String>) {
        parse_all(&self.grammar, &self.lexer, text)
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
