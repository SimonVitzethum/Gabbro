//! The grammar of the document: its EBNF is read, flattened and proved strong LL(2); the table drives the parser.
use super::name::{name, Name};
use super::rx::rx;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A right side as it is written.
pub enum Item {
    Word(Name),
    Rule(Name),
    Group(Alts),
    Maybe(Alts),
    Many(Alts),
}
pub type Alts = Vec<Vec<Item>>;

#[derive(Clone, Copy, PartialEq)]
pub enum Sym {
    T(u16),
    N(u16),
}

pub struct Rule {
    pub name: Name,
    /// Made by the flattening: its children belong to the rule it was made for.
    pub helper: bool,
    pub alts: Vec<Vec<Sym>>,
}

pub struct Grammar {
    pub rules: Vec<Rule>,
    pub terms: Vec<Name>,
    pub start: u16,
    /// For each rule and each pair of next terminals the alternative, 255 where there is none.
    table: Vec<Vec<u8>>,
    pub conflicts: Vec<String>,
    /// The rules in which a first token leaves several alternatives, each with these tokens.
    pub second: Vec<(Name, Vec<Name>)>,
    pub sources: BTreeMap<Name, Alts>,
    term_index: HashMap<Name, u16>,
    any_name: u16,
}

const NONE: u8 = 255;
/// The words that are names where a name is expected.
const JOINING: [&str; 6] = ["at", "to", "from", "after", "on", "folder"];

pub fn read_rules(ebnf: &str) -> Result<BTreeMap<Name, Alts>, String> {
    let text = rx(r"(?s)\(\*.*?\*\)").replace(ebnf, |_| String::new());
    let toks: Vec<String> =
        rx(r#""(?:[^"]+)"|[A-Za-z_]+|[=;|{}\[\]()]"#).all(&text).iter().map(|c| c.g(0).to_string()).collect();
    let (mut rules, mut i) = (BTreeMap::new(), 0);
    while i < toks.len() {
        let n = name(&toks[i]);
        if toks.get(i + 1).map(String::as_str) != Some("=") {
            return Err(format!("no = after {n}"));
        }
        i += 2;
        let a = read_alts(&toks, &mut i);
        if toks.get(i).map(String::as_str) != Some(";") {
            return Err(format!("no ; after the rule {n}"));
        }
        i += 1;
        if rules.insert(n, a).is_some() {
            return Err(format!("{n} is defined twice"));
        }
    }
    Ok(rules)
}

fn read_alts(toks: &[String], i: &mut usize) -> Alts {
    let mut all = vec![vec![]];
    while *i < toks.len() {
        let t = toks[*i].as_str();
        match t {
            ";" | ")" | "]" | "}" => break,
            "|" => {
                all.push(vec![]);
                *i += 1;
                continue;
            }
            "(" | "[" | "{" => {
                *i += 1;
                let inner = read_alts(toks, i);
                all.last_mut().unwrap().push(match t {
                    "(" => Item::Group(inner),
                    "[" => Item::Maybe(inner),
                    _ => Item::Many(inner),
                });
            }
            _ if t.starts_with('"') => all.last_mut().unwrap().push(Item::Word(name(&t[1..t.len() - 1]))),
            _ if t == t.to_uppercase() => all.last_mut().unwrap().push(Item::Word(name(t))),
            _ => all.last_mut().unwrap().push(Item::Rule(name(t))),
        }
        *i += 1;
    }
    all
}

/// Rules that are named and not defined, and rules that nothing names.
pub fn loose(rules: &BTreeMap<Name, Alts>, start: &str) -> (BTreeSet<Name>, BTreeSet<Name>) {
    fn walk(a: &Alts, used: &mut BTreeSet<Name>) {
        for e in a.iter().flatten() {
            match e {
                Item::Rule(n) => {
                    used.insert(n);
                }
                Item::Word(_) => {}
                Item::Group(b) | Item::Maybe(b) | Item::Many(b) => walk(b, used),
            }
        }
    }
    let mut used = BTreeSet::new();
    rules.values().for_each(|a| walk(a, &mut used));
    let undefined = used.iter().filter(|n| !rules.contains_key(*n)).copied().collect();
    let unused = rules.keys().filter(|n| !used.contains(*n) && **n != start).copied().collect();
    (undefined, unused)
}

struct Flat {
    rules: Vec<Rule>,
    index: HashMap<Name, u16>,
    terms: Vec<Name>,
    term_index: HashMap<Name, u16>,
}

impl Flat {
    fn term(&mut self, n: Name) -> u16 {
        if let Some(i) = self.term_index.get(n) {
            return *i;
        }
        let i = self.terms.len() as u16;
        self.terms.push(n);
        self.term_index.insert(n, i);
        i
    }
    fn rule(&mut self, n: Name, helper: bool) -> u16 {
        self.rules.push(Rule { name: n, helper, alts: vec![] });
        self.rules.len() as u16 - 1
    }
    fn alts(&mut self, a: &Alts, base: Name) -> Vec<Vec<Sym>> {
        a.iter().map(|s| s.iter().map(|e| self.item(e, base)).collect()).collect()
    }
    fn item(&mut self, e: &Item, base: Name) -> Sym {
        match e {
            Item::Word("IDENT") => Sym::N(self.index["#name"]),
            Item::Word(w) => Sym::T(self.term(w)),
            Item::Rule(n) => Sym::N(self.index[n]),
            Item::Group(a) | Item::Maybe(a) | Item::Many(a) => {
                let r = self.rule(base, true);
                let mut alts = self.alts(a, base);
                if matches!(e, Item::Many(_)) {
                    alts.iter_mut().for_each(|x| x.push(Sym::N(r)));
                }
                if !matches!(e, Item::Group(_)) {
                    alts.push(vec![]);
                }
                self.rules[r as usize].alts = alts;
                Sym::N(r)
            }
        }
    }
}

/// Sets of words of at most two terminals: bit `a * width + b`, where index 0 stands for "nothing".
#[derive(Clone, PartialEq)]
struct Pairs {
    bits: Vec<u64>,
    width: usize,
}

impl Pairs {
    fn new(width: usize) -> Pairs {
        Pairs { bits: vec![0; (width * width).div_ceil(64)], width }
    }
    fn of(width: usize, a: usize, b: usize) -> Pairs {
        let mut p = Pairs::new(width);
        p.add(a * width + b);
        p
    }
    fn add(&mut self, i: usize) {
        self.bits[i / 64] |= 1 << (i % 64);
    }
    fn union(&mut self, o: &Pairs) -> bool {
        let mut grew = false;
        for (x, y) in self.bits.iter_mut().zip(&o.bits) {
            grew |= *y & !*x != 0;
            *x |= y;
        }
        grew
    }
    fn all(&self) -> impl Iterator<Item = usize> + '_ {
        self.bits.iter().enumerate().filter(|(_, w)| **w != 0).flat_map(|(i, w)| {
            (0..64).filter(move |b| w >> b & 1 == 1).map(move |b| i * 64 + b)
        })
    }
    fn full(&self) -> bool {
        self.all().all(|i| i % self.width != 0)
    }
    /// Every word of this set followed by every word of the other, cut after two terminals.
    fn then(&self, o: &Pairs) -> Pairs {
        let w = self.width;
        let mut r = Pairs::new(w);
        let mut firsts = Pairs::new(w);
        o.all().for_each(|i| firsts.add(i / w));
        for i in self.all() {
            match (i / w, i % w) {
                (0, _) => {
                    r.union(o);
                }
                (a, 0) => firsts.all().for_each(|b| r.add(a * w + b)),
                _ => r.add(i),
            }
        }
        r
    }
}

struct Sets {
    first: Vec<Pairs>,
    follow: Vec<Pairs>,
    width: usize,
}

impl Sets {
    fn first_of(&self, s: &[Sym]) -> Pairs {
        let mut r = Pairs::of(self.width, 0, 0);
        for e in s {
            if r.full() {
                break;
            }
            r = match e {
                Sym::T(t) => r.then(&Pairs::of(self.width, *t as usize, 0)),
                Sym::N(n) => r.then(&self.first[*n as usize]),
            };
        }
        r
    }
    fn build(rules: &[Rule], width: usize, start: u16) -> Sets {
        let empty = vec![Pairs::new(width); rules.len()];
        let mut s = Sets { first: empty.clone(), follow: empty, width };
        let mut again = true;
        while again {
            again = false;
            for (n, r) in rules.iter().enumerate().rev() {
                for a in &r.alts {
                    let x = s.first_of(a);
                    again |= s.first[n].union(&x);
                }
            }
        }
        s.follow[start as usize] = Pairs::of(width, END, END);
        again = true;
        while again {
            again = false;
            for (n, r) in rules.iter().enumerate() {
                for a in &r.alts {
                    for (i, e) in a.iter().enumerate() {
                        if let Sym::N(m) = e {
                            let x = s.first_of(&a[i + 1..]).then(&s.follow[n]);
                            again |= s.follow[*m as usize].union(&x);
                        }
                    }
                }
            }
        }
        s
    }
}

/// The index of the terminal that stands for the end of the text.
const END: usize = 1;

impl Grammar {
    pub fn new(sources: BTreeMap<Name, Alts>, start: &str) -> Grammar {
        let mut f = Flat { rules: vec![], index: HashMap::new(), terms: vec!["", "$"], term_index: HashMap::new() };
        for n in sources.keys().copied().chain(["#name"]) {
            let i = f.rule(n, n == "#name");
            f.index.insert(n, i);
        }
        for (n, a) in &sources {
            let alts = f.alts(a, n);
            let i = f.index[n] as usize;
            f.rules[i].alts = alts;
        }
        let any_name = f.index["#name"];
        let ident = f.term("IDENT");
        let words: Vec<u16> = JOINING.iter().filter_map(|w| f.term_index.get(w).copied()).collect();
        f.rules[any_name as usize].alts = [ident].iter().chain(&words).map(|t| vec![Sym::T(*t)]).collect();
        let start = f.index[start];
        let mut g = Grammar {
            rules: f.rules,
            terms: f.terms,
            start,
            table: vec![],
            conflicts: vec![],
            second: vec![],
            sources,
            term_index: f.term_index,
            any_name,
        };
        g.fill_table();
        g
    }
    fn fill_table(&mut self) {
        let w = self.terms.len();
        let sets = Sets::build(&self.rules, w, self.start);
        for (n, r) in self.rules.iter().enumerate() {
            let mut t = vec![NONE; w * w];
            for (k, a) in r.alts.iter().enumerate() {
                for x in sets.first_of(a).then(&sets.follow[n]).all() {
                    if t[x] != NONE && t[x] != k as u8 {
                        let pair = (self.terms[x / w], self.terms[x % w]);
                        self.conflicts.push(format!("{} {pair:?} {} {k}", r.name, t[x]));
                    }
                    t[x] = k as u8;
                }
            }
            let several = |a: &usize| {
                let mut ks = t[a * w..(a + 1) * w].iter().filter(|k| **k != NONE);
                ks.next().is_some_and(|k| ks.any(|x| x != k))
            };
            let first: Vec<Name> = (0..w).filter(several).map(|a| self.terms[a]).collect();
            if !first.is_empty() {
                self.second.push((r.name, first));
            }
            self.table.push(t);
        }
    }
    pub fn choose(&self, rule: u16, a: u16, b: u16) -> Option<usize> {
        let k = self.table[rule as usize][a as usize * self.terms.len() + b as usize];
        (k != NONE).then_some(k as usize)
    }
    pub fn term(&self, n: &str) -> Option<u16> {
        self.term_index.get(n).copied()
    }
    pub fn is_name(&self, rule: u16) -> bool {
        rule == self.any_name
    }
    pub const END: u16 = END as u16;
    /// The words of the language: terminals that begin with a small letter.
    pub fn words(&self) -> BTreeSet<Name> {
        self.terms[2..].iter().filter(|t| t.starts_with(|c: char| c.is_ascii_lowercase())).copied().collect()
    }
    pub fn signs(&self) -> Vec<Name> {
        let mut s: Vec<Name> =
            self.terms[2..].iter().filter(|t| !t.starts_with(|c: char| c.is_ascii_alphabetic())).copied().collect();
        s.sort_by_key(|t| std::cmp::Reverse(t.len()));
        s
    }
    pub fn lexer(&self) -> Lexer {
        // signs grouped by their first byte, longest first within a group: a sign can only match
        // where its first byte does, so the scan looks at one group, in the same order as before
        let mut signs = self.signs();
        signs.sort_by(|a, b| a.as_bytes()[0].cmp(&b.as_bytes()[0]).then(b.len().cmp(&a.len())));
        let mut at = [signs.len() as u16; 257];
        for (i, s2) in signs.iter().enumerate() {
            let f = s2.as_bytes()[0] as usize;
            if at[f] == signs.len() as u16 {
                at[f] = i as u16;
            }
        }
        for f in (0..256).rev() {
            if at[f] == signs.len() as u16 {
                at[f] = at[f + 1];
            }
        }
        Lexer { words: self.words(), signs, at }
    }
}

/// One token: its kind (a word or sign stands for itself), its text, its line.
#[derive(Clone, Copy, Debug)]
pub struct Tok {
    pub t: Name,
    pub s: Name,
    pub l: usize,
}

pub struct Lexer {
    words: BTreeSet<Name>,
    /// Signs sorted by first byte, then by length descending; `at[b]..at[b+1]` is the group of byte b.
    signs: Vec<Name>,
    at: [u16; 257],
}

impl Lexer {
    pub fn read(&self, s: &str) -> Result<Vec<Tok>, String> {
        let b = s.as_bytes();
        let (mut i, mut line, mut all) = (0, 1, vec![]);
        while i < b.len() {
            let rest = &s[i..];
            let blank = blank(rest);
            if blank > 0 {
                line += rest[..blank].matches('\n').count();
                i += blank;
                continue;
            }
            let (kind, len) = match literal(rest) {
                Some(x) => x,
                None => {
                    let f = rest.as_bytes()[0] as usize;
                    match self.signs[usize::from(self.at[f])..usize::from(self.at[f + 1])].iter().find(|o| rest.starts_with(**o)) {
                        Some(o) => (*o, o.len()),
                        None => return Err(format!("line {line}: no token begins with {:?}", rest.chars().next())),
                    }
                }
            };
            let text = name(&rest[..len]);
            let kind = if kind == "IDENT" && self.words.contains(text) { text } else { kind };
            all.push(Tok { t: kind, s: text, l: line });
            i += len;
        }
        Ok(all)
    }
}

fn blank(s: &str) -> usize {
    if s.starts_with("//") {
        return s.find('\n').unwrap_or(s.len());
    }
    // the gap is almost always ASCII blanks: scan bytes, and only where a byte could begin a
    // Unicode blank (or is the ASCII vertical tab, which `is_ascii_whitespace` leaves out)
    // fall back to the character-wise scan, which decides the same lengths
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b' ' | b'\t' | b'\n' | b'\r' | 0x0c => i += 1,
            0x0b => return s.len() - s.trim_start().len(),
            c if c < 0x80 => return i,
            _ => return s.len() - s.trim_start().len(),
        }
    }
    i
}

fn run(b: &[u8], from: usize, f: impl Fn(u8) -> bool) -> usize {
    from + b[from.min(b.len())..].iter().take_while(|c| f(**c)).count()
}

fn literal(s: &str) -> Option<(Name, usize)> {
    let b = s.as_bytes();
    match b[0] {
        b'0'..=b'9' => Some(number(b)),
        b'"' | b'\'' => {
            let one = b[0] == b'\'';
            let mut i = 1;
            while i < b.len() && b[i] != b[0] && b[i] != b'\n' {
                i += if b[i] == b'\\' { 2 } else { 1 };
                if one {
                    break;
                }
            }
            (b.get(i) == Some(&b[0]) && (i > 1 || !one)).then_some((if one { "CHAR" } else { "STRING" }, i + 1))
        }
        c if c.is_ascii_alphabetic() => Some(("IDENT", run(b, 0, |c| c.is_ascii_alphanumeric() || c == b'_'))),
        _ => None,
    }
}

fn number(b: &[u8]) -> (Name, usize) {
    let digit = |c: u8| c.is_ascii_digit() || c == b'_';
    let whole = run(b, 0, digit);
    if b.get(whole) == Some(&b'.') && b.get(whole + 1).is_some_and(u8::is_ascii_digit) {
        let mut end = run(b, whole + 1, digit);
        if b.get(end) == Some(&b'e') {
            let sign = usize::from(matches!(b.get(end + 1), Some(b'+' | b'-')));
            let to = run(b, end + 1 + sign, |c| c.is_ascii_digit());
            if to > end + 1 + sign {
                end = to;
            }
        }
        return ("FLOAT", end);
    }
    let prefixed = |f: fn(u8) -> bool| Some(run(b, 2, f)).filter(|n| *n > 2);
    let long = match b.get(..2) {
        Some(b"0x") => prefixed(|c| c.is_ascii_hexdigit() || c == b'_'),
        Some(b"0b") => prefixed(|c| matches!(c, b'0' | b'1' | b'_')),
        _ => None,
    };
    ("INT", long.unwrap_or(whole))
}
