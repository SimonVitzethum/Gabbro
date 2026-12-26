//! A small backtracking matcher for the patterns that the passes search the text with.
//! It works on bytes: the texts are ASCII, which `doc` checks.
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

type Set = Box<[bool; 256]>;

enum Node {
    One(Set),
    Group(Option<usize>, Vec<Vec<Node>>),
    Rep { body: Box<Node>, min: usize, max: usize, greedy: bool },
    LineStart,
    LineEnd,
    TextStart,
    TextEnd,
    WordEdge,
    Look { ahead: bool, want: bool, alts: Vec<Vec<Node>> },
    Back(usize),
}

type Spans = Vec<Option<(usize, usize)>>;
type Next<'a> = &'a mut dyn FnMut(usize, &mut Spans) -> bool;

pub struct Rx {
    alts: Vec<Vec<Node>>,
    groups: usize,
    first: Option<Set>,
    at_line: bool,
}

/// One match: the spans of its groups, group 0 is the whole.
pub struct Cap<'t> {
    pub text: &'t str,
    spans: Spans,
}

/// The next place at or after `i` where a `char` begins or the text ends. Matches are only taken there, so
/// a span never cuts a character that a pattern matched byte by byte.
fn edge(text: &str, i: usize) -> usize {
    let mut i = i.min(text.len());
    while i < text.len() && !text.is_char_boundary(i) {
        i += 1;
    }
    i
}

impl<'t> Cap<'t> {
    /// The text of a group, empty where the group took no part.
    pub fn g(&self, i: usize) -> &'t str {
        self.spans[i].map_or("", |(a, b)| {
            let a = (0..=a.min(self.text.len())).rev().find(|&j| self.text.is_char_boundary(j)).unwrap_or(0);
            self.text[a..].get(..edge(self.text, b).saturating_sub(a)).unwrap_or("")
        })
    }
    pub fn has(&self, i: usize) -> bool {
        self.spans[i].is_some()
    }
    pub fn start(&self) -> usize {
        self.spans[0].unwrap().0
    }
    pub fn end(&self) -> usize {
        self.spans[0].unwrap().1
    }
    pub fn end_of(&self, i: usize) -> usize {
        self.spans[i].map_or(0, |s| s.1)
    }
}

fn is_word(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

struct Reader<'p> {
    p: &'p [u8],
    i: usize,
    groups: usize,
    lines: bool,
    dot_all: bool,
}

impl Reader<'_> {
    fn eat(&mut self, s: &str) -> bool {
        let hit = self.p[self.i..].starts_with(s.as_bytes());
        if hit {
            self.i += s.len();
        }
        hit
    }
    fn alts(&mut self) -> Vec<Vec<Node>> {
        let mut all = vec![vec![]];
        while self.i < self.p.len() && self.p[self.i] != b')' {
            if self.eat("|") {
                all.push(vec![]);
                continue;
            }
            let one = self.atom();
            let node = self.repeated(one);
            all.last_mut().unwrap().push(node);
        }
        all
    }
    fn class(c: u8) -> Option<Set> {
        let mut s: Set = Box::new([false; 256]);
        for b in 0..=255u8 {
            s[b as usize] = match c.to_ascii_lowercase() {
                b'w' => is_word(b),
                b'd' => b.is_ascii_digit(),
                b's' => b.is_ascii_whitespace() || b == 11,
                _ => return None,
            } != c.is_ascii_uppercase();
        }
        Some(s)
    }
    fn single(b: u8) -> Set {
        let mut s: Set = Box::new([false; 256]);
        s[b as usize] = true;
        s
    }
    fn escaped(&mut self) -> Node {
        let c = self.p[self.i];
        self.i += 1;
        match c {
            b'b' => Node::WordEdge,
            b'n' => Node::One(Self::single(b'\n')),
            b'Z' => Node::TextEnd,
            b'1'..=b'9' => Node::Back((c - b'0') as usize),
            _ => Node::One(Self::class(c).unwrap_or_else(|| Self::single(c))),
        }
    }
    fn set(&mut self) -> Node {
        let mut s: Set = Box::new([false; 256]);
        let not = self.eat("^");
        let mut first = true;
        while first || self.p[self.i] != b']' {
            first = false;
            let mut c = self.p[self.i];
            self.i += 1;
            if c == b'\\' {
                c = self.p[self.i];
                self.i += 1;
                if let Some(k) = Self::class(c) {
                    (0..256).for_each(|b| s[b] |= k[b]);
                    continue;
                }
                if c == b'n' {
                    c = b'\n';
                }
            }
            if self.p[self.i] == b'-' && self.p[self.i + 1] != b']' {
                let mut hi = self.p[self.i + 1];
                self.i += 2;
                if hi == b'\\' || hi == b'x' && false {
                    hi = self.p[self.i];
                    self.i += 1;
                }
                (c..=hi).for_each(|b| s[b as usize] = true);
            } else {
                s[c as usize] = true;
            }
        }
        self.i += 1;
        if not {
            s.iter_mut().for_each(|x| *x = !*x);
        }
        Node::One(s)
    }
    fn group(&mut self) -> Node {
        let look = [("?=", true, true), ("?!", true, false), ("?<=", false, true), ("?<!", false, false)];
        for (mark, ahead, want) in look {
            if self.eat(mark) {
                let alts = self.alts();
                self.i += 1;
                return Node::Look { ahead, want, alts };
            }
        }
        let index = if self.eat("?:") {
            None
        } else {
            self.groups += 1;
            Some(self.groups)
        };
        let alts = self.alts();
        assert!(self.eat(")"), "unclosed group");
        Node::Group(index, alts)
    }
    fn atom(&mut self) -> Node {
        let c = self.p[self.i];
        self.i += 1;
        match c {
            b'\\' => self.escaped(),
            b'[' => self.set(),
            b'(' => self.group(),
            b'^' if self.lines => Node::LineStart,
            b'^' => Node::TextStart,
            b'$' if self.lines => Node::LineEnd,
            b'$' => Node::TextEnd,
            b'.' => {
                let mut s: Set = Box::new([true; 256]);
                s[b'\n' as usize] = self.dot_all;
                Node::One(s)
            }
            _ => Node::One(Self::single(c)),
        }
    }
    fn number(&mut self) -> Option<usize> {
        let from = self.i;
        while self.p.get(self.i).map_or(false, |b| b.is_ascii_digit()) {
            self.i += 1;
        }
        std::str::from_utf8(&self.p[from..self.i]).unwrap().parse().ok()
    }
    fn repeated(&mut self, one: Node) -> Node {
        let (min, max) = match self.p.get(self.i) {
            Some(b'*') => (0, usize::MAX),
            Some(b'+') => (1, usize::MAX),
            Some(b'?') => (0, 1),
            Some(b'{') if self.p[self.i + 1].is_ascii_digit() || self.p[self.i + 1] == b',' => {
                self.i += 1;
                let min = self.number().unwrap_or(0);
                let max = if self.eat(",") { self.number().unwrap_or(usize::MAX) } else { min };
                (min, max)
            }
            _ => return one,
        };
        self.i += 1;
        let greedy = !self.eat("?");
        Node::Rep { body: Box::new(one), min, max, greedy }
    }
}

fn matches_alts(alts: &[Vec<Node>], t: &[u8], i: usize, sp: &mut Spans, next: Next) -> bool {
    alts.iter().any(|seq| matches(seq, t, i, sp, next))
}

fn matches(seq: &[Node], t: &[u8], i: usize, sp: &mut Spans, next: Next) -> bool {
    let Some((node, rest)) = seq.split_first() else {
        return next(i, sp);
    };
    let holds = match node {
        Node::One(set) => {
            return i < t.len() && set[t[i] as usize] && matches(rest, t, i + 1, sp, next);
        }
        Node::Group(index, alts) => return group(*index, alts, rest, t, i, sp, next),
        Node::Rep { body, min, max, greedy } => {
            return match &**body {
                Node::One(set) => run_of(set, (*min, *max, *greedy), rest, t, i, sp, next),
                _ => repeat(body, (*min, *max, *greedy), rest, t, i, usize::MAX, sp, next),
            }
        }
        Node::Back(k) => {
            let (a, b) = sp[*k].unwrap_or((0, 0));
            return t[i..].starts_with(&t[a..b]) && matches(rest, t, i + b - a, sp, next);
        }
        Node::Look { ahead, want, alts } => looks(*ahead, alts, t, i, sp) == *want,
        Node::LineStart => i == 0 || t[i - 1] == b'\n',
        Node::LineEnd => i == t.len() || t[i] == b'\n',
        Node::TextStart => i == 0,
        Node::TextEnd => i == t.len() || i + 1 == t.len() && t[i] == b'\n',
        Node::WordEdge => (i > 0 && is_word(t[i - 1])) != (i < t.len() && is_word(t[i])),
    };
    holds && matches(rest, t, i, sp, next)
}

fn looks(ahead: bool, alts: &[Vec<Node>], t: &[u8], i: usize, sp: &mut Spans) -> bool {
    if ahead {
        return matches_alts(alts, t, i, sp, &mut |_, _| true);
    }
    (0..=i).rev().take(16).any(|from| matches_alts(alts, t, from, sp, &mut |end, _| end == i))
}

fn group(
    index: Option<usize>, alts: &[Vec<Node>], rest: &[Node], t: &[u8], i: usize, sp: &mut Spans, next: Next,
) -> bool {
    matches_alts(alts, t, i, sp, &mut |end, sp| {
        let Some(k) = index else {
            return matches(rest, t, end, sp, next);
        };
        let before = sp[k].replace((i, end));
        let hit = matches(rest, t, end, sp, next);
        if !hit {
            sp[k] = before;
        }
        hit
    })
}

/// A repetition of a single byte: no recursion.
fn run_of(
    set: &Set, (min, max, greedy): (usize, usize, bool), rest: &[Node], t: &[u8], i: usize, sp: &mut Spans, next: Next,
) -> bool {
    let fits = |n: usize| i + n < t.len() && set[t[i + n] as usize];
    if greedy {
        let mut n = 0;
        while n < max && fits(n) {
            n += 1;
        }
        loop {
            if n < min {
                return false;
            }
            if matches(rest, t, i + n, sp, next) {
                return true;
            }
            if n == 0 {
                return false;
            }
            n -= 1;
        }
    }
    let mut n = 0;
    loop {
        if n >= min && matches(rest, t, i + n, sp, next) {
            return true;
        }
        if n >= max || !fits(n) {
            return false;
        }
        n += 1;
    }
}

#[allow(clippy::too_many_arguments)]
fn repeat(
    body: &Node, (min, max, greedy): (usize, usize, bool), rest: &[Node], t: &[u8], i: usize, last: usize,
    sp: &mut Spans, next: Next,
) -> bool {
    if !greedy && min == 0 && matches(rest, t, i, sp, next) {
        return true;
    }
    if max > 0 && i != last {
        let less = (min.saturating_sub(1), if max == usize::MAX { max } else { max - 1 }, greedy);
        let once = std::slice::from_ref(body);
        if matches(once, t, i, sp, &mut |end, sp| repeat(body, less, rest, t, end, i, sp, next)) {
            return true;
        }
    }
    greedy && min == 0 && matches(rest, t, i, sp, next)
}

/// The bytes a match can begin with, or None where that is not known.
fn first_of(alts: &[Vec<Node>]) -> Option<Set> {
    let mut all: Set = Box::new([false; 256]);
    for seq in alts {
        let mut known = false;
        for node in seq {
            let (set, end) = match node {
                Node::One(s) => (s.clone(), true),
                Node::Group(_, a) => (first_of(a)?, true),
                Node::Rep { body, min, .. } => (first_of_one(body)?, *min > 0),
                Node::WordEdge | Node::Look { .. } | Node::LineStart => continue,
                _ => return None,
            };
            (0..256).for_each(|b| all[b] |= set[b]);
            known = end;
            if end {
                break;
            }
        }
        if !known {
            return None;
        }
    }
    Some(all)
}

fn first_of_one(n: &Node) -> Option<Set> {
    match n {
        Node::One(s) => Some(s.clone()),
        Node::Group(_, a) => first_of(a),
        _ => None,
    }
}

impl Rx {
    fn new(p: &str) -> Rx {
        let mut r = Reader { p: p.as_bytes(), i: 0, groups: 0, lines: false, dot_all: false };
        for (mark, lines, dot) in [("(?ms)", true, true), ("(?m)", true, false), ("(?s)", false, true)] {
            if r.eat(mark) {
                (r.lines, r.dot_all) = (lines, dot);
            }
        }
        let alts = r.alts();
        assert!(r.i == r.p.len(), "pattern {p}");
        let at_line = alts.iter().all(|s| matches!(s.first(), Some(Node::LineStart)));
        Rx { first: first_of(&alts), groups: r.groups, alts, at_line }
    }
    fn at<'t>(&self, text: &'t str, i: usize, end: Option<usize>) -> Option<Cap<'t>> {
        let mut sp: Spans = vec![None; self.groups + 1];
        let mut to = 0;
        let hit = matches_alts(&self.alts, text.as_bytes(), i, &mut sp, &mut |e, _| {
            to = e;
            end.map_or(true, |x| x == e)
        });
        sp[0] = Some((i, to));
        hit.then(|| Cap { text, spans: sp })
    }
    pub fn find<'t>(&self, text: &'t str, from: usize) -> Option<Cap<'t>> {
        let t = text.as_bytes();
        let mut i = edge(text, from);
        while i <= t.len() {
            i = edge(text, i);
            if self.at_line && i > 0 && t[i - 1] != b'\n' {
                i += t[i..].iter().position(|b| *b == b'\n')? + 1;
                continue;
            }
            if let Some(f) = &self.first {
                if i == t.len() {
                    return None;
                }
                if !f[t[i] as usize] {
                    i += 1;
                    continue;
                }
            }
            if let Some(c) = self.at(text, i, None) {
                if text.is_char_boundary(c.end()) {
                    return Some(c);
                }
                i = edge(text, c.end());
                continue;
            }
            let next = edge(text, i + 1);
            if next == i {
                return None;
            }
            i = next;
        }
        None
    }
    /// Does the pattern occur in the text?
    pub fn is(&self, text: &str) -> bool {
        self.find(text, 0).is_some()
    }
    pub fn cap<'t>(&self, text: &'t str) -> Option<Cap<'t>> {
        self.find(text, 0)
    }
    /// A match that begins where the text begins.
    pub fn begin<'t>(&self, text: &'t str) -> Option<Cap<'t>> {
        self.at(text, 0, None).filter(|c| text.is_char_boundary(c.end()))
    }
    /// A match of the whole text.
    pub fn full<'t>(&self, text: &'t str) -> Option<Cap<'t>> {
        self.at(text, 0, Some(text.len()))
    }
    pub fn all<'t>(&self, text: &'t str) -> Vec<Cap<'t>> {
        let (mut r, mut i) = (vec![], 0);
        while let Some(c) = self.find(text, i) {
            i = if c.end() == c.start() { edge(text, c.end() + 1) } else { c.end() };
            r.push(c);
            if i > text.len() {
                break;
            }
        }
        r
    }
    pub fn replace(&self, text: &str, mut f: impl FnMut(&Cap) -> String) -> String {
        let (mut r, mut at) = (String::with_capacity(text.len()), 0);
        for c in self.all(text) {
            r.push_str(&text[at..c.start()]);
            r.push_str(&f(&c));
            at = c.end();
        }
        r.push_str(&text[at..]);
        r
    }
    pub fn split<'t>(&self, text: &'t str) -> Vec<&'t str> {
        let (mut r, mut at) = (vec![], 0);
        for c in self.all(text) {
            r.push(&text[at..c.start()]);
            at = c.end();
        }
        r.push(&text[at..]);
        r
    }
}

/// The compiled pattern; each pattern is compiled once.
pub fn rx(p: &str) -> &'static Rx {
    static ALL: OnceLock<Mutex<HashMap<String, &'static Rx>>> = OnceLock::new();
    let mut all = ALL.get_or_init(Default::default).lock().unwrap();
    if let Some(r) = all.get(p) {
        return r;
    }
    let r: &'static Rx = Box::leak(Box::new(Rx::new(p)));
    all.insert(p.to_string(), r);
    r
}

/// The text as a pattern that matches exactly it.
pub fn quote(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c.to_string() } else { format!("\\{c}") }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn patterns() {
        assert_eq!(rx(r"(\w+)\.(\w+)").cap("a ab.cd").unwrap().g(2), "cd");
        assert_eq!(rx(r"(?m)^// (.*)$").all("// a\nx\n// b").len(), 2);
        assert_eq!(rx(r"(?<![\w.])x").find(".x yx x", 0).unwrap().start(), 6);
        assert!(rx(r"(a|ab)c").full("abc").is_some() && rx(r"(a*)*b").full("aaac").is_none());
        assert_eq!(rx(r"(\w+): (\w+) from \1;").cap("self: x from self;").unwrap().g(2), "x");
        assert_eq!(rx(r"\s+").replace("a  b\n c", |_| " ".into()), "a b c");
        assert_eq!(rx(r"(?:[a-z]+,)*?b").cap("a,a,b").unwrap().g(0), "a,a,b");
        assert!(rx(r"\d{2,3}$").is("x12") && !rx(r"^\d{2,3}$").is("1234"));
        assert_eq!(rx(r"[^\n]").replace("café", |_| " ".into()), "   é");
        assert_eq!(rx(r".").all("éx").len(), 1);
        assert_eq!(rx(r"(.)(.)").cap("éx").map(|c| c.g(1)), Some("é"));
    }
}
