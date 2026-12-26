//! The document itself: its grammars are strong LL(2), its blocks follow them, its lists of words and refusals are
//! complete, its lines are short.
use super::Report;
use crate::base::doc::Doc;
use crate::base::gram::{loose, read_rules, Alts, Grammar, Item};
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::base::tree::Reader;
use crate::sem::{Refusal, Sem};
use std::collections::{BTreeMap, BTreeSet};

type Rules = BTreeMap<Name, Alts>;
const WIDTH: usize = 120;

struct Pass<'a> {
    d: &'a Doc,
    r: Report,
}

pub fn run(s: &mut Sem, d: &Doc) -> Report {
    let mut p = Pass { d, r: Report::new("text") };
    d.problems.iter().for_each(|x| p.say(0, "excerpt-differs", x.clone()));
    let full = &s.reader;
    p.grammar("ebnf", &read_rules(&d.rules("ebnf")).unwrap_or_default(), &full.grammar);
    p.statements();
    p.stages();
    p.reserved(&full.grammar);
    p.words_used(full);
    p.catalogue();
    p.lines();
    p.layout();
    p.core_names(s);
    p.r.summary = format!("{} blocks, {}", d.blocks.len(), p.r.notes.join("; "));
    p.r
}

impl Pass<'_> {
    fn say(&mut self, line: usize, name: Name, text: String) {
        self.r.refusals.push(Refusal { file: "SYNTAX", line, name, text, site: 0 });
    }
    /// The list of the names of `core` in the first stage has every name that the core declares, and no other.
    fn core_names(&mut self, s: &Sem) {
        let text = &self.d.text;
        let Some(at) = text.find("<!-- core names -->") else { return };
        let line = text[..at].matches('\n').count() + 1;
        let listed: BTreeSet<&str> = text[at..].split("```").nth(1).unwrap_or("").split_whitespace().skip(1).collect();
        let inner = ["rw_locked", "spin_locked"];
        let have: BTreeSet<&str> = s.m(s.core).d.keys().copied().filter(|n| !inner.contains(n)).collect();
        let number = |n: &&&str| rx(r"^[iu]\d+$").is(n);
        let more: Vec<_> = have.difference(&listed).filter(|n| !number(n)).collect();
        const VALUES: &str = " bf16 bool f16 f32 f64 f8 f8_wide isize memory never unit usize ";
        let gone: Vec<_> = listed.difference(&have).filter(|n| !VALUES.contains(&format!(" {n} "))).collect();
        if !more.is_empty() || !gone.is_empty() {
            self.say(line, "excerpt-differs", format!("the names of core: missing {more:?}, too many {gone:?}"));
        }
    }
    /// Every program stands as the printer lays it out.
    fn layout(&mut self) {
        for (file, line) in crate::layout::differing() {
            self.say(line, "layout-differs", format!("{file}: line {line} is laid out differently by `gab layout`"));
        }
    }
    fn grammar(&mut self, tag: &str, rules: &Rules, g: &Grammar) {
        let (undefined, unused) = loose(rules, "file");
        undefined.iter().for_each(|n| self.say(0, "rule-undefined", format!("{tag}: {n}")));
        unused.iter().for_each(|n| self.say(0, "rule-unused", format!("{tag}: {n}")));
        g.conflicts.iter().for_each(|c| self.say(0, "grammar-conflict", format!("{tag}: {c}")));
        let (n, words, second) = (rules.len(), g.terms.len() - 2, g.second.len());
let two: BTreeSet<&str> = g.second.iter().map(|x| x.0).collect();
        let named = self.d.text.split("**Where one token is not enough.**").nth(1).and_then(|x| x.split("\n\n").next());
        for n in two.iter().filter(|n| tag == "ebnf" && !named.unwrap_or("").contains(&format!("`{n}`"))) {
            self.say(0, "grammar-conflict", format!("{tag}: {n} needs the second token and section 22.5 does not say so"));
        }
        self.r.notes.push(format!("{tag}: {n} nonterminals, {words} terminals, {second} need the second token"));
    }
    /// Blocks that show statements without a function around them.
    fn statements(&mut self) {
        let mut rules = read_rules(&self.d.rules("ebnf")).unwrap_or_default();
        rules.insert("$statements", vec![vec![Item::Many(vec![vec![Item::Rule("statement")]])]]);
        let reader = Reader::new(Grammar::new(rules, "$statements"));
        self.parse("gabbro statements", &reader);
    }
    fn parse(&mut self, tag: &str, reader: &Reader) {
        for b in self.d.blocks.iter().filter(|b| b.tag == tag) {
            if let Err(e) = reader.read(&b.text) {
                let inside = rx(r"line (\d+)").cap(&e).map_or(0, |c| c.g(1).parse().expect("a number"));
                self.say(b.line + inside, "syntax-error", format!("{tag}: {e}"));
            }
        }
    }
    /// The grammars of the first stages: the second states only what it changes of the first.
    fn stages(&mut self) {
        let mut rules = Rules::new();
        for stage in ["m0a", "m0b"] {
            let tag = format!("ebnf {stage}");
            if !self.d.blocks.iter().any(|b| b.tag == tag) {
                continue;
            }
            match read_rules(&self.d.rules(&tag)) {
                Ok(own) => rules.extend(own),
                Err(e) => return self.say(0, "syntax-error", format!("{tag}: {e}")),
            }
            let reader = Reader::new(Grammar::new(std::mem::take(&mut rules), "file"));
            self.grammar(&tag, &reader.grammar.sources, &reader.grammar);
            self.parse(&format!("gabbro {stage}"), &reader);
            rules = reader.grammar.sources;
        }
        let known = ["gabbro", "gabbro statements", "gabbro m0a", "gabbro m0b"];
        for b in self.d.blocks.iter().filter(|b| b.tag.starts_with("gabbro") && !known.contains(&b.tag.as_str())) {
            self.say(b.line, "block-unknown", b.tag.clone());
        }
    }
    /// The words that the text lists as reserved are those of the grammar.
    fn reserved(&mut self, g: &Grammar) {
        let table = self.d.marked("reserved").map_or("", |t| t.0);
        let rows = table.split('\n').filter(|l| l.starts_with("| `"));
        let listed: BTreeSet<&str> =
            rows.flat_map(|l| rx(r"`(\w+)`").all(l.split('|').nth(1).unwrap())).map(|c| c.g(1)).collect();
        let words = g.words();
        words.iter().filter(|w| !listed.contains(**w)).for_each(|w| self.say(0, "word-unlisted", w.to_string()));
        listed.iter().filter(|w| !words.contains(**w)).for_each(|w| self.say(0, "word-not-reserved", w.to_string()));
        // The first stage reserves the same words, in the text and in the tool that runs it.
        let of_stage = self.d.text.split("is one of the reserved words\n\n```text\n").nth(1).and_then(|t| t.split("```").next());
        let of_tool = crate::stage::syntax::KW;
        for list in [of_stage.unwrap_or(""), of_tool] {
            let list: BTreeSet<&str> = list.split_whitespace().collect();
            words.iter().filter(|w| !list.contains(**w)).for_each(|w| self.say(0, "word-unlisted", format!("{w} in the first stage")));
            list.iter().filter(|w| !words.contains(**w)).for_each(|w| self.say(0, "word-not-reserved", format!("{w} in the first stage")));
        }
    }
    /// The terminals that stand in no example.
    fn words_used(&mut self, r: &Reader) {
        let blocks = self.d.blocks.iter().filter(|b| b.tag.starts_with("gabbro"));
        let used: BTreeSet<Name> = blocks.filter_map(|b| r.lexer.read(&b.text).ok()).flatten().map(|t| t.t).collect();
        let unused: Vec<Name> = r.grammar.terms[2..].iter().filter(|t| !used.contains(**t)).copied().collect();
        self.r.notes.push(format!("in no example: {}", unused.join(" ")));
    }
    /// Every refusal that the text names stands once in the table, and every one of the table is named.
    fn catalogue(&mut self) {
        let Some((table, _)) = self.d.marked("refusals") else { return self.say(0, "marker-missing", "refusals".into()) };
        let rows = rx(r"(?m)^\| `([a-z0-9-]+)`").all(table);
        let mut defined: BTreeSet<&str> = BTreeSet::new();
        rows.iter().filter(|c| !defined.insert(c.g(1))).for_each(|c| self.say(0, "refusal-twice", c.g(1).into()));
        let body = self.d.text.replace(table, "");
        let used = rx(r"\[`([a-z0-9-]+)`\]").all(&body);
        let used: BTreeSet<&str> = used.iter().map(|c| c.g(1)).collect();
        used.difference(&defined).for_each(|n| self.say(0, "refusal-undefined", n.to_string()));
        defined.difference(&used).for_each(|n| self.say(0, "refusal-unused", n.to_string()));
        self.r.notes.push(format!("{} refusals", defined.len()));
    }
    fn lines(&mut self) {
        for (i, l) in self.d.text.split('\n').enumerate() {
            if l.len() > WIDTH && !l.starts_with('|') {
                self.say(i + 1, "line-long", format!("{} bytes", l.len()));
            }
            if !l.is_ascii() {
                self.say(i + 1, "line-not-ascii", l.chars().take(80).collect());
            }
        }
    }
}
