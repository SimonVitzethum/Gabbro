//! `gab grammar-table`: the grammar of the document as data of the crate `grammar` of `lean-export`.
//! `gab trees FILE...`: the trees of files as the translator writes them, to compare the two.
use crate::base::gram::{Grammar, Sym};
use crate::base::tree::{Np, Reader, X};
use crate::base::doc::Doc;
use crate::base::rx::rx;
use std::fmt::Write;

/// Nodes of these rules are left out where they have one child: it stands in their place.
const CHAINS: [&str; 34] = [
    "item", "declaration", "statement", "expr", "disjunction", "conjunction", "comparison", "quantity", "converted",
    "unary", "postfix", "primary", "literal", "type", "name_type", "path", "value_type", "generic_arg", "argument",
    "index", "source", "clause", "range_op", "times", "plus", "assign_op", "value", "choice", "other", "act", "use",
    "named", "bound", "number",
];

fn sign_name(c: char) -> &'static str {
    match c {
        '{' => "OPEN", '}' => "CLOSE", '(' => "LEFT", ')' => "RIGHT", '[' => "FROM", ']' => "TO", ';' => "END",
        ',' => "COMMA", '.' => "DOT", ':' => "COLON", '@' => "AT", '_' => "ANY", '-' => "MINUS", '>' => "MORE",
        '=' => "IS", '<' => "LESS", '+' => "PLUS", '*' => "STAR", '/' => "SLASH", '%' => "PERCENT", '&' => "AND",
        '|' => "BAR", '^' => "HAT", '!' => "NOT", '~' => "TILDE", '?' => "ASK", _ => panic!("a sign without a name"),
    }
}

/// The name of a terminal among the constants.
fn term_name(t: &str) -> String {
    match t {
        "$" => "LAST".into(),
        _ if t.starts_with(|c: char| c.is_ascii_uppercase()) => format!("A_{t}"),
        _ if t.starts_with(|c: char| c.is_ascii_lowercase()) => format!("WORD_{}", t.to_uppercase()),
        _ => format!("SIGN_{}", t.chars().map(sign_name).collect::<Vec<_>>().join("_")),
    }
}

fn numbers(o: &mut String, name: &str, what: &str, ty: &str, xs: &[u32]) {
    write!(o, "\n/// {what}\nconst {name}: [{}]{ty} = [", xs.len()).unwrap();
    for (i, x) in xs.iter().enumerate() {
        o.push_str(if i == 0 { "\n    " } else if i % 24 == 0 { ",\n    " } else { ", " });
        write!(o, "{x}").unwrap();
    }
    o.push_str("\n];\n");
}

/// `(a * first + b * second + c * third) % size` is another number for each of the texts.
fn spread(keys: &[[u32; 3]], size: u32) -> [u32; 3] {
    let mut all: Vec<_> = keys.iter().collect();
    all.sort();
    all.windows(2).for_each(|p| assert!(p[0] != p[1], "the same key twice: {:?}", p[0]));
    for a in 1..200 {
        for b in 1..200 {
            for c in [1u32, 3, 7, 13, 29, 31, 37, 61, 101, 113] {
                let mut seen = vec![false; size as usize];
                if keys.iter().all(|k| !std::mem::replace(&mut seen[((a * k[0] + b * k[1] + c * k[2]) % size) as usize], true)) {
                    return [a, b, c];
                }
            }
        }
    }
    panic!("no numbers spread the words")
}

fn tables(g: &Grammar) -> String {
    let (w, n) = (g.terms.len(), g.rules.len());
    let mut o = String::from(
        "// The grammar of Gabbro as data, written by `gab grammar-table` from the EBNF of dokumente/SYNTAX.md. Do not edit.\n\n",
    );
    for (i, t) in g.terms.iter().enumerate().skip(1) {
        writeln!(o, "/// `{t}`\npub const {}: u32 = {i};", term_name(t)).unwrap();
    }
    writeln!(o, "/// So many kinds of tokens there are; a rule `r` stands in a tree as `TERMS + r`.\npub const TERMS: usize = {w};").unwrap();
    writeln!(o, "pub const RULES: usize = {n};").unwrap();
    writeln!(o, "pub const SIDES: usize = {};", g.rules.iter().map(|r| r.alts.len()).sum::<usize>()).unwrap();
    writeln!(o, "pub const START: u32 = {};", w + g.start as usize).unwrap();
    for (i, r) in g.rules.iter().enumerate().filter(|(_, r)| !r.helper) {
        let name = r.name.to_uppercase();
        writeln!(o, "pub const {}: u32 = {};", format!("RULE_{name}"), w + i).unwrap();
    }
    let any = (0..n).find(|r| g.is_name(*r as u16)).expect("a rule for names");
    writeln!(o, "/// A name, or a word that joins two parts.\npub const A_NAME: u32 = {};", w + any).unwrap();
    // The alternatives: their symbols one behind the other.
    let (mut symbols, mut starts, mut first) = (vec![], vec![0u32], vec![0u32]);
    for r in &g.rules {
        for a in &r.alts {
            symbols.extend(a.iter().map(|s| match s { Sym::T(t) => *t as u32, Sym::N(m) => w as u32 + *m as u32 }));
            starts.push(symbols.len() as u32);
        }
        first.push(starts.len() as u32 - 1);
    }
    let mut choice = vec![255u32; n * w];
    let mut second: Vec<u32> = vec![];
    for r in 0..n {
        for a in 1..w {
            let row: Vec<Option<usize>> = (0..w).map(|b| g.choose(r as u16, a as u16, b as u16)).collect();
            let mut ks: Vec<usize> = row.iter().flatten().copied().collect();
            ks.sort();
            ks.dedup();
            choice[r * w + a] = match ks.len() {
                0 => 255,
                1 => ks[0] as u32,
                _ => {
                    let at = (0..second.len() / w).find(|k| (0..w).all(|b| second[k * w + b] == row[b].map_or(255, |x| x as u32)));
                    200 + at.unwrap_or_else(|| {
                        second.extend(row.iter().map(|x| x.map_or(255, |x| x as u32)));
                        second.len() / w - 1
                    }) as u32
                }
            };
        }
    }
    assert!(second.len() / w <= 55 && g.rules.iter().all(|r| r.alts.len() < 200));
    let kinds: Vec<u32> = g.rules.iter().map(|r| if r.helper { 0 } else if CHAINS.contains(&r.name) || r.name == "#name" { 1 } else { 2 }).collect();
    numbers(&mut o, "SYMBOLS", "The right sides one behind the other: tokens, and rules from `TERMS` on.", "u16", &symbols);
    numbers(&mut o, "STARTS", "Right side `k` is `SYMBOLS[STARTS[k] ..< STARTS[k + 1]]`.", "u16", &starts);
    numbers(&mut o, "FIRST", "The right sides of rule `r` are `FIRST[r] ..< FIRST[r + 1]`.", "u16", &first);
    numbers(&mut o, "KIND", "0: its children belong to the node around it. 1: no node where it has one child. 2: a node.", "u8", &kinds);
    numbers(&mut o, "CHOICE", "At `r * TERMS + a` which right side rule `r` takes when token `a` is next; 200 + k: row `k` of `SECOND` says it; 255: none.", "u8", &choice);
    numbers(&mut o, "SECOND", "At `k * TERMS + b` the same for the token after the next one.", "u8", &second);
    let words: Vec<&str> = g.words().into_iter().collect();
    let key = |t: &str| { let b = t.as_bytes(); [b[0] as u32, b[b.len() - 1] as u32, b[1] as u32 + 128 * b.len() as u32] };
    let signs = g.signs();
    let code = |t: &str| { let b = t.as_bytes(); let x = |i: usize| b.get(i).map_or(0, |c| *c as u32); [x(0), x(1), x(2) + 128 * x(3)] };
    for (what, list, keys) in [("WORD", &words, words.iter().map(|t| key(t)).collect::<Vec<_>>()), ("SIGN", &signs, signs.iter().map(|t| code(t)).collect())] {
        let [a, b, c] = spread(&keys, 1024);
        writeln!(o, "\nconst {what}_A: u32 = {a};\nconst {what}_B: u32 = {b};\nconst {what}_C: u32 = {c};").unwrap();
        let mut at = [0u32; 1024];
        for (t, k) in list.iter().zip(&keys) {
            at[((a * k[0] + b * k[1] + c * k[2]) % 1024) as usize] = g.term(t).unwrap() as u32;
        }
        numbers(&mut o, &format!("{what}_OF"), "The token whose text leads here, or 0.", "u8", &at);
    }
    let (mut text, mut text_at) = (String::new(), vec![0u32]);
    for t in g.terms.iter().copied().chain(g.rules.iter().map(|r| r.name)) {
        text.push_str(t);
        text_at.push(text.len() as u32);
    }
    numbers(&mut o, "TEXT_AT", "The text of token `t`, or the name of rule `t - TERMS`, is `TEXT[TEXT_AT[t] ..< TEXT_AT[t + 1]]`.", "u16", &text_at);
    writeln!(o, "\nconst TEXT: &[]u8 = \"{}\";", text.replace('{', "{{").replace('}', "}}")).unwrap();
    o.push('\n');
    o.push_str(ASKED);
    println!("{} tokens, {} rules, {} right sides, {} symbols, {} rows of second tokens", w, n, starts.len() - 1, symbols.len(), second.len() / w);
    o
}

/// What the other crates ask of the data.
const ASKED: &str = r#"/// The text of a token, or the name of a rule.
pub fn text_of(row: u32) -> &[]u8 {
    if row as usize >= TERMS + RULES { return "?"; }
    let a = TEXT_AT[row] as usize;
    let b = TEXT_AT[row + 1] as usize;
    if a > b || b > TEXT.len { return "?"; }
    return &TEXT[a ..< b];
}

/// The word whose first, last and second letter these are, `c` with 128 times its length; or 0, or another word.
@inline pub fn word_of(a: u32, b: u32, c: u32) -> u32 requires a < 256 && b < 256 && c < 4096 {
    return WORD_OF[(WORD_A * a + WORD_B * b + WORD_C * c) % 1024] as u32;
}

/// The sign with these letters, `c` with 128 times the fourth; or 0, or another sign.
@inline pub fn sign_of(a: u32, b: u32, c: u32) -> u32 requires a < 256 && b < 256 && c < 1 << 16 {
    return SIGN_OF[(SIGN_A * a + SIGN_B * b + SIGN_C * c) % 1024] as u32;
}

/// Whether rule `r` is a node of its own: see `KIND`.
@inline pub fn node_kind(r: usize) -> u32 requires r < RULES { return KIND[r] as u32; }

/// Which right side rule `r` takes when the tokens `a` and `b` are next: `SIDES` where none does.
@inline pub fn side(r: usize, a: u32, b: u32) -> usize requires r < RULES ensures result <= SIDES
{
    if a as usize >= TERMS || b as usize >= TERMS { return SIDES; }
    let mut k = CHOICE[r * TERMS + a as usize] as usize;
    if k >= 200 && k < 255 {
        let at = (k - 200) * TERMS + b as usize;
        if at >= SECOND.len { return SIDES; }
        k = SECOND[at] as usize;
    }
    let at = FIRST[r] as usize + k;
    if k == 255 || at >= SIDES { return SIDES; }
    return at;
}

/// The symbols of right side `k`.
@inline pub fn right_side(k: usize) -> &[]u16 requires k < SIDES {
    let a = STARTS[k] as usize;
    let b = STARTS[k + 1] as usize;
    if a > b || b > SYMBOLS.len { return &SYMBOLS[0 ..< 0]; }
    return &SYMBOLS[a ..< b];
}
"#;

/// The lines of a tree, and how many words the translator needs for it.
fn show(o: &mut Vec<String>, x: &X) -> usize {
    match x {
        X::T(t) => {
            o.push(t.s.to_string());
            3
        }
        X::N(n) => tree(o, n),
    }
}

fn tree(o: &mut Vec<String>, n: &Np) -> usize {
    if n.c.len() == 1 && !n.mutable && CHAINS.contains(&n.n) {
        return show(o, &n.c[0]);
    }
    let here = o.len();
    o.push(String::new());
    let mut size = 0;
    if n.mutable {
        o.push("mut".into());
        size += 3;
    }
    size += n.c.iter().map(|x| show(o, x)).sum::<usize>();
    o[here] = format!("({} {size}", n.n);
    size + 3
}

pub fn run(d: &Doc, reader: &Reader, args: &[String]) -> bool {
    if args[0] == "grammar-table" {
        std::fs::write(&args[1], tables(&reader.grammar)).expect("written");
        return true;
    }
    if args[0] == "language-text" {
        let mut all: std::collections::BTreeMap<String, String> = Default::default();
        let start = rx(r"^// (gabbro/\w+|std/text)\.gab[^\n]*\n");
        for b in d.blocks.iter().filter(|b| matches!(b.tag.as_str(), "gabbro" | "gabbro m0a" | "gabbro m0b")) {
            let mut cut: Vec<usize> = rx(r"(?m)^// (?:std|gabbro)/[\w/]+\.gab").all(&b.text).iter().map(|c| c.start()).collect();
            cut.push(b.text.len());
            for w in cut.windows(2) {
                let t = &b.text[w[0]..w[1]];
                if let Some(c) = start.cap(t) {
                    all.entry(c.g(1).to_string()).or_default().push_str(&format!("{}\n", &t[c.g(0).len()..]));
                }
            }
        }
        for (m, t) in all {
            std::fs::write(format!("{}/{m}.gab", args[1]), format!("// `{m}`, written by `gab language-text` from dokumente/SYNTAX.md.\n\n{t}")).expect("written");
        }
        return true;
    }
    let mut good = true;
    for f in &args[1..] {
        match reader.read(&std::fs::read_to_string(f).expect("a file")) {
            Ok(t) => { let mut o = vec![]; tree(&mut o, &t); println!("{}", o.join("\n")); }
            Err(e) => { good = false; println!("{f}: {e}"); }
        }
    }
    good
}
