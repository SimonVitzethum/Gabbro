//! How often each form of the language is used in the library and the examples: `gab forms` writes `forms.txt`, one line
//! for each word, sign, attribute, type and operation: its kind, itself, its uses and in how many files, in the library
//! and in the examples. Words are counted as tokens, an operation by its name, whatever type it belongs to.
use crate::base::{doc::Doc, rx::rx, tree::Reader};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Uses {
    std: usize,
    examples: usize,
    files: BTreeSet<String>,
}

pub fn run(d: &Doc, reader: &Reader) -> bool {
    let mut uses: BTreeMap<String, Uses> = BTreeMap::new();
    let mut count = |f: &str, n: String| {
        let u = uses.entry(n).or_default();
        *(if f.contains("std/") { &mut u.std } else { &mut u.examples }) += 1;
        u.files.insert(f.to_string());
    };
    for (f, text) in &d.files {
        let Ok(all) = reader.lexer.read(text) else {
            println!("not read: {f}");
            return false;
        };
        for (i, t) in all.iter().enumerate() {
            let before = |n: usize| i.checked_sub(n).map_or("", |k| &*all[k].t);
            let defines = before(1) == "fn" || before(1) == "." && before(3) == "fn";
            count(f, t.t.to_string());
            if t.t != t.s && !defines {
                count(f, format!("name {}", t.s));
            }
            if before(1) == "@" {
                count(f, format!("@{}", t.s));
            }
        }
    }
    let mut forms: Vec<(&str, String, String)> = vec![];
    for w in reader.grammar.words() {
        forms.push(("word", w.to_string(), w.to_string()));
    }
    for s in reader.grammar.signs() {
        forms.push(("sign", s.to_string(), s.to_string()));
    }
    let mut seen = BTreeSet::new();
    for c in rx(r"(?m)^\| `@(\w+)").all(&d.text) {
        if seen.insert(c.g(1).to_string()) {
            forms.push(("attribute", format!("@{}", c.g(1)), format!("@{}", c.g(1))));
        }
    }
    let mut operations: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for b in d.blocks.iter().filter(|b| b.text.starts_with("// gabbro/")) {
        for c in rx(r"(?m)^(?:@\w+(?:\([^)]*\))? )*pub (record|union|interface|type) (\w+)").all(&b.text) {
            if seen.insert(c.g(2).to_string()) {
                forms.push(("type", c.g(2).to_string(), format!("name {}", c.g(2))));
            }
        }
        for c in rx(r"(?m)^(?:@\w+(?:\([^)]*\))? )*pub fn (?:(\w+)\.)?(\w+)(.*?// also: ([\w, ]+))?").all(&b.text) {
            let mut names = vec![c.g(2).to_string()];
            names.extend(c.g(4).split(',').map(|x| x.trim().to_string()).filter(|x| !x.is_empty()));
            for n in names {
                operations.entry(n).or_default().insert(c.g(1).to_string());
            }
        }
    }
    let said: BTreeMap<String, String> = operations.iter().map(|(n, o)| {
        let of: Vec<&str> = o.iter().map(|x| x.as_str()).filter(|x| !x.is_empty()).collect();
        (n.clone(), if of.is_empty() { n.clone() } else { format!("{n} of {}", of.join(", ")) })
    }).collect();
    for (n, s) in said {
        forms.push(("operation", s, format!("name {n}")));
    }
    let none = Uses::default();
    let mut text = String::from("kind\tform\tstd\texamples\tfiles\n");
    let mut few: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for (kind, form, key) in &forms {
        let u = uses.get(key).unwrap_or(&none);
        let k = few.entry(kind).or_default();
        *k = (k.0 + 1, k.1 + usize::from(u.std + u.examples == 0), k.2 + usize::from(u.std + u.examples == 1));
        text += &format!("{kind}\t{form}\t{}\t{}\t{}\n", u.std, u.examples, u.files.len());
    }
    print!("{text}");
    for (k, (all, no, one)) in few {
        eprintln!("{k}: {all} forms, {no} without a use, {one} with one");
    }
    true
}
