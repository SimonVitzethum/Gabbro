//! Every operation that the prose names (`x.f(`, `f(`, `m.f::[`) exists: in a standard module, as a declared kind, in a
//! table that defines it (`f(a:)`), or at least in some example. A single letter stands for any name.
use super::Report;
use crate::base::doc::Doc;
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::{Refusal, Sem};
use std::collections::BTreeSet;

/// Words of the language that stand like operations.
const FORMS: &str = "start spawn dispatch dispatch_indirect prepare arguments draw draw_indexed draw_indirect old \
written elements distinct ring given uniform f fn lend size at of inline align section unroll hold bank \
deterministic domain worker indirect depth_of guard_rows";
/// Names of other texts, and of functions that stand for any.
const FOREIGN: &str = "MixColumns ShiftRows SubBytes InvMixColumns InvShiftRows InvSubBytes helper Point";

fn known(s: &mut Sem) -> BTreeSet<Name> {
    let mut all: BTreeSet<Name> = FORMS.split(' ').chain(FOREIGN.split(' ')).collect();
    all.extend(s.methods.keys().map(|k| k.1));
    for i in s.all_mods().flat_map(|m| s.m(m).all()).collect::<Vec<_>>() {
        let d = s.d(i);
        all.insert(d.name);
        all.extend(d.parts.iter().map(|p| p.0));
        match d.kind {
            "record" | "layout" => all.extend(s.fields(i).iter().map(|f| f.0)),
            "union" => all.extend(s.cases(i).iter().map(|c| c.0)),
            _ => {}
        }
    }
    all
}

/// What the examples and the tables add: the names, and the calls as they are written.
fn written(doc: &Doc) -> (BTreeSet<Name>, BTreeSet<&str>) {
    let (mut names, mut calls) = (BTreeSet::new(), BTreeSet::new());
    for b in &doc.blocks {
        names.extend(rx(r"[A-Za-z_]\w*").all(&b.text).iter().map(|c| name(c.g(0))));
        calls.extend(rx(r"\w+\.\w+").all(&b.text).iter().map(|c| c.g(0)));
    }
    for l in doc.text.lines().filter(|l| l.starts_with('|')) {
        names.extend(rx(r"`\.?(\w+)\((?:\w+:[,) ]|\[|\w\))").all(l).iter().map(|c| name(c.g(1))));
    }
    (names, calls)
}

/// The programs for a beginner have no word that the entry part does not name.
fn entry(doc: &Doc, r: &mut Report) {
    let words = |marker: &str| -> std::collections::BTreeSet<String> {
        let (table, _) = doc.marked(marker).expect("the table");
        rx(r"`([^`]+)`").all(table).iter().flat_map(|c| rx(r"\w+").all(c.g(1)).iter().map(|w| w.g(0).to_string()).collect::<Vec<_>>()).collect()
    };
    // These stand for names, too.
    let joining = ["at", "to", "after", "out", "from"];
    let entry = words("entry");
    let (table, _) = doc.marked("reserved").expect("the table");
    let first = |l: &str| rx(r"`(\w+)`").all(l.split('|').nth(1).unwrap_or("")).iter().map(|c| c.g(1).to_string()).collect::<Vec<_>>();
    let all: std::collections::BTreeSet<String> = table.lines().flat_map(first).collect();
    for folder in ["start", "tools"] {
        for f in std::fs::read_dir(format!("examples/language/{folder}")).expect("the examples").flatten() {
            let text = std::fs::read_to_string(f.path()).expect("a program");
            for (i, l) in text.lines().enumerate() {
                let l = rx(r#""[^"]*""#).replace(l.split("//").next().unwrap(), |_| String::new());
                for w in rx(r"\w+").all(&l) {
                    let w = w.g(0);
                    if all.contains(w) && w.starts_with(char::is_lowercase) && !entry.contains(w) && !joining.contains(&w) {
                        let text = format!("{w} in {}:{} is not in the entry part", f.path().display(), i + 1);
                        r.refusals.push(Refusal { file: "SYNTAX", line: 0, name: "table", text, site: 0 });
                    }
                }
            }
        }
    }
}

pub fn run(s: &mut Sem, doc: &Doc) -> Report {
    let mut known = known(s);
    let (names, calls) = written(doc);
    known.extend(names);
    let mut r = Report::new("prose");
    entry(doc, &mut r);
    let in_module = |m: &str, n: &str| {
        let i = s.module_named(&format!("gabbro.{m}")).or_else(|| s.module_named(&format!("std.{m}")))?;
        // A variable may have the name of a module, so a method of any type counts.
        Some(s.m(i).d.contains_key(n) || s.methods.keys().any(|k| k.1 == n))
    };
    let mut code = false;
    for (i, l) in doc.text.lines().enumerate() {
        if l.starts_with("```") {
            code = !code;
            continue;
        }
        let quoted = if code { vec![] } else { rx(r"`([^`]+)`").all(l) };
        for c in quoted.iter().map(|c| c.g(1)) {
            let mut bad = |t: &str| {
                let text = format!("{t} in {}", c.chars().take(70).collect::<String>());
                r.refusals.push(Refusal { file: "SYNTAX", line: i + 1, name: "name-unknown", text, site: 0 });
            };
            for m in rx(r"((?:\w+\.)*)(\w+)(?:::\[[^\]]*\])?\(").all(c) {
                let (path, n) = (m.g(1), m.g(2));
                let of = path.strip_suffix('.').filter(|p| !p.contains('.'));
                let number = n.starts_with(|c: char| c.is_ascii_digit());
                let example = of.is_some_and(|m| calls.contains(format!("{m}.{n}").as_str()));
                let missing = n != "start" && !example && of.and_then(|m| in_module(m, n)) == Some(false);
                if !known.contains(n) && !number && n.len() > 1 || missing {
                    bad(m.g(0));
                }
            }
            for m in rx(r"\b(\w+)\.(\w+)\b(?![\w(:.\[])").all(c).iter().filter(|m| !["architecture", "gab"].contains(&m.g(2))) {
                if in_module(m.g(1), m.g(2)) == Some(false) {
                    bad(m.g(0));
                }
            }
        }
    }
    r.summary = format!("{} known names", known.len());
    r
}
