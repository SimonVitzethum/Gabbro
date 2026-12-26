//! The line between language and library. The table `<!-- operations -->` is closed: every public operation of a module
//! of the language stands in it once, by its name or by the longest pattern `a.b*`, with an image that exists. And no
//! module of the library uses what a program cannot use.
use super::{functions, Report};
use crate::base::doc::Doc;
use crate::base::rx::rx;
use crate::sem::{is_language, is_std, Refusal, Sem};
use std::collections::BTreeSet;

struct Row {
    pattern: String,
    line: usize,
    met: usize,
}

fn rows(doc: &Doc, r: &mut Report) -> Vec<Row> {
    let Some((table, from)) = doc.marked("operations") else {
        r.refusals.push(Refusal { file: "SYNTAX", line: 0, name: "table", text: "no table of the operations".into(), site: 0 });
        return vec![];
    };
    let mut all = vec![];
    for (i, l) in table.lines().enumerate().filter(|(_, l)| l.starts_with("| `")) {
        let c: Vec<&str> = l.split(" | ").collect();
        let line = from + i;
        let image = c.last().unwrap_or(&"");
        for x in rx(r"\bX\d+\b").all(image) {
            if !doc.text.contains(&format!("\n| {} |", x.g(0))) {
                r.refusals.push(Refusal { file: "SYNTAX", line, name: "table", text: format!("no {}", x.g(0)), site: 0 });
            }
        }
        if !rx(r"\b(core|body|checker|value|X\d+)\b").is(image) {
            r.refusals.push(Refusal { file: "SYNTAX", line, name: "table", text: "a row without an image".into(), site: 0 });
        }
        for p in rx("`([^`]*)`").all(c[0]) {
            all.push(Row { pattern: p.g(1).to_string(), line, met: 0 });
        }
    }
    all
}

fn fits(pattern: &str, n: &str) -> bool {
    pattern.strip_suffix('*').map_or(pattern == n, |p| n.starts_with(p))
}

pub fn run(s: &mut Sem, doc: &Doc) -> Report {
    let mut r = Report::new("closed");
    let mut rows = rows(doc, &mut r);
    let (mut operations, mut shown, mut checked) = (0, BTreeSet::new(), BTreeSet::new());
    for i in functions(s) {
        let d = s.d(i);
        let module = s.mod_name(&d);
        if module.starts_with("std.") {
            if is_std(module) { shown.insert(module) } else { checked.insert(module) };
            for a in ["guard", "fresh", "error", "outside"].iter().filter(|a| d.has(a)) {
                r.refuse_whole(&d, "name-unknown", format!("@{a} in the library"));
            }
            continue;
        }
        if !is_language(module) || !d.public || d.implements.is_some() || module == "gabbro.hidden" {
            continue;
        }
        operations += 1;
        let place = module.strip_prefix("gabbro.").filter(|m| *m != "core").map_or(String::new(), |m| format!("{m}."));
        let owner = d.owner.map(|o| if matches!(o, "spin_locked" | "rw_locked") { "locked" } else { o });
        let full = format!("{place}{}{}", owner.map_or(String::new(), |o| format!("{o}.")), d.name);
        // The second form of an operation stands with the first.
        let best = rows.iter_mut().filter(|x| fits(&x.pattern, &full)).max_by_key(|x| x.pattern.len());
        match best {
            Some(x) => x.met += 1,
            None => r.refuse_whole(&d, "table", format!("{full} is in no row of the operations")),
        }
    }
    for x in rows.iter().filter(|x| x.met == 0) {
        let text = format!("{} is no operation, or a longer pattern has all of it", x.pattern);
        r.refusals.push(Refusal { file: "SYNTAX", line: x.line, name: "table", text, site: 0 });
    }
    r.summary = format!(
        "{operations} operations of the language in {} rows; {} modules of the library checked as programs, {} by their \
signatures",
        rows.len(),
        checked.len(),
        shown.len()
    );
    r
}
