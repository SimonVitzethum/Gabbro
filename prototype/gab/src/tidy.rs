//! Refills the paragraphs and list items of the document whose lines are ragged or too long. Code, tables and headings
//! stay as they are.
use crate::base::doc::{read, DOCUMENT};
use crate::base::rx::rx;

const WIDTH: usize = 120;

fn is_text(l: &str) -> bool {
    !l.trim().is_empty() && rx(r"\s*(\||#|<|```)").begin(l).is_none()
}

fn indent(l: &str) -> usize {
    l.len() - l.trim_start_matches(' ').len()
}

/// The lines of one paragraph again, as full as they can be; the first keeps its indent, the others stand at `hang`.
fn filled(p: &[&str], hang: usize) -> Vec<String> {
    let mut lines = vec![];
    let mut line = " ".repeat(indent(p[0]));
    let mut empty = true;
    for w in p.iter().flat_map(|l| l.split_whitespace()) {
        if !empty && line.len() + 1 + w.len() > WIDTH {
            lines.push(std::mem::replace(&mut line, " ".repeat(hang)));
            empty = true;
        }
        if !empty {
            line.push(' ');
        }
        line.push_str(w);
        empty = false;
    }
    lines.push(line);
    lines
}

fn refilled(text: &str) -> String {
    let all: Vec<&str> = text.split('\n').collect();
    let (mut out, mut i, mut code) = (Vec::<String>::new(), 0, false);
    while i < all.len() {
        code ^= all[i].starts_with("```");
        if code || !is_text(all[i]) {
            out.push(all[i].into());
            i += 1;
            continue;
        }
        let item = rx(r"\s*(?:[-*]|\d+\.) ").begin(all[i]);
        let hang = item.map_or(indent(all[i]), |m| m.end());
        let goes_on = |l: &&&str| is_text(l) && indent(l) == hang && rx(r"\s*([-*]|\d+\.) ").begin(l).is_none();
        let n = 1 + all[i + 1..].iter().take_while(goes_on).count();
        out.extend(filled(&all[i..i + n], hang));
        i += n;
    }
    out.join("\n")
}

pub fn run() -> bool {
    let old = read(DOCUMENT);
    let new = refilled(&old);
    let changed = new.split('\n').filter(|l| !old.contains(*l)).count();
    if new != old {
        std::fs::write(DOCUMENT, new).expect("the document can be written");
    }
    println!("{changed} lines of the document are filled anew");
    true
}
