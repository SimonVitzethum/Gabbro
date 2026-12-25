//! The refusals that a text announces itself: `// refused [name]` in the document, `// name` at the end of a line of a
//! test file. A tool that does not give an announced refusal is wrong, and so is one that gives another.
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::check::File;
use crate::pass::Report;
use crate::sem::{source::DOCUMENT, Refusal};
use std::collections::BTreeSet;

pub struct Mark {
    pub file: Name,
    pub line: usize,
    pub name: Name,
    pub text: String,
}

/// The marks of a text; `form` has the name of the refusal as its first group.
fn marks(file: &str, text: &str, form: &str) -> Vec<Mark> {
    let form = rx(form);
    let of = |(i, l): (usize, &str)| {
        let name = name(form.cap(l)?.g(1));
        Some(Mark { file: self::name(file), line: i + 1, name, text: l.trim().chars().take(90).collect() })
    };
    text.split('\n').enumerate().filter_map(of).collect()
}

pub fn of_document(text: &str) -> Vec<Mark> {
    marks(DOCUMENT, text, r"// refused \[([\w-]+)\]")
}

pub fn of_file((file, text): &File) -> Vec<Mark> {
    marks(file, text, r"// ([a-z]+(?:-[a-z]+)+)$")
}

/// How the refusals of all passes fit the marks.
pub struct Verdict<'a> {
    pub unexpected: Vec<(Name, &'a Refusal)>,
    pub missed: Vec<&'a Mark>,
}

/// How far a refusal may stand from its mark: a header or a statement has several lines.
const BEFORE: usize = 3;
const BEHIND: usize = 2;

pub fn judge<'a>(reports: &'a [Report], marks: &'a [Mark]) -> Verdict<'a> {
    let all = || reports.iter().flat_map(|r| r.refusals.iter().map(|x| (r.pass, x)));
    let exact = |m: &Mark, r: &Refusal| m.file == r.file && m.line == r.line;
    let near = |m: &Mark, r: &Refusal| m.file == r.file && r.line + BEFORE >= m.line && r.line <= m.line + BEHIND;
    let mut met = BTreeSet::new();
    for (i, m) in marks.iter().enumerate() {
        if all().any(|(_, r)| r.name == m.name && exact(m, r)) {
            met.insert(i);
        }
    }
    let direct = met.clone();
    // A mark that no refusal meets on its line takes the nearest one that belongs to no other mark.
    let taken = |r: &Refusal| direct.iter().any(|i| marks[*i].name == r.name && exact(&marks[*i], r));
    let mut moved = BTreeSet::new();
    for (i, m) in marks.iter().enumerate().filter(|(i, _)| !direct.contains(i)) {
        let mut found: Vec<&Refusal> =
            all().map(|x| x.1).filter(|r| r.name == m.name && near(m, r) && !taken(r)).collect();
        found.sort_by_key(|r| r.line.abs_diff(m.line));
        if let Some(r) = found.first() {
            met.insert(i);
            moved.insert((r.file, r.line, r.name));
        }
    }
    // One comment of the document stands for all refusals of its name around it.
    let around = |m: &Mark, r: &Refusal| m.file == DOCUMENT && m.name == r.name && near(m, r);
    // What cannot be read is no refusal that a line announces: it hides every other finding of its file.
    let marked = |r: &Refusal| r.name != "syntax" && marks.iter().any(|m| exact(m, r) || around(m, r)) || moved.contains(&(r.file, r.line, r.name));
    Verdict {
        unexpected: all().filter(|(_, r)| !marked(r)).collect(),
        missed: marks.iter().enumerate().filter(|(i, _)| !met.contains(i)).map(|(_, m)| m).collect(),
    }
}
