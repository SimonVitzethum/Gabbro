//! The one layout of headers and of lists in brackets that do not fit on a line (section 22.5). `gab layout` writes it
//! into the document, the examples and the library; the pass `text` compares.
use crate::base::doc::{read, DOCUMENT};
use crate::base::rx::rx;

/// The most columns of a line, and of a header that stands with its clauses on one line.
const WIDTH: usize = 120;
const HEAD: usize = 100;
const CLAUSES: &[&str] = &["on", "requires", "ensures", "uses", "costs", "decreases", "needs", "invariant"];
const LOOPS: &[&str] = &["on", "bounded", "decreases", "invariant"];

/// The places of the text that are in no string, with the depth of brackets before each.
pub fn plain(t: &str) -> Vec<(usize, char, i32)> {
    let (mut all, mut depth, mut quote, mut skip) = (vec![], 0, None, false);
    for (i, c) in t.char_indices() {
        if skip {
            skip = false;
        } else if let Some(q) = quote {
            if c == '\\' { skip = true } else if c == q { quote = None }
        } else {
            if matches!(c, '"' | '\'') {
                quote = Some(c);
            }
            if matches!(c, ')' | ']') {
                depth -= 1;
            }
            all.push((i, c, depth));
            if matches!(c, '(' | '[') {
                depth += 1;
            }
        }
    }
    all
}

fn depth_after(t: &str) -> i32 {
    plain(t).iter().map(|p| match p.1 { '(' | '[' => 1, ')' | ']' => -1, _ => 0 }).sum()
}

fn commented(t: &str) -> bool {
    let p = plain(t);
    p.windows(2).any(|w| w[0].1 == '/' && w[1].1 == '/' && w[1].0 == w[0].0 + 1)
}

/// Lines as one, a bracket without a blank inside.
fn joined(lines: &[&str]) -> String {
    let mut r = String::new();
    for l in lines {
        let l = l.trim();
        if !r.is_empty() && !r.ends_with(['(', '[']) && !l.starts_with([')', ']']) {
            r.push(' ');
        }
        r.push_str(l);
    }
    r
}

/// The parts between the commas that stand in no bracket.
fn elements(t: &str) -> Vec<String> {
    let (mut all, mut from) = (vec![], 0);
    for (i, c, d) in plain(t) {
        if c == ',' && d == 0 {
            all.push(t[from..i].trim().to_string());
            from = i + 1;
        }
    }
    all.push(t[from..].trim().to_string());
    all
}

/// A text that does not fit on its line goes on at `hang`. It breaks where the outermost brackets stand, there at what
/// binds least: a comma, then before `==>`, `||`, `&&`; of equal places at the last that fits.
fn filled(t: &str, indent: usize, hang: usize) -> Vec<String> {
    let mut cuts: Vec<(usize, i32, usize)> = vec![];
    for (i, c, d) in plain(t) {
        let next = &t[i + 1..];
        if c == ',' && next.starts_with(' ') {
            cuts.push((i + 1, d, 3));
        } else if let Some(k) = ["&& ", "|| ", "==> "].iter().position(|w| c == ' ' && next.starts_with(w)) {
            cuts.push((i, d, k));
        }
    }
    let (mut lines, mut from) = (vec![], 0);
    loop {
        let pad = if lines.is_empty() { indent } else { hang };
        let rest = cuts.iter().filter(|k| k.0 > from);
        let fits = rest.clone().filter(|k| pad + t[from..k.0].trim().len() <= WIDTH);
        let best = fits.max_by_key(|k| (-k.1, k.2, k.0)).or(rest.clone().next());
        let whole = pad + t[from..].trim().len() <= WIDTH;
        let to = best.filter(|_| !whole).map_or(t.len(), |k| k.0);
        lines.push(format!("{}{}", " ".repeat(pad), t[from..to].trim()));
        if to == t.len() {
            return lines;
        }
        from = to;
    }
}

/// A text with brackets: on one line if it fits, else each element of its longest list on a line of its own. A row of a
/// list `[...]` is filled instead.
fn laid(t: &str, indent: usize, row: bool) -> Vec<String> {
    let pad = " ".repeat(indent);
    if indent + t.len() <= WIDTH {
        return vec![format!("{pad}{t}")];
    }
    // The parameters of a function come first; else the longest list of parts. An index, the parameters of a type and
    // a bracket that only groups are not taken apart.
    let start = if rx(r"(@\w+(\([^)]*\))? )*(pub )?fn \w").begin(t).is_some() { t.find("fn ").unwrap_or(0) } else { 0 };
    let mut lists: Vec<(usize, usize)> = vec![];
    let mut open = 0;
    for (i, c, d) in plain(t) {
        if d == 0 && matches!(c, '(' | '[') {
            open = i;
        } else if d == 0 && matches!(c, ')' | ']') {
            let behind_name = t[..open].ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | ')' | ']'));
            if open >= start && behind_name == t[open..].starts_with('(') {
                lists.push((open, i));
            }
        }
    }
    let Some(&(a, b)) = (if start > 0 || t.starts_with("fn ") { lists.first() } else { lists.iter().max_by_key(|l| l.1 - l.0) }).filter(|_| !row) else { return filled(t, indent, indent + 4) };
    let of_rows = t[a..].starts_with('[');
    let mut lines = vec![format!("{pad}{}", &t[..=a])];
    let all = elements(&t[a + 1..b]);
    if of_rows && !t[a + 1..b].contains(['(', '[']) {
        lines.extend(filled(&t[a + 1..b], indent + 4, indent + 4));
        lines.push(format!("{pad}{}", &t[b..]));
        return lines;
    }
    let count = all.len();
    for (i, e) in all.into_iter().enumerate() {
        lines.extend(laid(&format!("{e}{}", if i + 1 < count { "," } else { "" }), indent + 4, of_rows));
    }
    lines.push(format!("{pad}{}", &t[b..]));
    lines
}

/// A header, from its first word to before `{` or `;`, and what follows on the line of that.
fn header(t: &str, end: &str, indent: usize, clauses: &[&str]) -> Vec<String> {
    let pad = " ".repeat(indent);
    let open = end.starts_with('{');
    let whole = format!("{pad}{t}{}{end}", if open { " " } else { "" });
    let body = end != "{" && open;
    let mut cuts = vec![];
    for (i, c, d) in plain(t) {
        let word = c == ' ' && d == 0 && clauses.iter().any(|w| t[i + 1..].starts_with(&format!("{w} ")));
        if word && !t[..i].ends_with([',', ':', '(']) {
            cuts.push(i);
        }
    }
    // What starts a function belongs to its first line.
    let on = cuts.first().is_some_and(|i| t[*i..].starts_with(" on "));
    if whole.len() <= if cuts.is_empty() && !body { WIDTH } else { HEAD } && cuts.len() - on as usize <= 1 {
        return vec![whole];
    }
    let next = cuts.get(1).copied().unwrap_or(t.len());
    if on && (indent + next + 2 <= WIDTH || laid(&t[..cuts[0]], indent, false).len() > 1) {
        cuts.remove(0);
    }
    let first = cuts.first().copied().unwrap_or(t.len());
    let mut lines = laid(&t[..first], indent, false);
    cuts.push(t.len());
    for w in cuts.windows(2) {
        lines.extend(filled(t[w[0]..w[1]].trim(), indent + 4, indent + 8));
    }
    if !open {
        lines.last_mut().expect("a line").push_str(end);
        return lines;
    }
    if body && end[1..].trim() == "}" {
        lines.push(format!("{pad}{{ }}"));
        return lines;
    }
    if body && end[1..].trim() == "}" {
        lines.push(format!("{pad}{{ }}"));
        return lines;
    }
    if cuts.len() == 1 { lines.last_mut().expect("a line").push_str(" {") } else { lines.push(format!("{pad}{{")) }
    if body {
        let inner = end[1..].trim().trim_end_matches('}').trim();
        if !inner.is_empty() {
            lines.push(format!("{pad}    {inner}"));
        }
        lines.push(format!("{pad}}}"));
    }
    lines
}

/// The head of a loop: what ends it stands on the first line, each invariant on a line of its own.
fn loop_head(t: &str, end: &str, indent: usize) -> Vec<String> {
    let pad = " ".repeat(indent);
    let clause = |i: usize| LOOPS.iter().any(|w| t[i + 1..].starts_with(&format!("{w} ")));
    let cuts = plain(t).into_iter().filter(|p| p.1 == ' ' && p.2 == 0 && clause(p.0)).map(|p| p.0);
    let mut cuts: Vec<usize> = cuts.skip_while(|i| !t[*i..].starts_with(" invariant ")).chain([t.len()]).collect();
    cuts.dedup();
    let whole = format!("{pad}{t} {end}");
    if cuts.len() == 1 && whole.len() <= if end == "{" { WIDTH } else { HEAD } {
        return opened(&whole).unwrap_or_else(|| vec![whole]);
    }
    let mut lines = filled(&t[..cuts[0]], indent, indent + 4);
    for w in cuts.windows(2) {
        lines.extend(filled(t[w[0]..w[1]].trim(), indent + 4, indent + 8));
    }
    if lines.len() == 1 { lines[0].push_str(" {") } else { lines.push(format!("{pad}{{")) }
    if end != "{" {
        let body = format!("{pad}{end}");
        let inner = end[1..].trim().trim_end_matches('}').trim();
        let one = || vec![String::new(), format!("{pad}    {inner}"), format!("{pad}}}")];
        lines.extend(opened(&body).unwrap_or_else(one).into_iter().skip(1));
    }
    lines
}

/// Where a header ends that begins with this line: the number of lines, its text, and what follows on the last line.
fn head_at(lines: &[&str]) -> Option<(usize, String, String)> {
    for n in 1..=lines.len().min(40) {
        if commented(lines[n - 1]) || lines[n - 1].trim().is_empty() {
            return None;
        }
        let t = joined(&lines[..n]);
        if let Some((i, _, _)) = plain(&t).into_iter().find(|p| p.2 == 0 && matches!(p.1, '{' | ';')) {
            // What stands between the braces on one line stays together; a longer body goes on below.
            let end = t[i..].to_string();
            return Some((n, t[..i].trim().to_string(), end));
        }
    }
    None
}

/// A block of several statements that stands on one line, one statement for each line; other blocks as they are.
fn opened(l: &str) -> Option<Vec<String>> {
    let indent = l.len() - l.trim_start().len();
    let t = l.trim();
    let declares = rx(r"(@\w+(\([^)]*\))? )*(pub |packed )*(record|layout|union|interface|implement|declare|const|static|type|session|fn|use)\b|\w+: ");
    if commented(l) || !t.ends_with('}') || declares.begin(t).is_some() {
        return None;
    }
    let (mut depth, mut from) = (0, 0);
    let mut ends = vec![];
    let marks = plain(t);
    for (i, c, d) in marks.iter().copied().filter(|p| p.2 == 0) {
        match c {
            '{' if depth == 0 => (depth, from, ends) = (1, i, vec![]),
            '{' => depth += 1,
            '}' => depth -= 1,
            ';' if depth == 1 && d == 0 => ends.push(i + 1),
            _ => {}
        }
        if c == '}' && depth == 1 && !t[i + 1..].trim_start().starts_with([';', ')', ',', '.', '?']) && !t[i + 1..].trim_start().starts_with("else") {
            ends.push(i + 1);
        }
    }
    ends.dedup();
    if ends.len() < 2 || !t[*ends.last().expect("a statement")..].trim().eq("}") {
        return None;
    }
    let (pad, inner) = (" ".repeat(indent), " ".repeat(indent + 4));
    let mut lines = vec![format!("{pad}{}", &t[..=from])];
    let mut at = from + 1;
    for e in ends {
        let one = format!("{inner}{}", t[at..e].trim());
        lines.extend(opened(&one).unwrap_or_else(|| laid(one.trim(), indent + 4, false)));
        at = e;
    }
    lines.push(format!("{pad}}}"));
    Some(lines)
}

pub fn laid_out(text: &str) -> String {
    let all: Vec<&str> = text.split('\n').collect();
    let (mut out, mut i) = (Vec::<String>::new(), 0);
    while i < all.len() {
        let l = all[i];
        let indent = l.len() - l.trim_start().len();
        if rx(r"\s*(@\w+(\([^)]*\))? )*(pub )?fn \w").begin(l).is_some() {
            if let Some((n, t, end)) = head_at(&all[i..]) {
                let whole_body = end == "{" || end.starts_with(';') || end.ends_with('}');
                if whole_body {
                    out.extend(header(&t, &end, indent, CLAUSES));
                    i += n;
                    continue;
                }
            }
        } else if rx(r"\s*(for|while|loop)\b").begin(l).is_some() {
            let found = head_at(&all[i..]).filter(|h| h.2 == "{" || h.2.ends_with('}'));
            if let Some((n, t, end)) = found {
                out.extend(loop_head(&t, &end, indent));
                i += n;
                continue;
            }
        } else if !commented(l) && depth_after(l) > 0 {
            let n = (1..=all.len() - i).find(|n| depth_after(&joined(&all[i..i + n])) == 0);
            let quiet = |n: &usize| all[i..i + n].iter().all(|l| !commented(l) && !l.trim().is_empty() && !l.ends_with(';') || l.ends_with(");") || l.ends_with("];") || l.ends_with(")?;"));
            if let Some(n) = n.filter(quiet) {
                out.extend(laid(&joined(&all[i..i + n]), indent, false));
                i += n;
                continue;
            }
        }
        out.extend(opened(l).unwrap_or_else(|| vec![l.into()]));
        i += 1;
    }
    out.join("\n")
}

/// The blocks of programs in the document, laid out.
pub fn of_document(text: &str) -> String {
    let mut out: Vec<String> = vec![];
    let mut code: Option<Vec<&str>> = None;
    for l in text.split('\n') {
        match &mut code {
            Some(lines) if l.starts_with("```") => {
                out.push(laid_out(&lines.join("\n")));
                out.push(l.into());
                code = None;
            }
            Some(lines) => lines.push(l),
            None => {
                out.push(l.into());
                if l.starts_with("```gabbro") && !l.contains("m0") {
                    code = Some(vec![]);
                }
            }
        }
    }
    out.join("\n")
}

/// Every file of the examples and the library.
pub fn files() -> Vec<String> {
    fn below(d: &str, all: &mut Vec<String>) {
        for f in std::fs::read_dir(d).expect("a folder").flatten() {
            let p = f.path().to_str().expect("a name").to_string();
            if f.path().is_dir() { below(&p, all) } else if p.ends_with(".gab") { all.push(p) }
        }
    }
    let mut all = vec![];
    below("examples/language", &mut all);
    below("std", &mut all);
    all.sort();
    all
}

fn anew(file: &str) -> (String, String) {
    let old = read(file);
    let new = if file == DOCUMENT { of_document(&old) } else { laid_out(&old) };
    (old, new)
}

fn all_files() -> impl Iterator<Item = String> {
    files().into_iter().chain([DOCUMENT.to_string()])
}

/// Each file with a program laid out differently, and its first line that is.
pub fn differing() -> Vec<(String, usize)> {
    let at = |f: String| {
        let (old, new) = anew(&f);
        let line = old.split('\n').zip(new.split('\n')).position(|(a, b)| a != b);
        line.map(|n| (f, n + 1))
    };
    all_files().filter_map(at).collect()
}

pub fn run() -> bool {
    let mut changed = 0;
    for f in all_files() {
        let (old, new) = anew(&f);
        if new != old {
            changed += 1;
            std::fs::write(&f, new).expect("the file can be written");
        }
    }
    println!("{changed} files are laid out anew");
    true
}

#[cfg(test)]
mod tests {
    use super::laid_out;

    #[test]
    fn each_clause_and_each_part_on_its_line() {
        let near = "fn f(a: usize) -> usize requires a > 0 ensures result < a {\n    return a - 1;\n}";
        let far = "fn f(a: usize) -> usize\n    requires a > 0\n    ensures result < a\n{\n    return a - 1;\n}";
        assert_eq!(laid_out(near), far);
        assert_eq!(laid_out(far), far);
        let short = "fn f(a: usize) -> usize requires a > 0 {\n    return a - 1;\n}";
        assert_eq!(laid_out(short), short);
    }

    #[test]
    fn several_statements_stand_on_lines_of_their_own() {
        let near = "    let x = f() else e { print(\"a; {e}\"); return 1; }";
        assert_eq!(laid_out(near), "    let x = f() else e {\n        print(\"a; {e}\");\n        return 1;\n    }");
        let head = "    while a < b bounded 9 invariant a <= b {";
        assert_eq!(laid_out(head), "    while a < b bounded 9\n        invariant a <= b\n    {");
        for same in ["record A { x: u32; y: u32; }", "    if a { b(); } else { c(); }", "    defer x.close();"] {
            assert_eq!(laid_out(same), same);
        }
    }

    #[test]
    fn the_parameters_break_before_a_type_and_no_index_does() {
        let n = "name_of_some_length".repeat(3);
        let head = format!("fn f[T: type](a: {n}, b: {n}) -> (x: T, y: T) else Failed;");
        assert_eq!(laid_out(&head), format!("fn f[T: type](\n    a: {n},\n    b: {n}\n) -> (x: T, y: T) else Failed;"));
        let index = format!("let x = {n}[a, b] + {n}[a];");
        assert!(laid_out(&index).lines().all(|l| !l.ends_with('[')));
    }
}
