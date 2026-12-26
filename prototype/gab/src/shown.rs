//! `gab shown FILES`: what a user of a module reads, made from its text: the comment at its head, each `pub` declaration
//! with the comment before it and without its body, the `pub` fields of its records, and what is implemented for its types.
use crate::base::doc::read;

/// The place where the body of a header begins: the first `{` outside of brackets and texts.
fn body_at(t: &str) -> Option<usize> {
    let (mut depth, mut inside) = (0i32, false);
    let mut before = ' ';
    for (i, c) in t.char_indices() {
        match c {
            '"' if before != '\\' => inside = !inside,
            '(' | '[' if !inside => depth += 1,
            ')' | ']' if !inside => depth -= 1,
            '{' if !inside && depth == 0 => return Some(i),
            _ => {}
        }
        before = c;
    }
    None
}

/// The items of a text in the one layout: each begins at the start of a line and ends before the next.
fn items(text: &str) -> Vec<String> {
    let mut all: Vec<String> = vec![];
    let mut open = false;
    for l in text.lines() {
        let begins = !l.is_empty() && !l.starts_with([' ', '}', ')', '{']);
        let carries = open && all.last().is_some_and(|x| x.lines().last().is_some_and(|p| p.starts_with("///") || p.starts_with('@') && !p.contains(' ')));
        if begins && !carries {
            all.push(String::new());
        }
        open = true;
        if let Some(x) = all.last_mut() {
            x.push_str(l);
            x.push('\n');
        }
    }
    all.into_iter().map(|x| x.trim_end().to_string()).collect()
}

/// The declaration as its user sees it, or nothing.
fn seen(item: &str) -> Option<String> {
    let at = item.lines().take_while(|l| l.starts_with("///")).map(|l| l.len() + 1).sum::<usize>();
    let (comment, decl) = item.split_at(at.min(item.len()));
    if decl.starts_with("implement") {
        return Some(format!("{comment}{};", decl[..body_at(decl)?].trim_end()));
    }
    let words = decl.split(' ').skip_while(|w| w.starts_with('@') || w.ends_with(')') && !w.contains("pub"));
    let mut words = words.skip_while(|w| *w != "pub").skip(1);
    if !decl.lines().next()?.contains("pub ") {
        return None;
    }
    let body = body_at(decl);
    Some(match words.next()? {
        "fn" => format!("{comment}{};", decl[..body.unwrap_or(decl.len())].trim_end().trim_end_matches(';')),
        "record" if decl.contains('\n') => {
            let mut kept = String::new();
            let (mut doc, mut private) = (String::new(), 0);
            for l in decl.lines().skip(1).filter(|l| *l != "}") {
                let t = l.trim_start();
                if t.starts_with("///") {
                    doc.push_str(&format!("{l}\n"));
                    continue;
                }
                if t.starts_with("pub ") {
                    kept.push_str(&format!("{doc}{l}\n"));
                } else if l.starts_with("    ") && !l.starts_with("     ") {
                    private += 1;
                }
                doc.clear();
            }
            let rest = if private > 0 { format!("    // {private} private lines\n") } else { String::new() };
            format!("{comment}{}\n{kept}{rest}}}", decl.lines().next()?)
        }
        "record" if decl.contains('{') && !decl.contains("{ pub ") => format!("{comment}{}{{ ... }}", &decl[..body?]),
        _ => item.to_string(),
    })
}

/// The lines of clauses that name a private field of a record of the module: their reader does not know it.
fn leaks(text: &str, shown: &[String]) -> Vec<String> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut private: Vec<&str> = vec![];
    for x in items(text).iter().filter(|x| x.lines().any(|l| l.contains("pub record") && l.ends_with('{'))) {
        let at = text.find(x.as_str()).expect("an item of the text");
        for l in text[at..at + x.len()].lines().filter(|l| l.starts_with("    ") && !l.starts_with("     ")) {
            if let Some((n, _)) = l.trim_start().split_once(": ").filter(|(n, _)| n.chars().all(word)) {
                private.push(n);
            }
        }
    }
    let methods: Vec<&str> = text.split("pub fn ").skip(1).filter_map(|t| t.split(['(', '[']).next()?.rsplit('.').next()).collect();
    private.retain(|n| !methods.contains(n));
    let names = |l: &str| l.split('.').skip(1).any(|p| private.iter().any(|n| p.split(|c| !word(c)).next() == Some(*n)));
    let clause = |l: &&str| l.contains("requires ") || l.contains("ensures ") || l.contains("uses ") || l.contains("costs ");
    shown.iter().flat_map(|x| x.lines()).filter(clause).filter(|l| names(l)).map(String::from).collect()
}

pub fn run(files: &[String]) -> bool {
    for f in files {
        let text = read(f);
        let head: Vec<&str> = text.lines().take_while(|l| l.starts_with("// ")).collect();
        let shown: Vec<String> = items(&text).iter().filter_map(|x| seen(x)).collect();
        println!("{}\n\n{}\n", head.join("\n"), shown.join("\n\n"));
        let lines = shown.iter().map(|x| x.lines().count()).sum::<usize>() + head.len();
        leaks(&text, &shown).iter().for_each(|l| eprintln!("{f}: private: {}", l.trim()));
        eprintln!("{f}: {} lines, {} declarations shown in {lines} lines", text.lines().count(), shown.len());
    }
    true
}
