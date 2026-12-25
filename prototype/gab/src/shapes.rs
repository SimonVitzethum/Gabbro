//! `gab shapes [LEAST] FILES`: runs of whole statements or declarations that stand in three or more places with other
//! names. A name counts as the place where the run says it first, so `a = b + a` and `x = y + x` are one shape.
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

const WORDS: &str = " as assert break const continue declare defer else ensures enum exists fail false fn for forall from if \
implement in interface invariant layout let lend loop match mut never none on out own protocol pub record requires return \
self Self size_of static take true type union uninit use uses until when while with ";

struct Tok {
    text: String,
    file: usize,
    line: usize,
    named: bool,
}

fn tokens(text: &str, file: usize, all: &mut Vec<Tok>) {
    for (n, l) in text.lines().enumerate() {
        let b: Vec<char> = l.chars().collect();
        let mut i = 0;
        while i < b.len() {
            let from = i;
            if b[i].is_whitespace() {
                i += 1;
                continue;
            }
            if b[i] == '/' && b.get(i + 1) == Some(&'/') {
                break;
            }
            if b[i] == '"' || b[i] == '\'' {
                i += 1;
                while i < b.len() && b[i] != b[from] {
                    i += 1 + (b[i] == '\\') as usize;
                }
                i = (i + 1).min(b.len());
            } else if b[i].is_alphanumeric() || b[i] == '_' {
                while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                    i += 1;
                }
            } else {
                i += 1;
            }
            let text: String = b[from..i].iter().collect();
            let first = text.chars().next().unwrap();
            let named = (first.is_alphanumeric() || "_\"'".contains(first)) && !WORDS.contains(&format!(" {text} "));
            all.push(Tok { text, file, line: n + 1, named });
        }
    }
}

pub fn run(args: &[String]) -> bool {
    let least: usize = args.first().and_then(|a| a.parse().ok()).unwrap_or(30);
    let files: Vec<&String> = args.iter().filter(|a| a.parse::<usize>().is_err()).collect();
    let mut all = vec![];
    for (i, f) in files.iter().enumerate() {
        tokens(&std::fs::read_to_string(f).expect(f), i, &mut all);
    }
    let mut found: HashMap<(u64, usize), Vec<usize>> = HashMap::new();
    for i in 0..all.len() {
        if i > 0 && all[i - 1].file == all[i].file && !matches!(&*all[i - 1].text, ";" | "{" | "}") {
            continue;
        }
        let mut names: HashMap<&str, usize> = HashMap::new();
        let (mut depth, mut h) = (0i32, std::collections::hash_map::DefaultHasher::new());
        for (n, t) in all[i..].iter().enumerate().take(400) {
            if t.file != all[i].file {
                break;
            }
            match &*t.text {
                "{" | "(" | "[" => depth += 1,
                "}" | ")" | "]" => depth -= 1,
                _ => {}
            }
            if depth < 0 {
                break;
            }
            if t.named {
                let k = names.len();
                (*names.entry(&t.text).or_insert(k)).hash(&mut h);
            } else {
                t.text.hash(&mut h);
            }
            if depth == 0 && matches!(&*t.text, ";" | "}") && n + 1 >= least {
                found.entry((h.finish(), n + 1)).or_default().push(i);
            }
        }
    }
    let mut groups: Vec<(usize, Vec<usize>)> = vec![];
    for ((_, n), at) in found {
        let mut apart: Vec<usize> = vec![];
        for i in at {
            if apart.last().is_none_or(|p| p + n <= i) {
                apart.push(i);
            }
        }
        if apart.len() >= 3 {
            groups.push((n, apart));
        }
    }
    groups.sort_by_key(|g| (std::cmp::Reverse(g.0 * (g.1.len() - 1)), g.1[0]));
    let mut covered = vec![false; all.len()];
    let mut shown = 0;
    for (n, at) in groups {
        if at.iter().filter(|&&i| !covered[i..i + n].iter().any(|x| *x)).count() < 3 {
            continue;
        }
        shown += 1;
        println!("{} places, {n} tokens", at.len());
        for i in &at {
            covered[*i..*i + n].iter_mut().for_each(|x| *x = true);
            println!("  {}:{}-{}", files[all[*i].file], all[*i].line, all[*i + n - 1].line);
        }
    }
    println!("{} tokens in {} files, {shown} shapes", all.len(), files.len());
    true
}
