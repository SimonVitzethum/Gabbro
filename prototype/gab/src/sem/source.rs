//! The pieces of program text: the blocks of the document cut at the lines that name a file, and given files.
use crate::base::doc::Doc;
use crate::base::name::{name, Name};
use crate::base::rx::rx;

#[derive(Clone)]
pub struct Src {
    pub file: Name,
    /// The line before its first one.
    pub line: usize,
    pub text: String,
    /// Whether the text is of the library: said at birth, so the text can be given back.
    pub std: bool,
    /// Whether the text has an `outside_call[`: said at birth, for the same reason.
    pub outside: bool,
}

/// The name of the document in the place of a refusal.
pub const DOCUMENT: &str = "SYNTAX";

impl Src {
    fn new(file: &str, line: usize, text: String) -> Src {
        let text = match crate::crates::current() {
            Some(p) => p.with_flags(file, text),
            None => text,
        };
        let text = one_domain(holes(&lock_kinds(&said_words(&text))));
        let std = text.starts_with("// std/") || text.starts_with("// gabbro/");
        let outside = text.contains("outside_call[");
        Src { file: name(file), line, text, std, outside }
    }
    /// The module it belongs to, and whether it continues it.
    pub fn module(&self) -> (Name, bool) {
        if let Some(n) = crate::crates::current().and_then(|p| p.name_of(self.file)) {
            return (name(&n), false);
        }
        if let Some(c) = rx(r"^// ([\w/]+)\.gab(, \w+)?").cap(&self.text) {
            return (name(&c.g(1).replace('/', ".")), c.has(2));
        }
        if self.file == DOCUMENT {
            return (name(&format!("block{}", self.line)), false);
        }
        (name(&self.file.replace(".gab", "").replace('/', ".")), false)
    }
    pub fn is_std(&self) -> bool {
        self.std
    }
}

/// The document, then the files, each with its name.
pub fn sources(d: &Doc, files: &[(String, String)]) -> Vec<Src> {
    let mut all = vec![];
    for b in d.blocks.iter().filter(|b| matches!(b.tag.as_str(), "gabbro" | "gabbro m0a" | "gabbro m0b")) {
        let text = b.text.replace("pub const address_bits: u32;", "pub const address_bits: u32 = 64;");
        cut(&text, b.line, &mut all);
    }
    for (f, text) in files {
        all.push(Src::new(f, 0, text.clone()));
    }
    // The document already carries every program file as its own block; a file
    // given on the command line must not stand twice, or its declarations are
    // counted twice (name-twice on a project declaration).
    if !files.is_empty() {
        let head = rx(r"^// [\w/]+\.gab(, continued)?$");
        let given: Vec<String> = all
            .iter()
            .filter(|s| s.file.to_string() != DOCUMENT)
            .map(|s| piece_body(head, &s.text).trim_end_matches('\n').to_string())
            .collect();
        all.retain(|s| {
            if s.file.to_string() != DOCUMENT {
                return true;
            }
            let Some((first, _)) = s.text.split_once('\n') else { return true };
            !(head.full(first).is_some() && given.iter().any(|t| t == piece_body(head, &s.text).trim_end_matches('\n')))
        });
    }
    if let Some(p) = crate::crates::current() {
        all.retain(|s| s.file != DOCUMENT || s.std || p.file_called(s.module().0).is_none());
    }
    all.push(Src::new("hidden", 0, HIDDEN.into()));
    all.push(Src::new("locks", 0, LOCKS.into()));
    let of = |t: &str, c: &str, w: &str| format!("implement Printed for {t} {{ fn printed(self: &Self) -> [1]Part from self costs 16 {{ return [.{c}(*self as {w})]; }} }}\n");
    let unsigned: String = ["u8", "u16", "u32", "u64", "usize"].iter().map(|t| of(t, "number", "u64")).collect();
    let floats = of("f64", "fraction", "f64") + &of("f32", "fraction_32", "f32");
    let signed: String = ["i8", "i16", "i32", "i64"].iter().map(|t| of(t, "signed", "i64")).collect();
    all.push(Src::new("printed", 0, PRINTED.replace("UNSIGNED", &unsigned).replace("SIGNED", &(signed + &floats))));
    all.sort_by_key(|s| !s.is_std());
    all
}

/// The pieces for compiling the given files: the given ones, the core of the language (`gabbro.*`), and the
/// library pieces the kept ones name in a `use` or a qualified `std.`/`gabbro.` name, to a fixed point.
/// Every other piece of the tree (the example programs, the fragments of the document) is dropped unread
/// by the later passes, which is what makes a build of given files cost what those files cost.
pub fn sources_emit(d: &Doc, files: &[(String, String)]) -> Vec<Src> {
    use std::collections::HashSet;
    if files.is_empty() {
        // No file given: the whole tree stands, as in `sources` (the tests of `run-tests`).
        return sources(d, files);
    }
    let mut all = sources(d, files);
    let of_crate = crate::crates::current();
    if of_crate.is_some() {
        // A crate reaches its own texts, those of its dependencies and the library, and no example.
        all.retain(|s| s.file != DOCUMENT || s.std || s.module().0.starts_with("gabbro."));
    }
    let given: HashSet<String> = files.iter().map(|(f, _)| name(f).to_string()).collect();
    // Roots a named module may stand under on disk, for the modules a kept piece names that no loaded
    // piece carries (a multi-file program outside the library, whose pieces `load_emit` never read).
    let mut roots: Vec<String> = vec![String::new(), "examples/language/".into(), "std/".into()];
    for (f, _) in files {
        if let Some(dir) = std::path::Path::new(f).parent() {
            if !dir.as_os_str().is_empty() {
                roots.push(format!("{}/", dir.to_string_lossy().trim_end_matches('/')));
                if let Some(up) = dir.parent() {
                    if !up.as_os_str().is_empty() {
                        roots.push(format!("{}/", up.to_string_lossy().trim_end_matches('/')));
                    }
                }
            }
        }
    }
    roots.dedup();
    let module = |s: &Src| s.module().0.to_string();
    // In order: a module's number stands in the digests by which the answers of an earlier run are found again.
    let mut wanted: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut tried: HashSet<String> = HashSet::new();
    let mut kept: Vec<bool> = all
        .iter()
        .map(|s| given.contains(&s.file.to_string()) || module(s).starts_with("gabbro."))
        .collect();
    loop {
        let mut grew = false;
        for (i, s) in all.iter().enumerate() {
            if !kept[i] {
                continue;
            }
            let mut names: Vec<String> = vec![];
            for c in rx(r"(?m)^(?:pub(?:\(\w+\))? )?use ([\w.,\s]+);").all(&s.text) {
                for p in c.g(1).split(',').map(str::trim).filter(|p| !p.is_empty()) {
                    names.push(crate::crates::meant(s.file, p.split(" as ").next().unwrap_or(p).trim()));
                }
            }
            for c in rx(r"\b(std|gabbro)\.(\w+)").all(&s.text) {
                names.push(format!("{}.{}", c.g(1), c.g(2)));
            }
            for p in names {
                let mut at = String::new();
                for part in p.split('.') {
                    if !at.is_empty() {
                        at.push('.');
                    }
                    at.push_str(part);
                    if wanted.insert(at.clone()) {
                        grew = true;
                    }
                }
            }
        }
        for (i, s) in all.iter().enumerate() {
            // `std.x` stands for `std.linux.x` (load::module_named), so a wanted `std.x` keeps that piece too.
            let m = module(s);
            let aliased = m.strip_prefix("std.linux.").is_some_and(|r| wanted.contains(&format!("std.{r}")));
            if !kept[i] && (wanted.contains(&m) || aliased) {
                kept[i] = true;
                grew = true;
            }
        }
        // A wanted module with no piece among the loaded ones stands in a file the document never
        // carried: read it where its name says it stands, under a root above, and keep it.
        {
            let have: HashSet<String> = all.iter().map(|s| module(s)).collect();
            let missing: Vec<String> = wanted
                .iter()
                .filter(|w| !tried.contains(*w) && !have.contains(*w) && !have.contains(&format!("std.linux.{}", w.strip_prefix("std.").unwrap_or(w))))
                .cloned()
                .collect();
            for w in missing {
                tried.insert(w.clone());
                if let Some(p) = of_crate {
                    for f in p.file_called(&w) {
                        if let Some(t) = crate::crates::read(&f).ok().filter(|_| !given.contains(&f)) {
                            all.push(Src::new(&f, 0, t));
                            kept.push(true);
                            grew = true;
                        }
                    }
                    continue;
                }
                let rel = format!("{}.gab", w.replace('.', "/"));
                let mut text: Option<String> = None;
                for root in &roots {
                    if let Ok(t) = std::fs::read_to_string(format!("{root}{rel}")) {
                        text = Some(t);
                        break;
                    }
                }
                if let Some(t) = text {
                    all.push(Src::new(&rel, 0, t));
                    kept.push(true);
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    all.into_iter().zip(kept).filter(|(_, k)| *k).map(|(s, _)| s).collect()
}



/// `"a {x} b"` is `&[.text("a "), x.part(), .text(" b")]`; the text that `print` gets is its one part.
/// Entries and pools of a module with one domain that name none belong to it.
fn one_domain(text: String) -> String {
    let names: Vec<_> = crate::base::rx::rx(r"(?m)^declare (\w+): domain\(").all(&text).iter().map(|c| c.g(1).to_string()).collect();
    let [one] = names.as_slice() else { return text };
    let mut out = String::new();
    for line in text.split_inclusive('\n') {
        let mut line = line.to_string();
        let code = line.find("//").unwrap_or(line.len());
        for (word, pool) in [(" on start", false), (" on worker", false), (" on test", false), (": workers", true)] {
            let Some(at) = line[..code.min(line.len())].find(word) else { continue };
            let end = at + word.len();
            let rest = line[end..].to_string();
            if pool && !line.starts_with("declare ") {
                continue;
            }
            if let Some(args) = rest.strip_prefix('(') {
                if !args.split(')').next().unwrap().contains("domain:") {
                    line = format!("{}(domain: {one}, {args}", &line[..end]);
                }
            } else if rest.starts_with([' ', ';', '\n']) {
                line = format!("{}(domain: {one}){rest}", &line[..end]);
            }
        }
        out += &line;
    }
    out
}
fn holes(text: &str) -> String {
    if !text.contains('"') {
        return text.to_string();
    }
    let mut out = String::new();
    // Inside a function whose result is `[N]Part`: N and the column of its closing brace.
    let mut array: Option<(usize, usize)> = None;
    let of_parts = rx(r"^( *)(pub )?fn .*-> \[(\d+)\](text\.)?Part\b.*\{\s*$");
    for line in text.split_inclusive('\n') {
        if let Some(c) = of_parts.cap(line) {
            array = Some((c.g(3).parse().expect("a number"), c.g(1).len()));
        } else if array.is_some_and(|a| line.trim_end() == format!("{}}}", " ".repeat(a.1))) {
            array = None;
        }
        let (mut rest, mut kept) = (line, String::new());
        while let Some(at) = rest.find(['"', '\'', '/']) {
            let c = rest.as_bytes()[at];
            if c == b'/' {
                let comment = rest[at..].starts_with("//");
                let to = if comment { rest.len() } else { at + 1 };
                kept += &rest[..to];
                rest = &rest[to..];
                continue;
            }
            let mut end = at + 1;
            while end < rest.len() && rest.as_bytes()[end] != c {
                end += if rest.as_bytes()[end] == b'\\' { 2 } else { 1 };
            }
            if end >= rest.len() {
                break;
            }
            kept += &rest[..at];
            let inner = &rest[at + 1..end];
            if let Some((n, _)) = array.filter(|_| c == b'"' && (kept.ends_with("return ") || kept.ends_with("=> "))) {
                let list = parts(inner, true);
                let own = plain_commas(&list);
                kept += &format!("{}{}]", &list[1..list.len() - 1], ", .text(\"\")".repeat(n.saturating_sub(own)));
                rest = &rest[end + 1..];
                continue;
            }
            let alone = kept.ends_with("print(") || kept.ends_with("print_error(") || kept.ends_with("give_up(");
            kept += &if c == b'"' && (alone || inner.contains(['{', '}'])) { parts(inner, alone) } else { rest[at..=end].to_string() };
            rest = &rest[end + 1..];
        }
        out += &kept;
        out += rest;
    }
    out
}
/// How many parts stand in a list that `parts` has made.
fn plain_commas(list: &str) -> usize {
    crate::layout::plain(list).iter().filter(|p| p.1 == ',' && p.2 == 1).count() + 1
}
fn parts(inner: &str, alone: bool) -> String {
    let (mut all, mut now, mut rest) = (vec![], String::new(), inner);
    let mut holed = false;
    while let Some(at) = rest.find(['{', '}']) {
        now += &rest[..at];
        if rest[at..].starts_with("{{") || rest[at..].starts_with("}}") {
            now += &rest[at..=at];
            rest = &rest[at + 2..];
            continue;
        }
        let Some(end) = rest[at..].find('}').filter(|e| *e > 1).map(|e| e + at) else {
            return format!("\"{inner}\"");
        };
        if !now.is_empty() {
            all.push(format!(".text(\"{now}\")"));
            now.clear();
        }
        let e = &rest[at + 1..end];
        let simple = e.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.'));
        all.push(if simple { format!("{e}.printed()[0]") } else { format!("({e}).printed()[0]") });
        holed = true;
        rest = &rest[end + 1..];
    }
    now += rest;
    if !holed && !alone {
        return format!("\"{now}\"");
    }
    if !now.is_empty() || all.is_empty() {
        all.push(format!(".text(\"{now}\")"));
    }
    format!("&[{}]", all.join(", "))
}

/// `question[Q, R](items)`: the word alone says that it is so.
fn said_words(text: &str) -> String {
    rx(r"(?m)^((?:pub )?declare \w+: question\[[^;()]*\]\((?:[^;()]*, )?)items(?=[,)])").replace(text, |c| format!("{}items: true", c.g(1)))
}

/// The checker keeps the three ways to take a lock as three types, which the language writes as one with a parameter.
fn lock_kinds(text: &str) -> String {
    let own = rx(r"fn locked\.(\w+)\(self: &locked\[T, \.(readers|thread)\]");
    let mut out = text.to_string();
    while let Some(c) = own.cap(&out) {
        let kind = if c.g(2) == "readers" { "rw_locked" } else { "spin_locked" };
        let new = format!("fn {kind}.{}(self: &Self", c.g(1));
        out = out.replacen(c.g(0), &new, 1);
    }
    for (end, kind) in [(", .readers]", "rw_locked"), (", .thread]", "spin_locked"), (", .interrupt]", "spin_locked"), (", .unmaskable]", "spin_locked")] {
        let mut from = 0;
        while let Some(at) = out[from..].find(end).map(|i| i + from) {
            from = at + 1;
            let (mut depth, mut open) = (0, None);
            for (i, c) in out[..at].char_indices().rev() {
                match c {
                    ']' => depth += 1,
                    '[' if depth == 0 => {
                        open = Some(i);
                        break;
                    }
                    '[' => depth -= 1,
                    _ => {}
                }
            }
            let Some(open) = open.filter(|o| out[..*o].ends_with("locked") && !out[..*o].ends_with("_locked")) else { continue };
            if kind == "rw_locked" {
                out.replace_range(at..at + end.len(), "]");
            }
            out.replace_range(open - 6..open, kind);
            from = at + 1;
        }
    }
    out
}

/// What a hole of a text can hold.
const PRINTED: &str = "// std/text.gab, continued
implement Printed for &[]u8 { fn printed(self: &Self) -> [1]Part from self costs 16 { return [.text(*self)]; } }
implement Printed for Part { fn printed(self: &Self) -> [1]Part from self costs 16 { return [*self]; } }
UNSIGNED SIGNED";

/// The kinds of locks behind the one of the language.
const LOCKS: &str = "// gabbro/core.gab, continued
@opaque(.unique) pub record rw_locked[T: type];
@opaque(.unique) pub record spin_locked[T: type, L: lock_use];
pub fn rw_locked.new(value: T) -> Self;
pub fn spin_locked.new(value: T) -> Self;
pub fn rw_locked.contents(self: &mut Self) -> &mut T from self;
pub fn spin_locked.contents(self: &mut Self) -> &mut T from self;
@guard pub fn spin_locked.try_lock(self: &Self) -> &mut T from self else Busy;
@guard pub fn rw_locked.write_until(self: &Self, until: deadline) -> &mut T from self else Timeout uses wait;
";

/// The conditions of freeing memory whose values are linear, for the case that all are gone.
const HIDDEN: &str = "// gabbro/hidden.gab
pub fn own.free_empty[E: type](self: own[[]optional[E], H]) \
requires forall i in 0 ..< self.len: !self[i].is_some();
";

/// The piece without its `// file.gab` head line, if it has one.
fn piece_body<'a>(head: &crate::base::rx::Rx, text: &'a str) -> &'a str {
    match text.split_once('\n') {
        Some((first, body)) if head.full(first).is_some() => body,
        _ => text,
    }
}

fn cut(text: &str, line: usize, all: &mut Vec<Src>) {
    let lines: Vec<&str> = text.split('\n').collect();
    let head = rx(r"// [\w/]+\.gab(, continued)?");
    let mut starts: Vec<usize> = (1..lines.len()).filter(|i| head.full(lines[*i]).is_some()).collect();
    starts.insert(0, 0);
    for (k, from) in starts.iter().enumerate() {
        let to = starts.get(k + 1).copied().unwrap_or(lines.len());
        let end = if k + 1 < starts.len() { "\n" } else { "" };
        all.push(Src::new(DOCUMENT, line + from, lines[*from..to].join("\n") + end));
    }
}
