//! The text that all passes read: SYNTAX.md, then every file of std and examples/language as a block of its own.
//! An excerpt must stand in its file, a listed signature too.
use super::rx::{quote, rx, Cap};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const DOCUMENT: &str = "dokumente/SYNTAX.md";
const PROGRAMS: &str = "examples/language/";
/// The library: its modules begin with the name of this folder.
const LIBRARY: &str = "std";

pub struct Block {
    pub tag: String,
    pub text: String,
    pub line: usize,
}

pub struct Doc {
    pub text: String,
    pub files: BTreeMap<String, String>,
    pub blocks: Vec<Block>,
    pub problems: Vec<String>,
}

pub fn read(p: impl AsRef<Path>) -> String {
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.as_ref().display()))
}

fn programs(dir: &Path, all: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            programs(&p, all);
        } else if p.extension().is_some_and(|x| x == "gab") {
            all.push(p);
        }
    }
}

fn uncommented(l: &str) -> String {
    rx(r"\s*//.*").replace(l, |_| String::new()).trim().to_string()
}

fn one_line(s: &str) -> String {
    let s = rx(r"(?m)(^|\s)//.*$").replace(s, |c| c.g(1).to_string());
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

impl Doc {
    pub fn load() -> Doc {
        let mut paths = vec![];
        programs(Path::new(PROGRAMS), &mut paths);
        programs(Path::new(LIBRARY), &mut paths);
        let files = paths.iter().map(|p| (p.to_str().unwrap().trim_start_matches(PROGRAMS).to_string(), read(p))).collect();
        let mut d = Doc { text: read(DOCUMENT), files, blocks: vec![], problems: vec![] };
        d.with_programs();
        d.find_blocks();
        d
    }

    /// The document for compiling given files (`emit`, `build`, `run`): only the library files are read and
    /// appended, and the excerpts of the document are not rewritten. Those commands take their pieces through
    /// `source::sources_emit`, which drops every piece that is neither library nor given nor used, so the
    /// example programs of the tree are never parsed for them. The text pass never runs on this document.
    pub fn load_emit() -> Doc {
        let mut paths = vec![];
        programs(Path::new(LIBRARY), &mut paths);
        let files = paths.iter().map(|p| (p.to_str().unwrap().to_string(), read(p))).collect();
        let mut d = Doc { text: read(DOCUMENT), files, blocks: vec![], problems: vec![] };
        for (f, t) in &d.files {
            d.text += &format!("\n```gabbro\n// {f}\n{t}```\n");
        }
        d.find_blocks();
        // As `with_programs` does for the whole tree: a signatures or excerpt block is no program text.
        d.blocks.retain(|b| {
            let first = b.text.lines().next().unwrap_or("");
            !(first.ends_with(", signatures") || first.ends_with(", excerpt"))
        });
        d
    }
    fn with_programs(&mut self) {
        let excerpt = rx(r"(?ms)^```gabbro\n// ([\w/]+\.gab), (?:excerpt|whole)\n(.*?)^```\n");
        let text = std::mem::take(&mut self.text);
        let text = excerpt.replace(&text, |c| self.excerpt(c));
        let listed = rx(r"(?ms)^```gabbro\n// [\w/]+\.gab, signatures\n.*?^```\n");
        self.text = listed.replace(&text, |c| self.signatures(c));
        if !self.text.ends_with('\n') {
            self.text.push('\n');
        }
        for (f, t) in &self.files {
            self.text += &format!("\n```gabbro\n// {f}\n{t}```\n");
        }
    }
    fn excerpt(&mut self, c: &Cap) -> String {
        let Some(t) = self.files.get(c.g(1)) else {
            self.problems.push(format!("PROBLEM excerpt of no file {}", c.g(1)));
            return c.g(0).to_string();
        };
        let have: Vec<String> = t.split('\n').map(|l| uncommented(l.trim())).collect();
        let mut i = 0;
        for l in c.g(2).split('\n').map(uncommented).filter(|l| !l.is_empty() && l != "...") {
            match (i..have.len()).find(|k| have[*k] == l) {
                Some(k) => i = k + 1,
                None => self.problems.push(format!("PROBLEM line not in {} : {l}", c.g(1))),
            }
        }
        c.g(0).replacen("```gabbro", "```text", 1)
    }
    fn signatures(&mut self, c: &Cap) -> String {
        let whole = c.g(0);
        let inner = &whole[whole.find('\n').unwrap() + 1..whole.len() - 4];
        for part in rx(r"(?m)^(?=// [\w/]+\.gab, signatures$)").split(inner) {
            if let Some((head, body)) = part.split_once('\n').filter(|_| !part.trim().is_empty()) {
                let file = rx(r"^// ([\w/]+\.gab)").cap(head).unwrap().g(1).to_string();
                match self.files.get(&file) {
                    None => self.problems.push(format!("PROBLEM signatures of no file {file}")),
                    Some(f) => {
                        let have = one_line(f) + " ";
                        self.listed_in(&file, &have, body);
                    }
                }
            }
        }
        whole.replacen("```gabbro", "```text", 1)
    }
    fn listed_in(&mut self, file: &str, have: &str, body: &str) {
        let body = rx(r"(?m)^\s*///.*\n").replace(body, |_| String::new());
        for item in rx(r"(?m)^(?=pub )").split(&body) {
            let mut wanted = one_line(item);
            if wanted.is_empty() {
                continue;
            }
            if wanted.starts_with("pub interface") {
                // Its head and each of its functions stand in the file, the functions there with their bodies.
                let (head, parts) = wanted.split_once('{').unwrap_or((&wanted, ""));
                self.stands(file, have, head.trim_end());
                for f in parts.trim_end_matches([' ', '}']).split(';').map(|f| f.trim()) {
                    let f = f.split_once("fn ").map_or(String::new(), |f| format!("fn {}", f.1));
                    if !f.is_empty() && !have.contains(&format!("{f};")) {
                        self.stands(file, have, &f);
                    }
                }
                continue;
            }
            if !["pub union", "pub const", "pub record"].iter().any(|p| wanted.starts_with(p)) {
                wanted = wanted.trim_end_matches(';').to_string();
            }
            for w in with_others(&wanted, item) {
                self.stands(file, have, &w);
            }
        }
    }
    fn stands(&mut self, file: &str, have: &str, w: &str) {
        let Some(at) = have.find(w) else {
            self.problems.push(format!("PROBLEM signature not in {file} : {w}"));
            return;
        };
        let rest = have[at + w.len()..].trim_start();
        if w.contains("fn ") && rx(r"^(?:uses|\{|costs)").cap(rest).is_none() {
            let more: String = rest.chars().take(40).collect();
            self.problems.push(format!("PROBLEM signature goes on in {file} : {w} ... {more}"));
        }
    }
    fn find_blocks(&mut self) {
        let text = &self.text;
        let mut line = Lines::new(text);
        for c in rx(r"(?ms)^```([^\n]*)\n(.*?)^```[ \t]*$").all(text) {
            let line = line.at(c.start());
            self.blocks.push(Block { tag: c.g(1).trim().to_string(), text: c.g(2).to_string(), line });
        }
        let made = [tables(text), kinds(text), types(text)].concat();
        self.blocks.extend(made.into_iter().map(|(text, line)| Block { tag: "gabbro".into(), text, line }));
        let others: Vec<Block> = self.blocks.iter().flat_map(others_of).collect();
        self.blocks.extend(others);
    }
    /// All blocks with this tag as one text.
    pub fn rules(&self, tag: &str) -> String {
        let all: Vec<&str> = self.blocks.iter().filter(|b| b.tag == tag).map(|b| b.text.as_str()).collect();
        all.join("\n")
    }
    /// The part of the text between a marker and the end of its table, with the line it begins in.
    pub fn marked(&self, marker: &str) -> Option<(&str, usize)> {
        marked(&self.text, marker)
    }
}

/// The signature itself and the ones a line `// also: ...` names beside it.
fn with_others(wanted: &str, item: &str) -> Vec<String> {
    let mut all = vec![wanted.to_string()];
    let Some(name) = rx(r"fn ([\w.]+)").cap(wanted) else {
        return all;
    };
    let owner = |n: &str| n.split('.').next().unwrap().to_string();
    for c in rx(r"// also: (.*)").all(item) {
        for a in c.g(1).split(',').map(str::trim) {
            let mut w = wanted.replace(&format!("fn {}(", name.g(1)), &format!("fn {a}("));
            if a.contains('.') {
                let (old, new) = (owner(name.g(1)), owner(a));
                w = w.replace(&format!("{old})"), &format!("{new})"));
                w = w.replace(&format!("-> {old} "), &format!("-> {new} "));
            }
            all.push(w);
        }
    }
    all
}

/// Counts lines while the position only grows.
struct Lines<'t> {
    text: &'t str,
    at: usize,
    line: usize,
}

impl<'t> Lines<'t> {
    fn new(text: &'t str) -> Self {
        Lines { text, at: 0, line: 1 }
    }
    fn at(&mut self, to: usize) -> usize {
        self.line += self.text[self.at..to].matches('\n').count();
        self.at = to;
        self.line
    }
}

fn marked<'t>(text: &'t str, marker: &str) -> Option<(&'t str, usize)> {
    let open = format!("<!-- {marker} -->");
    let a = text.find(&open)?;
    let from = a + open.len();
    let to = from + text[from..].find("<!-- end -->")?;
    Some((&text[from..to], text[..a].matches('\n').count() + 1))
}

/// The cells of a line of a table; `\|` is no border.
fn cells(l: &str) -> Vec<String> {
    let parts = rx(r"(?<!\\)\|").split(l);
    let n = parts.len().max(2);
    parts[1.min(parts.len())..(n - 1).min(parts.len())].iter().map(|x| x.replace("\\|", "|").trim().to_string()).collect()
}

fn ticked(s: &str) -> Vec<String> {
    rx("`([^`]*)`").all(s).iter().map(|c| c.g(1).to_string()).collect()
}

type Made = (String, usize);

/// The tables of signatures: `<!-- signatures std.bits | T: integer, N: usize | w -->`.
fn tables(text: &str) -> Vec<Made> {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut made = vec![];
    for (i, l) in lines.iter().enumerate() {
        let Some(m) = rx(r"^<!-- signatures (\S+) \| ([^|]*?) ?(\| .*)?-->").cap(l) else { continue };
        for (j, row) in lines.iter().enumerate().skip(i + 1).take_while(|(_, r)| r.starts_with('|')) {
            let c = cells(row);
            if c.first().is_some_and(|x| x.starts_with('`')) {
                let module = m.g(1).replace('.', "/");
                for t in row_signatures(&c, m.g(2), m.g(3).contains("error")) {
                    made.push((format!("// {module}.gab, continued\n{t};\n"), j - 1));
                }
            }
        }
    }
    made
}

/// The declarations of one row: every name of its first cell with the last signature that stands before it.
fn row_signatures(c: &[String], params: &str, errors: bool) -> Vec<String> {
    let mut names: Vec<(String, String)> = vec![];
    let mut last = String::new();
    for z in ticked(&c[0]) {
        if z.contains('(') {
            last = z.clone();
        }
        let n = z.split(['(', '[']).next().unwrap().to_string();
        names.push((n, last.clone()));
    }
    names.iter().map(|(n, s)| row_signature(n, s, c, params, errors)).collect()
}

fn row_signature(n: &str, s: &str, c: &[String], params: &str, errors: bool) -> String {
    let (head, rest) = s.split_once('(').unwrap();
    let own = rx(r"\[(.*)\]").cap(head).map(|m| m.g(1).to_string());
    let base = head.split('[').next().unwrap();
    let without = s.replacen(base, "", 1);
    let used = |x: &&str| {
        let p = quote(x.split(':').next().unwrap());
        !x.is_empty()
            && !own.as_ref().is_some_and(|o| rx(&format!(r"\b{p}:")).is(o))
            && rx(&format!(r"\b{p}\b")).is(&without)
    };
    let gens: Vec<String> =
        own.iter().cloned().chain(params.split(", ").filter(used).map(str::to_string)).collect();
    let gens = if gens.is_empty() { String::new() } else { format!("[{}]", gens.join(", ")) };
    let last = c.last().unwrap();
    let steps = rx(r"[-\w\s*+()./,:]+").full(last).is_some() && last != "-" && last != "8";
    let costs = if steps { format!(" costs {last}") } else { String::new() };
    let mut attribute = String::new();
    if errors {
        let domain = if c[2] != "-" { format!(", domain: {}", c[2]) } else { String::new() };
        attribute = format!("@error({}: BITS{domain}) ", c[1]);
    }
    let t = format!("{attribute}pub fn {n}{gens}({rest}{costs}");
    rx(r"\bw\b").replace(&t, |_| "(8 * size_of::[T]())".into())
}

const PLATFORM: &str = "like?: folder, clock?: timer_source, variable_time?: capabilities, \
architecture?: architecture, page_sizes?: sizes, translation_levels?: u8, processors?: u32, \
processor_ids?: sizes, boot?: boot_way, start_processors?: processor_start, memory?: areas, system?: folder, \
reserved?: areas, interrupt_controller?: controller, timer?: timer_source, disturbance?: disturbance, \
idle_states?: idle_states, calls?: host_numbers, values?: host_numbers, ignored_signals?: sizes, \
stop_signals?: sizes, library?: library_roles, buses?: buses, has: capabilities";

/// The table of the kinds of `declare`.
fn kinds(text: &str) -> Vec<Made> {
    let Some((table, from)) = marked(text, "kinds") else { return vec![] };
    let mut made = vec![];
    for (i, l) in table.split('\n').enumerate() {
        let c = cells(l);
        if c.len() < 3 || !c[0].starts_with('`') {
            continue;
        }
        let arguments = match &c[0] {
            x if x.starts_with("`platform") => PLATFORM,
            x if x.starts_with("`driver") => "implementation?: I",
            _ => c[1].trim_matches('`'),
        };
        // An argument that is only a word is there or not.
        let said = rx(r"(^|, )(\w+\?)(?=,|$)").replace(arguments, |m| format!("{}{}: bool", m.g(1), m.g(2)));
        let fields: String = rx(r", (?=\w+\??: )")
            .split(&said)
            .iter()
            .map(|x| rx(r"^(\w+)\?: (.*)$").replace(x, |m| format!("{}: optional[{}]", m.g(1), m.g(2))) + ";")
            .collect::<Vec<_>>()
            .join(" ");
        let head = c[0].trim_matches('`');
        made.push((format!("// gabbro/core.gab, continued\n@kind pub record {head} {{ {fields} }}\n"), from + i));
    }
    made
}

/// The matrix of the opaque types.
fn types(text: &str) -> Vec<Made> {
    let Some((table, from)) = marked(text, "types") else { return vec![] };
    let mut made = vec![];
    for (i, l) in table.split('\n').enumerate() {
        let c = cells(l);
        if c.len() < 6 || !l.contains('`') {
            continue;
        }
        for (kind, cell) in ["linear", "unique", "plain", "borrow"].iter().zip(&c[2..]) {
            for x in ticked(cell) {
                let head = x.split('[').next().unwrap();
                let (module, own) = head.split_once('.').unwrap_or(("core", head));
                let t = &x[head.len() - own.len()..];
                made.push((
                    format!("// gabbro/{module}.gab, continued\n@opaque(.{kind}) pub record {t};\n"),
                    from + i,
                ));
            }
        }
    }
    made
}

/// The functions that a line `// also: a, b` or `// also for &mut: a, b` adds.
fn others_of(b: &Block) -> Vec<Block> {
    if b.tag != "gabbro" || !b.text.contains("// also") {
        return vec![];
    }
    let form = rx(concat!(
        r"(?ms)^// ((?:std|gabbro)/\w+\.gab)[^\n]*$|^((?:@\w+(?:\([^)]*\))? )*pub fn )([\w.]*?)(\w+)([\[(][^;]*;)",
        r"\s*// also( for &mut)?: ([^\n]*)$"
    ));
    let (mut module, mut made) = (String::new(), vec![]);
    for m in form.all(&b.text) {
        if m.has(1) {
            module = m.g(1).trim_end_matches(',').to_string();
            continue;
        }
        let rest = match m.has(6) {
            true => rx(r"(?<!&)&(?!mut|&)").replace(m.g(5), |_| "&mut ".into()),
            false => m.g(5).to_string(),
        };
        for n in m.g(7).split(", ") {
            let owner = if n.contains('.') { "" } else { m.g(3) };
            let text = format!("// {module}, continued\n{}{owner}{n}{rest}\n", m.g(2));
            made.push(Block { tag: "gabbro".into(), text, line: b.line });
        }
    }
    made
}
