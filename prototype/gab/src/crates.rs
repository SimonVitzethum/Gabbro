//! The crate file (21.5): what is built from which texts. `load` reads `crate.gab` and those of its dependencies
//! once; from then on a file of the crate has its module name, its `use` its meaning and its flags their values here.
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// A constant of the crate file.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    Text(String),
    Number(u64),
    List(Vec<Value>),
    Record(String, Vec<(String, Value)>),
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub file: String,
    pub on: Vec<String>,
}

#[derive(Clone, Debug, Default)]
struct Dependency {
    name: String,
    from: String,
    flags: Vec<String>,
}

/// What one crate file says.
#[derive(Clone, Debug, Default)]
struct Said {
    source: String,
    programs: Vec<Program>,
    library: Option<String>,
    dependencies: Vec<Dependency>,
    flags: Vec<String>,
    clause_effort: Option<u64>,
    function_effort: Option<u64>,
    unused: Vec<&'static str>,
}

/// One source tree of the build: the crate that is built (the first), or a library it reaches.
struct Tree {
    /// How its modules are called in the whole build: empty for the crate that is built, `report.tallies` for a dependency.
    name: String,
    said: Said,
    /// The file of each module, by the name it has here.
    modules: BTreeMap<String, String>,
    /// The name each dependency has here, and which tree it is.
    others: BTreeMap<String, usize>,
    /// The flags that the command or the user of the library names, with their values.
    set: Flags,
}

type Flags = BTreeMap<String, bool>;

pub struct Crates {
    trees: Vec<Tree>,
    /// Every file, with its tree and its module's own name.
    files: BTreeMap<String, (usize, String)>,
    /// The same by the module's name in the whole build.
    names: BTreeMap<String, (usize, String)>,
    pub programs: Vec<Program>,
    pub library: Option<String>,
    pub notes: Vec<String>,
}

static CRATE: OnceLock<Crates> = OnceLock::new();

pub fn current() -> Option<&'static Crates> {
    CRATE.get()
}

/// Is this the text of a crate file?
pub fn is_crate(text: &str) -> bool {
    crate::base::rx::rx(r"(?m)^\s*declare\s+\w+\s*:\s*crate\s*\(").is(text)
}

type Res<T> = Result<T, String>;

struct Words<'t> {
    file: &'t str,
    all: Vec<(String, usize)>,
    at: usize,
}

impl<'t> Words<'t> {
    fn new(file: &'t str, text: &str) -> Res<Words<'t>> {
        let mut all = vec![];
        for (l, line) in text.split('\n').enumerate() {
            let mut rest = line.trim_start();
            while !rest.is_empty() && !rest.starts_with("//") {
                let end = if let Some(inner) = rest.strip_prefix('"') {
                    inner.find('"').map(|e| e + 2).ok_or(format!("{file}:{}: syntax: a text without an end", l + 1))?
                } else {
                    let n = rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len());
                    if n == 0 { rest.chars().next().map_or(1, char::len_utf8) } else { n }
                };
                all.push((rest[..end].to_string(), l + 1));
                rest = rest[end..].trim_start();
            }
        }
        Ok(Words { file, all, at: 0 })
    }
    fn peek(&self) -> &str {
        self.all.get(self.at).map_or("", |w| w.0.as_str())
    }
    fn wrong<T>(&self, name: &str, text: &str) -> Res<T> {
        let l = self.all.get(self.at).or(self.all.last()).map_or(1, |w| w.1);
        Err(format!("{}:{l}: {name}: {text}", self.file))
    }
    fn next(&mut self) -> String {
        self.at += 1;
        self.all.get(self.at - 1).map_or(String::new(), |w| w.0.clone())
    }
    fn eat(&mut self, w: &str) -> bool {
        let is = self.peek() == w;
        self.at += usize::from(is);
        is
    }
    fn want(&mut self, w: &str) -> Res<()> {
        if self.eat(w) { Ok(()) } else { self.wrong("syntax", &format!("`{w}` is missing before `{}`", self.peek())) }
    }
    fn arguments(&mut self) -> Res<Vec<(String, Value)>> {
        self.want("(")?;
        let mut all: Vec<(String, Value)> = vec![];
        while !self.eat(")") {
            let n = self.next();
            self.want(":")?;
            if all.iter().any(|a| a.0 == n) {
                return self.wrong("declaration-argument", &format!("`{n}` is given twice"));
            }
            all.push((n, self.value()?));
            if !self.eat(",") {
                self.want(")")?;
                break;
            }
        }
        Ok(all)
    }
    fn value(&mut self) -> Res<Value> {
        if self.eat("&") {
            self.want("[")?;
            let mut all = vec![];
            while !self.eat("]") {
                all.push(self.value()?);
                if !self.eat(",") {
                    self.want("]")?;
                    break;
                }
            }
            return Ok(Value::List(all));
        }
        let w = self.peek().to_string();
        if let Some(t) = w.strip_prefix('"') {
            self.at += 1;
            return Ok(Value::Text(t.trim_end_matches('"').to_string()));
        }
        if w.starts_with(|c: char| c.is_ascii_digit()) {
            self.at += 1;
            return w.replace('_', "").parse().map(Value::Number).or_else(|_| self.wrong("declaration-argument", &format!("`{w}` is no number")));
        }
        if w == "crate" {
            self.at += 1;
            self.want(".")?;
            let n = self.next();
            return Ok(Value::Record(n, self.arguments()?));
        }
        self.wrong("declaration-argument", &format!("`{w}` is no constant of a crate file"))
    }
}

fn text(file: &str, n: &str, v: Value) -> Res<String> {
    match v {
        Value::Text(t) => Ok(t),
        _ => Err(format!("{file}: declaration-argument: `{n}` is a text")),
    }
}
fn list(file: &str, n: &str, v: Value) -> Res<Vec<Value>> {
    match v {
        Value::List(all) => Ok(all),
        _ => Err(format!("{file}: declaration-argument: `{n}` is a list `&[...]`")),
    }
}
fn texts(file: &str, n: &str, v: Value) -> Res<Vec<String>> {
    list(file, n, v)?.into_iter().map(|x| text(file, n, x)).collect()
}
/// The arguments of a `crate.KIND(...)`, of which each one in `needed` has to be there and no other than `free` more.
fn record(file: &str, kind: &str, needed: &[&str], free: &[&str], v: Value) -> Res<Vec<(String, Value)>> {
    let Value::Record(k, all) = v else { return Err(format!("{file}: declaration-argument: a `crate.{kind}(...)` is needed")) };
    if k != kind {
        return Err(format!("{file}: declaration-argument: `crate.{k}` stands where a `crate.{kind}` belongs"));
    }
    known(file, kind, needed, free, &all)?;
    Ok(all)
}
fn known(file: &str, kind: &str, needed: &[&str], free: &[&str], all: &[(String, Value)]) -> Res<()> {
    if let Some(n) = needed.iter().find(|n| !all.iter().any(|a| a.0 == **n)) {
        return Err(format!("{file}: declaration-argument: `{kind}` has no `{n}`"));
    }
    match all.iter().find(|a| !needed.contains(&a.0.as_str()) && !free.contains(&a.0.as_str())) {
        Some((n, _)) => Err(format!("{file}: declaration-argument: `{kind}` knows no `{n}`")),
        None => Ok(()),
    }
}

fn said(file: &str) -> Res<Said> {
    let t = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let mut w = Words::new(file, &t)?;
    w.want("declare")?;
    if !ident(w.peek()) {
        return w.wrong("syntax", &format!("`{}` is no name", w.peek()));
    }
    w.next();
    w.want(":")?;
    w.want("crate")?;
    let all = w.arguments()?;
    w.want(";")?;
    if w.at < w.all.len() {
        return w.wrong("declaration-argument", "a crate file holds one declaration and no other");
    }
    let free = ["source", "programs", "library", "modules", "dependencies", "flags", "clause_effort", "function_effort"];
    known(file, "crate", &[], &free, &all)?;
    let mut s = Said { source: "src".into(), ..Said::default() };
    for (n, v) in all {
        match n.as_str() {
            "source" => s.source = text(file, &n, v)?,
            "library" => s.library = Some(text(file, &n, v)?),
            "flags" => s.flags = texts(file, &n, v)?,
            "programs" => {
                for x in list(file, &n, v)? {
                    let mut p = Program::default();
                    for (n, v) in record(file, "Program", &["file", "on"], &[], x)? {
                        if n == "file" { p.file = text(file, &n, v)? } else { p.on = texts(file, &n, v)? }
                    }
                    s.programs.push(p);
                }
            }
            "dependencies" => {
                for x in list(file, &n, v)? {
                    let mut d = Dependency::default();
                    for (n, v) in record(file, "Dependency", &["name", "from"], &["flags"], x)? {
                        match n.as_str() {
                            "name" => d.name = text(file, &n, v)?,
                            "from" => d.from = text(file, &n, v)?,
                            _ => d.flags = texts(file, &n, v)?,
                        }
                    }
                    if !ident(&d.name) {
                        return Err(format!("{file}: declaration-argument: a dependency has one name, and `{}` is none", d.name));
                    }
                    if matches!(d.name.as_str(), "std" | "gabbro") || s.dependencies.iter().any(|o| o.name == d.name) {
                        return Err(format!("{file}: name-twice: a dependency called `{}`", d.name));
                    }
                    s.dependencies.push(d);
                }
            }
            "modules" => s.unused.push("modules"),
            _ => {
                let Value::Number(k) = v else { return Err(format!("{file}: declaration-argument: `{n}` is a number")) };
                if n == "clause_effort" { s.clause_effort = Some(k) } else { s.function_effort = Some(k) }
            }
        }
    }
    if s.library.is_none() && s.programs.is_empty() {
        return Err(format!("{file}: declaration-argument: a crate has `programs`, a `library` or both"));
    }
    if s.library.is_none() && (s.clause_effort.is_some() || s.function_effort.is_some()) {
        return Err(format!("{file}: declaration-argument: the efforts of a program stand in its policy; those here are for a `library`"));
    }
    if Path::new(&s.source).components().any(|c| !matches!(c, std::path::Component::Normal(_) | std::path::Component::CurDir)) {
        return Err(format!("{file}: declaration-argument: `source` is a folder of the crate itself, not `{}`", s.source));
    }
    for (i, p) in s.programs.iter().enumerate() {
        if p.on.is_empty() || s.programs[..i].iter().any(|o| o.file == p.file) {
            return Err(format!("{file}: declaration-argument: the program `{}` has no target in `on`, or stands twice", p.file));
        }
    }
    if let Some(f) = s.flags.iter().enumerate().find(|(i, f)| !ident(f) || s.flags[..*i].contains(f)) {
        return Err(format!("{file}: declaration-argument: the flag `{}` is no name, or stands twice", f.1));
    }
    Ok(s)
}

/// Is this one name?
fn ident(t: &str) -> bool {
    t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// `trace` is a flag that is true, `trace=false` one that is not.
fn values(flags: &[String]) -> Res<Flags> {
    let one = |f: &String| match f.split_once('=') {
        None => Ok((f.clone(), true)),
        Some((n, v @ ("true" | "false"))) => Ok((n.to_string(), v == "true")),
        _ => Err(format!("declaration-argument: `{f}` is no flag: `trace`, `trace=true` or `trace=false`")),
    };
    flags.iter().map(one).collect()
}

/// Every `.gab` file below a folder, the crate file left out, in the order of the names.
fn below(dir: &Path, all: &mut Vec<PathBuf>) {
    let mut own: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).collect();
    own.sort();
    for p in own {
        if p.is_dir() {
            // A crate below another one is a tree of its own.
            if !p.join("crate.gab").exists() {
                below(&p, all);
            }
        } else if p.extension().is_some_and(|x| x == "gab") && p.file_name().is_some_and(|n| n != "crate.gab") {
            all.push(p);
        }
    }
}

fn folder_of(file: &str) -> PathBuf {
    Path::new(file).parent().map(Path::to_path_buf).unwrap_or_default()
}

/// The file of a crate: the argument itself, or `crate.gab` in the folder it names.
pub fn file_of(arg: &str) -> String {
    let p = Path::new(arg);
    if p.is_dir() { p.join("crate.gab").to_string_lossy().into_owned() } else { arg.to_string() }
}

/// `by` is the crate file that names this one and its flags.
fn tree(file: &str, name: String, set: Flags, by: &str) -> Res<Tree> {
    let said = said(file)?;
    let root = folder_of(file).join(&said.source);
    let mut paths = vec![];
    below(&root, &mut paths);
    let mut modules: BTreeMap<String, String> = BTreeMap::new();
    for p in &paths {
        let own = p.strip_prefix(&root).unwrap_or(p).to_string_lossy().into_owned();
        let own = own.strip_suffix(".gab").unwrap_or(&own);
        // The name of the module is the path, so each part of the path is a name; else two files could have one.
        if let Some(bad) = own.split('/').find(|q| !ident(q)) {
            return Err(format!("{}: name-unknown: `{bad}` is no name, so no module can have this path", p.display()));
        }
        modules.insert(own.replace('/', "."), p.to_string_lossy().into_owned());
    }
    for (m, file) in &modules {
        if let Some(own @ ("std" | "gabbro")) = m.split('.').next() {
            return Err(format!("{file}: name-twice: `{own}` belongs to the language"));
        }
        if let Some(d) = said.dependencies.iter().find(|d| m.split('.').next() == Some(d.name.as_str())) {
            return Err(format!("{}: name-twice: `{}` is a dependency", file, d.name));
        }
    }
    if let Some(f) = set.keys().find(|f| !said.flags.contains(f)) {
        return Err(format!("{by}: declaration-argument: {file} lists no flag `{f}`"));
    }
    let first = said.library.iter().chain(said.programs.iter().map(|p| &p.file));
    if let Some(m) = first.into_iter().find(|m| !modules.contains_key(*m)) {
        return Err(format!("{file}: name-unknown: no module `{m}` under {}", root.display()));
    }
    Ok(Tree { name, said, modules, others: BTreeMap::new(), set })
}

/// Reads the crate and every library it reaches. The same library with the same flags on two ways is one.
pub fn load(file: &str, flags: &[String]) -> Res<&'static Crates> {
    let mut trees = vec![tree(file, String::new(), values(flags)?, file)?];
    let mut known: Vec<(PathBuf, Flags)> = vec![(std::fs::canonicalize(file).unwrap_or_default(), trees[0].set.clone())];
    let mut at: Vec<String> = vec![file.to_string()];
    let mut next = 0;
    while next < trees.len() {
        for d in trees[next].said.dependencies.clone() {
            if d.from.contains("://") {
                return Err(format!("{}: {}: this prototype has no network; name a folder in `from`", at[next], d.from));
            }
            let there = file_of(&folder_of(&at[next]).join(&d.from).to_string_lossy());
            let key = (std::fs::canonicalize(&there).map_err(|e| format!("{}: name-unknown: the dependency `{}`: {there}: {e}", at[next], d.name))?, values(&d.flags)?);
            let k = match known.iter().position(|k| *k == key) {
                Some(k) => k,
                None => {
                    let name = if trees[next].name.is_empty() { d.name.clone() } else { format!("{}~.{}", trees[next].name, d.name) };
                    let mut t = tree(&there, name, key.1.clone(), &at[next])?;
                    if t.said.library.is_none() {
                        return Err(format!("{}: declaration-argument: `{}` is no library: {there} names no `library`", at[next], d.name));
                    }
                    // The same texts with other flags are other modules: their files get a name of their own.
                    if known.iter().any(|q| q.0 == key.0) {
                        let with: Vec<String> = key.1.iter().map(|(f, v)| format!("{f}={v}")).collect();
                        t.modules.values_mut().for_each(|f| *f = format!("{f}{WITH}{}]", with.join(",")));
                    }
                    trees.push(t);
                    known.push(key);
                    at.push(there);
                    trees.len() - 1
                }
            };
            trees[next].others.insert(d.name, k);
        }
        next += 1;
    }
    cycle(&trees, file)?;
    let mut files = BTreeMap::new();
    for (i, t) in trees.iter().enumerate() {
        files.extend(t.modules.iter().map(|(m, f)| (f.clone(), (i, m.clone()))));
    }
    let mut notes = vec![];
    for (i, t) in trees.iter().enumerate() {
        notes.extend(t.said.unused.iter().map(|n| format!("{}: `{n}` is read and not used by this prototype", at[i])));
    }
    let p = Crates { programs: trees[0].said.programs.clone(), library: trees[0].said.library.clone(), trees, files, names: BTreeMap::new(), notes };
    let of = |(i, t): (usize, &Tree)| t.modules.keys().map(|m| (p.called(i, m), (i, m.clone()))).collect::<Vec<_>>();
    let names = p.trees.iter().enumerate().flat_map(of).collect();
    let p = Crates { names, ..p };
    Ok(CRATE.get_or_init(|| p))
}

/// What stands between the path of a file and the flags of its crate, where one crate is there with different ones.
const WITH: &str = " [";

/// Reads a file of the build by the name it has there.
pub fn read(file: &str) -> std::io::Result<String> {
    std::fs::read_to_string(file.split_once(WITH).filter(|_| file.ends_with(']')).map_or(file, |p| p.0))
}

fn cycle(trees: &[Tree], file: &str) -> Res<()> {
    fn walk(trees: &[Tree], i: usize, way: &mut Vec<(usize, String)>, done: &mut BTreeSet<usize>) -> Option<String> {
        if let Some(at) = way.iter().position(|w| w.0 == i) {
            let names: Vec<&str> = way[at..].iter().map(|w| w.1.as_str()).collect();
            return Some(format!("{} -> {}", names.join(" -> "), names[0]));
        }
        if !done.insert(i) {
            return None;
        }
        let own = trees[i].said.library.clone().or(trees[i].said.programs.first().map(|p| p.file.clone())).unwrap_or_default();
        way.push((i, own));
        let found = trees[i].others.values().find_map(|k| walk(trees, *k, way, done));
        way.pop();
        found
    }
    match walk(trees, 0, &mut vec![], &mut BTreeSet::new()) {
        Some(way) => Err(format!("{file}: declaration-cycle: the crates need each other: {way}")),
        None => Ok(()),
    }
}

impl Crates {
    fn called(&self, tree: usize, own: &str) -> String {
        let t = &self.trees[tree];
        if t.name.is_empty() {
            own.to_string()
        } else if t.said.library.as_deref() == Some(own) {
            t.name.clone()
        } else {
            // No text can write this name: outside of its crate a part has none.
            format!("{}~.{own}", t.name)
        }
    }
    /// Is this what a text would write for a part of a library that only the library itself can name?
    pub fn hidden(&self, path: &str) -> bool {
        let cuts = path.match_indices('.').map(|(i, _)| format!("{}~{}", &path[..i], &path[i..]));
        let mut all = cuts.filter(|_| !path.contains('~'));
        all.any(|p| self.names.keys().any(|m| p == *m || p.starts_with(&format!("{m}."))))
    }
    /// Is this the program file of the crate that is built, the one module with a policy?
    pub fn has_policy(&self, file: &str) -> bool {
        self.files.get(file).is_none_or(|(i, m)| *i == 0 && self.programs.iter().any(|p| p.file == *m))
    }
    /// The file of the module that the crate calls `m`.
    pub fn module_file(&self, m: &str) -> Vec<String> {
        self.trees[0].modules.get(m).cloned().into_iter().collect()
    }
    /// The file of the module with this name in the whole build.
    pub fn file_called(&self, name: &str) -> Option<String> {
        self.names.get(name).and_then(|(i, m)| self.trees[*i].modules.get(m)).cloned()
    }
    /// The files of the crate and of those it needs.
    pub fn every_file(&self) -> Vec<String> { self.files.keys().cloned().collect() }
    pub fn all_files(&self) -> Vec<String> {
        self.trees[0].modules.values().cloned().collect()
    }
    /// The effort that a library's crate file gives its own modules.
    pub fn effort(&self, module: &str, word: &str) -> Option<usize> {
        let said = &self.trees[self.names.get(module)?.0].said;
        said.library.as_ref()?;
        let n = if word == "clause_effort" { said.clause_effort } else if word == "function_effort" { said.function_effort } else { None };
        n.map(|n| n as usize)
    }
    /// May the module `viewer` name what `owner` shows its folder? `None` where one is of no source tree.
    pub fn in_folder(&self, viewer: &str, owner: &str) -> Option<bool> {
        let (v, o) = match (self.names.get(viewer), self.names.get(owner)) {
            (Some(v), Some(o)) => (v, o),
            (None, None) => return None,
            _ => return Some(false),
        };
        let folder = o.1.rsplit_once('.').map_or("", |(h, _)| h);
        Some(v.0 == o.0 && (folder.is_empty() || v.1 == folder || v.1.starts_with(&format!("{folder}."))))
    }
    /// The name of a file's module in the whole build.
    pub fn name_of(&self, file: &str) -> Option<String> {
        self.files.get(file).map(|(t, m)| self.called(*t, m))
    }
    /// The path of a `use` in this file as the whole build calls it.
    fn meant(&self, file: &str, path: &str) -> String {
        let Some((i, _)) = self.files.get(file) else { return path.to_string() };
        let t = &self.trees[*i];
        let (head, rest) = path.split_once('.').map_or((path, ""), |(a, b)| (a, b));
        let tail = |r: &str| if r.is_empty() { String::new() } else { format!(".{r}") };
        if let Some(k) = t.others.get(head) {
            return self.trees[*k].name.clone() + &tail(rest);
        }
        let parts: Vec<&str> = path.split('.').collect();
        for k in (1..=parts.len()).rev() {
            let m = parts[..k].join(".");
            if t.modules.contains_key(&m) {
                return self.called(*i, &m) + &tail(&parts[k..].join("."));
            }
        }
        // A library sees nothing of its user.
        let own = matches!(head, "std" | "gabbro") || t.name.is_empty();
        if own { path.to_string() } else { format!("{}~.{path}", t.name) }
    }
    /// Is the flag in the list of the file's crate?
    pub fn lists_flag(&self, file: &str, flag: &str) -> bool {
        self.files.get(file).is_none_or(|(i, _)| self.trees[*i].said.flags.iter().any(|f| f == flag))
    }
    /// The text with the value of each flag in the place of its default: the checker looks at both values anyway.
    pub fn with_flags(&self, file: &str, text: String) -> String {
        let Some((i, _)) = self.files.get(file).filter(|_| text.contains("flag")) else { return text };
        crate::base::rx::rx(FLAG).replace(&text, |c| {
            let v = self.trees[*i].set.get(c.g(2)).map_or(c.g(3).to_string(), bool::to_string);
            format!("{}{v}{}", c.g(1), c.g(4))
        })
    }
}

/// The path of a `use` as the whole build calls it; a part of a library outside of it keeps its written name.
pub fn meant(file: &str, path: &str) -> String {
    current().map_or_else(|| path.to_string(), |p| p.meant(file, path))
}

/// The one way to ask for a flag; its layout is free.
pub const FLAG: &str = r#"(\btarget\s*\.\s*flag\s*\(\s*"(\w+)"\s*,\s*(?:default\s*:\s*)?)(true|false)(\s*,?\s*\))"#;
