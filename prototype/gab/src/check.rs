//! One run: the document and the given files are read once, then every pass gets its own copy of the checked program and
//! runs in a thread of its own.
use crate::base::doc::Doc;
use crate::base::name::Name;
use crate::base::tree::Reader;
use crate::pass::{self, Report};
use crate::sem::{self, Sem};
use crate::vc;
use std::sync::Arc;

type Pass = fn(&mut Sem, &Doc) -> Report;
/// The passes beside `sem`, which comes first, and `vc`, which has threads of its own.
const PASSES: [(Name, Pass); 15] = [
    ("text", pass::text::run),
    ("bor", |s, _| pass::bor::run(s)),
    ("sig", |s, _| pass::sig::run(s)),
    ("rules", |s, _| pass::rules::run(s)),
    ("cost", |s, _| pass::steps::cost(s)),
    ("hold", |s, _| pass::steps::hold(s)),
    ("bnd", |s, _| pass::steps::bounds(s)),
    ("hand", |s, _| pass::hand::run(s)),
    ("auth", |s, _| pass::auth::run(s)),
    ("closed", pass::closed::run),
    ("prose", pass::prose::run),
    ("prog", |_, d| pass::programs::run(d)),
    ("approx", |_, _| pass::approx::run()),
    ("sat", |s, _| vc::sat::run(s)),
    ("ring", |_, _| vc::ring::run()),
];

pub fn is_pass(n: &str) -> bool {
    n == "sem" || n == "vc" || PASSES.iter().any(|p| p.0 == n)
}

/// A file beside the document: its name and its text.
pub type File = (String, String);

/// What one run checks.
pub struct Request {
    pub files: Vec<File>,
    pub passes: Vec<String>,
    pub vc: vc::Flags,
}

impl Request {
    fn asks(&self, pass: &str) -> bool {
        self.passes.is_empty() || self.passes.iter().any(|c| c == pass)
    }
}

/// With `QLOG=time` tells how long each pass took.
pub fn timed<R>(name: &str, f: impl FnOnce() -> R) -> R {
    let begun = std::time::Instant::now();
    let r = f();
    if std::env::var("QLOG").is_ok_and(|v| v == "time") {
        eprintln!("pass {:.3} {name}", begun.elapsed().as_secs_f32());
    }
    r
}

/// One program checked whole: the modules reached from the given files by
/// `use` (the standard library included), every pass, and the vc with the
/// flags given. This is the one function a build goes through (`gab <file>`
/// with no pass named, `gab build`, `run`, `run-tests`, the gpu commands):
/// a refusal in any reached module is a refusal of the program, wherever
/// the module stands. Targeted tools (the fuzzers that ask for `sem` and
/// `vc` alone) keep naming their passes to `run`.
pub struct Checked {
    pub sem: Sem,
    pub reports: Vec<Report>,
    /// The pieces the program was made of, for `reached_refusals`.
    pub kept: Vec<sem::source::Src>,
    /// The files given: what the program is, against the library it reaches.
    pub given: Vec<String>,
}

pub fn check_program(d: &Doc, reader: &Arc<Reader>, files: &[File], vc_flags: &vc::Flags) -> Checked {
    // The program is the reached pieces (`sources_emit`): the document's
    // other fragments are not part of it. The pass that judges usage
    // against the whole tree (`auth`: a type nothing uses) runs below on
    // the whole tree instead, so it does not refuse what only the
    // trimmed program leaves unused.
    let kept = sem::source::sources_emit(d, files);
    let s = timed("sem", || sem::top::check(kept.clone(), reader));
    let mut reports = vec![names_and_types(&s)];
    std::thread::scope(|scope| {
        let work = |(name, run): (_, Pass)| {
            let mut own = s.clone();
            let thread = std::thread::Builder::new().stack_size(256 << 20);
            thread.spawn_scoped(scope, move || timed(name, || run(&mut own, d))).expect("a thread")
        };
        // The passes over the document itself (`text`, `prog`, `prose`) judge
        // SYNTAX.md and the example tree, not a program; a build never runs
        // them (the emit document carries no example programs for them).
        let threads: Vec<_> = PASSES
            .into_iter()
            .filter(|(name, _)| !matches!(&**name, "text" | "prog" | "prose" | "auth"))
            .map(work)
            .collect();
        reports.extend(threads.into_iter().map(|t| t.join().expect("a pass that ends")));
    });
    let mut vc = vc_flags.clone();
    if vc.grammar == [0; 32] {
        vc.grammar = vc::store::text_key(&d.rules("ebnf"));
    }
    reports.push(timed("vc", || vc::run(&s, &vc)));
    // `auth` over the whole tree: what nothing in the tree uses, not only
    // nothing in this program. The tree is the full document tree (the
    // emit document of a build carries no examples, and a language type
    // they use is not unused). Its refusals are then filtered to the
    // reached modules like every other pass's.
    let whole = {
        // The reached modules a build read from disk stand in the whole
        // tree too, or `auth` would never see them.
        let mut srcs = sem::source::sources(&Doc::load(), files);
        let have: std::collections::HashSet<String> = srcs.iter().map(|s| s.module().0.to_string()).collect();
        for s in &kept {
            if !have.contains(&s.module().0.to_string()) {
                srcs.push(s.clone());
            }
        }
        timed("sem", || sem::top::check(srcs, reader))
    };
    let mut whole = whole;
    reports.push(timed("auth", || pass::auth::run(&mut whole)));
    Checked { sem: s, reports, kept, given: files.iter().map(|f| f.0.clone()).collect() }
}

fn module_of(file: &str) -> String {
    crate::crates::current().and_then(|p| p.name_of(file)).unwrap_or_else(|| file.trim_start_matches("./").trim_end_matches(".gab").replace('/', "."))
}

/// The refusals of a checked program that stand in a module it reached, by
/// full file name or by module — never by the last part of a path alone, so
/// a wrong module behind a right `main` refuses, and a wrong module of the
/// same file name in another folder, reached by neither, does not.
pub fn reached_refusals(checked: &Checked) -> Vec<String> {
    use std::collections::HashSet;
    let files: HashSet<String> = checked.kept.iter().map(|s| s.file.to_string()).collect();
    let modules: HashSet<String> = checked.kept.iter().map(|s| s.module().0.to_string()).collect();
    let doc_ranges: Vec<(usize, usize)> = checked
        .kept
        .iter()
        .filter(|s| s.file.to_string() == sem::source::DOCUMENT)
        .map(|s| (s.line, s.line + s.text.lines().count() + 1))
        .collect();
    let mut out = vec![];
    for r in &checked.reports {
        for x in &r.refusals {
            let f = x.file.to_string();
            // `auth` runs over the full document tree, whose SYNTAX lines
            // are not the emit document's: its refusals name their module.
            let reached = if r.pass == "auth" && f == sem::source::DOCUMENT {
                modules.iter().any(|m| x.text.contains(&format!("(in {m})")))
            } else {
                files.contains(&f)
                    || modules.contains(&module_of(&f))
                    || (f == sem::source::DOCUMENT && doc_ranges.iter().any(|(a, b)| x.line >= *a && x.line <= *b))
            };
            if reached {
                out.push(format!("{} {}:{}: {}: {}", r.pass, x.file, x.line, x.name, x.text));
            }
        }
    }
    out
}

pub fn run(d: &Doc, reader: &Arc<Reader>, q: &Request) -> Vec<Report> {
    // No pass named: the whole program, through the one function.
    if q.passes.is_empty() {
        return check_program(d, reader, &q.files, &q.vc).reports;
    }
    let s = timed("sem", || sem::top::check(sem::source::sources(d, &q.files), reader));
    let mut reports = vec![];
    if q.asks("sem") {
        reports.push(names_and_types(&s));
    }
    std::thread::scope(|scope| {
        let work = |(name, run): (_, Pass)| {
            let mut own = s.clone();
            let thread = std::thread::Builder::new().stack_size(256 << 20);
            thread.spawn_scoped(scope, move || timed(name, || run(&mut own, d))).expect("a thread")
        };
        let threads: Vec<_> = PASSES.into_iter().filter(|p| q.asks(p.0)).map(work).collect();
        reports.extend(threads.into_iter().map(|t| t.join().expect("a pass that ends")));
    });
    if q.asks("vc") {
        let mut vc = q.vc.clone();
        if vc.grammar == [0; 32] {
            vc.grammar = vc::store::text_key(&d.rules("ebnf"));
        }
        reports.push(timed("vc", || vc::run(&s, &vc)));
    }
    reports
}

fn names_and_types(s: &Sem) -> Report {
    let mut r = Report::new("sem");
    r.refusals = s.refusals().into_iter().cloned().collect();
    let library = s.mods.iter().filter(|m| m.is_std()).count();
    let c = &s.count;
    r.summary = format!(
        "{} functions, {} calls, {} expressions in {} blocks, {} modules, {library} standard",
        c.functions, c.calls, c.expressions, s.srcs.len(), s.mods.len()
    );
    r
}
