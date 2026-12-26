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

pub fn run(d: &Doc, reader: &Arc<Reader>, q: &Request) -> Vec<Report> {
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
