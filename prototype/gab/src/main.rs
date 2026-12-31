//! The prototype checker of the language. How to use it stands in the README beside its folder.
mod base;
mod biggen;
mod borfuzz;
mod loanfuzz;
mod racefuzz;
mod mixfuzz;
mod mutate;
mod mutcheck;
mod headermut;
mod bodymut;
mod temfuzz;
mod stackfuzz;
mod grammar_out;
mod graphfuzz;
mod sizefuzz;
mod chain;
mod wakes;
mod check;
mod condfuzz;
mod edges;
mod passes;
mod prof;
mod crates;
mod expect;
mod facts;
mod forms;
mod floatfuzz;
mod floattable;
mod linkfuzz;
mod flowfuzz;
mod frontfuzz;
mod shapes;
mod shown;
mod sums;
mod pass;
mod sem;
mod stage;
mod test;
mod uninitfuzz;
mod layout;
mod lean;
mod low;
mod emit;
mod labelmatrix;
mod movematrix;
mod plantfuzz;
mod tidy;
mod vc;

use base::doc::{read, Doc};
use base::gram::{loose, read_rules, Grammar};
use base::tree::Reader;
use check::Request;
use pass::Report;
use std::sync::Arc;
use std::time::Instant;

fn main() {
    let prof = std::env::var("QLOG").is_ok_and(|v| v == "prof");
    if prof { prof::start(); }
    let worker = std::thread::Builder::new().stack_size(512 << 20).spawn(run).expect("a thread");
    let r = worker.join().map_or(2, |ok| i32::from(!ok));
    if prof { prof::show(); }
    std::process::exit(r);
}

/// What the words of the command line say.
struct Asked {
    q: Request,
    /// Shows the notes of the passes too.
    notes: bool,
    /// Shows announced refusals too.
    all: bool,
    files_only: bool,
}

fn asked(mut args: Vec<String>) -> Asked {
    let mut take = |f: &str, value: bool| -> Option<String> {
        let i = args.iter().position(|a| a == f)?;
        args.remove(i);
        Some(if value { args.remove(i) } else { String::new() })
    };
    let number = |n: Option<String>, or: usize| n.map_or(or, |n| n.parse().expect("a number"));
    let vc = vc::Flags {
        function: take("-f", true),
        module: take("-m", true),
        files_only: take("-x", false).is_some(),
        verbose: take("-v", false).is_some(),
        join: take("-n", false).is_none(),
        steps: take("-t", false).is_some(),
        limit: number(take("-l", true), vc::Flags::default().limit),
        threads: number(take("-j", true), vc::Flags::default().threads),
        grammar: [0; 32],
    };
    let all = take("-a", false).is_some();
    let (passes, files): (Vec<String>, Vec<String>) = args.into_iter().partition(|a| check::is_pass(a));
    let file = |p: &String| (p.rsplit('/').next().unwrap_or(p).to_string(), read(p));
    let files = files.iter().map(file).collect();
    Asked { notes: vc.verbose || vc.steps, all, files_only: vc.files_only, q: Request { files, passes, vc } }
}

/// Prints what is refused and not announced, what is announced and not refused, and a line for each pass.
fn show(d: &Doc, a: &Asked, reports: &[Report]) -> bool {
    // The marks of the document count where the document is what is checked, not beside given files.
    let mut marks = if a.all || !a.q.files.is_empty() { vec![] } else { expect::of_document(&d.text) };
    marks.extend(a.q.files.iter().filter(|_| !a.all).flat_map(expect::of_file));
    let v = expect::judge(reports, &marks);
    let shown = |file: &str| !a.files_only || a.q.files.iter().any(|f| f.0 == file);
    let mut good = true;
    let mut not_announced = 0usize;
    for (pass, r) in v.unexpected.iter().filter(|x| shown(x.1.file)) {
        println!("{pass} {r}");
        not_announced += 1;
        good = false;
    }
    // In a file that cannot be read nothing else is found, so what is missed there says nothing.
    let unreadable = |f: &str| v.unexpected.iter().any(|(_, r)| r.name == "syntax" && r.file == f);
    for m in v.missed.iter().filter(|m| a.q.passes.is_empty() && shown(m.file) && !unreadable(m.file)) {
        println!("MISSED {}:{} {}: {}", m.file, m.line, m.name, m.text);
        good = false;
    }
    for r in reports {
        // A function whose inferred conditions no caller establishes is said without `-v`, like a finding.
        r.notes.iter().filter(|n| a.notes || n.starts_with("unused ")).for_each(|n| println!("{} note {n}", r.pass));
        println!("{} {} refusals; {}", r.pass, r.refusals.len(), r.summary);
    }
    if !a.all {
        if a.q.passes.is_empty() {
            println!(
                "{} announced refusals, {} not met, {} not announced",
                marks.len(),
                v.missed.len(),
                not_announced
            );
        } else {
            println!("{} not announced", not_announced);
        }
    }
    good
}

fn run() -> bool {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let t = Instant::now();
    // Compiling given files reads only the library of the tree (`Doc::load_emit`); every other command
    // reads the whole tree as it did.
    let d = if matches!(args.first().map(String::as_str), Some("emit") | Some("build") | Some("run") | Some("float-table")) {
        Doc::load_emit()
    } else {
        Doc::load()
    };
    let rules = read_rules(&d.rules("ebnf")).expect("the grammar of the document");
    let (undefined, _) = loose(&rules, "file");
    if !undefined.is_empty() {
        println!("the grammar names rules that it does not define: {undefined:?}");
        return false;
    }
    let reader = Arc::new(Reader::new(Grammar::new(rules, "file")));
    let good = match args.first().map(String::as_str) {
        Some("store-fuzz") => {
            let n = |i: usize, d: u64| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(d);
            vc::attack::run(&d, &reader, n(1, 0), n(2, 300) as usize)
        }
        Some("big-gen") => biggen::run(&args[1..]),
        Some("grammar-table") | Some("language-text") | Some("trees") => grammar_out::run(&d, &reader, &args),
        Some("tidy") => tidy::run(),
        Some("layout") => layout::run(),
        Some("shown") => shown::run(&args.split_off(1)),
        Some("shapes") => shapes::run(&args.split_off(1)),
        Some("edges") => edges::run(),
        Some("passes") => {
            let n = |i: usize, d: usize| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(d);
            passes::run(n(1, 0) as u64, n(2, 200));
            true
        }
        Some("chain") => chain::run(),
        Some("wakes") => wakes::run(),
        Some("test") => test::run(&d, &reader, &args.split_off(1)),
        Some("vec-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).and_then(|x| x.parse().ok()).unwrap_or(or);
            vc::vecfuzz::run(n(1, 0), n(2, 50_000) as usize);
            true
        }
        Some("certs") => {
            let a = asked(vec!["vc".into()]);
            let files = args.get(1..).unwrap_or(&[]).iter().map(|p| (p.clone(), read(p))).collect();
            let q = Request { files, ..a.q };
            vc::audit::run(1, || drop(check::run(&d, &reader, &q)))
        }
        Some("forms") => forms::run(&d, &reader),
        Some("facts") => {
            let number = |i: usize, other| args.get(i).and_then(|x: &String| x.parse().ok()).unwrap_or(other);
            facts::run(&d, &reader, number(1, 0), number(3, 0)..number(3, 0) + number(2, 200))
        }
        Some("sums") => {
            let number = |i: usize, other| args.get(i).and_then(|x: &String| x.parse().ok()).unwrap_or(other);
            sums::run(&d, &reader, number(1, 1), number(2, 300) as usize)
        }
        Some("check") => emit::driver::check_crate(&d, &reader, &args[1..]),
        Some("stage") => stage::run(&d, &reader, &args.split_off(1)),
        Some("mutate-check") => mutcheck::run(&d, &reader, &args.split_off(1)),
        Some("header-run") | Some("gen-texts") => { let a: Vec<&str> = std::iter::once(args[0].as_str()).chain(args[1..].iter().map(String::as_str)).collect(); headermut::run(&d, &reader, &a) }
        Some("body-gen") | Some("body-agg") => bodymut::run(&args),
        Some("emit") | Some("build") | Some("run") | Some("run-tests") | Some("run-fuzz") | Some("run-race-fuzz") | Some("run-mix-fuzz") | Some("run-wide-fuzz") | Some("run-borrow-temp") | Some("run-uninit-temp") | Some("run-race-temp") | Some("run-mixbig-fuzz") | Some("run-uninit-fuzz") | Some("gpu-tests") | Some("lean") | Some("gir") | Some("gpu-one") | Some("run-kernel-fuzz") | Some("run-front-fuzz") | Some("run-check-fuzz") | Some("run-check-fuzz-loanprobe") => {
            emit::run(&d, &reader, &args)
        }
        Some("front-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            frontfuzz::run(&d, &reader, n(1, 0), n(2, 10) as usize, n(3, 0) as usize)
        }
        Some("float-table") => floattable::run(&args[1..]),
        Some("float-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            floatfuzz::run(&d, &reader, n(1, 0), n(2, 10) as usize)
        }
        Some("link-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            linkfuzz::run(&d, &reader, n(1, 0), n(2, 10) as usize)
        }
        Some("loan-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            loanfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("borrow-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            borfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("uninit-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            uninitfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("plant-fuzz") => plantfuzz::run(&d, &reader),
        Some("flow-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            flowfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("label-matrix") => labelmatrix::run(&d, &reader),
        Some("move-matrix") => movematrix::run(&d, &reader),
        Some("cond-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            condfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize, n(3, 0) as usize)
        }
        Some("size-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            sizefuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("stack-truth") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            stackfuzz::truth(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("stack-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            stackfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        Some("stackgraph-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            graphfuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize, n(3, 0) as usize)
        }
        Some("race-fuzz") => {
            let n = |i: usize, or: u64| args.get(i).map_or(or, |x| x.parse().expect("a number"));
            racefuzz::run(&d, &reader, n(1, 0), n(2, 0) as usize)
        }
        _ => {
            let a = asked(args);
            show(&d, &a, &check::run(&d, &reader, &a.q))
        }
    };
    // Written out once, at the end of the run: flushing after every `vc` call makes
    // a run of many small checks (the tests) write a segment for each of them.
    vc::store::flush_global();
    eprintln!("{:.2} s", t.elapsed().as_secs_f32());
    good
}
