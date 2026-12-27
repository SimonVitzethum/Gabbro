//! The test files `t/neg*.gab` and others: every line that ends in `// name` is refused with this name, and every other
//! line is accepted. Each file is checked by itself with all passes.
use crate::base::doc::{read, Doc};
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::base::tree::Reader;
use crate::base::work;
use crate::check::{self, File, Request};
use crate::expect::{self, Mark};
use crate::pass::Report;
use crate::vc::Flags;
use std::collections::BTreeSet;
use std::sync::Arc;

const FOLDER: &str = "prototype/tests/";
const PASSES: [Name; 10] = ["sem", "bor", "sig", "rules", "cost", "hold", "bnd", "hand", "auth", "vc"];

/// What one file showed.
#[derive(Clone)]
struct Outcome {
    lines: Vec<String>,
    good: bool,
    met: BTreeSet<Name>,
}

/// A text to check, and whether something in it has to be refused although no line says what.
#[derive(Clone)]
struct Case {
    file: File,
    wrong: bool,
}

fn files(asked: &[String]) -> Vec<File> {
    let all = std::fs::read_dir(FOLDER).expect("the folder of the tests").flatten();
    let mut names: Vec<String> = all.map(|e| e.file_name().into_string().expect("a name")).collect();
    names.sort();
    let is_test = |n: &String| rx(r"(neg\w*|text67|bits|prio)\.gab").full(n).is_some();
    names.retain(|n| is_test(n) && (asked.is_empty() || asked.iter().any(|a| n.trim_end_matches(".gab") == a)));
    names.into_iter().map(|n| (n.clone(), read(format!("{FOLDER}{n}")))).collect()
}

/// A scheduler with fixed priorities, made wrong in five ways.
const PRIORITIES: [(&str, &str); 5] = [
    ("self.level_b > self.level_a ||", "self.level_b < self.level_a ||"),
    ("self.turn_b < self.turn_a", "self.turn_b > self.turn_a"),
    ("self.level_a = self.level_a.max(priority)", "self.level_a = priority"),
    ("self.turn_b = self.last;", "self.turn_b = 0;"),
    ("self.a.is_none() || self.turn_a > self.last || ", ""),
];

fn cases(asked: &[String]) -> Vec<Case> {
    let mut all = vec![];
    for (n, text) in files(asked) {
        if n == "prio.gab" {
            for (i, (right, wrong)) in PRIORITIES.iter().enumerate() {
                assert!(text.matches(right).count() == 1, "{right}");
                let file = (format!("prio.wrong{i}.gab"), text.replace(right, wrong));
                all.push(Case { file, wrong: true });
            }
        }
        all.push(Case { file: (n, text), wrong: false });
    }
    all
}

fn judge(case: &Case, mut reports: Vec<Report>) -> Outcome {
    let name = case.file.0.clone();
    let marks = expect::of_file(&case.file);
    let declared = rx(r"(@\w+(\(.*?\))? )?(pub )?(fn|record|layout|union|const|implement|type|interface)\b");
    let accepted = case.file.1.split('\n').filter(|l| declared.begin(l).is_some() && !l.contains(" // ")).count();
    reports.iter_mut().for_each(|r| r.refusals.retain(|x| x.file == name));
    let v = expect::judge(&reports, &marks);
    if case.wrong {
        let good = !v.unexpected.is_empty();
        let text = if good { "refused, as it is wrong" } else { "ACCEPTED, although it is wrong" };
        return Outcome { lines: vec![format!("{name}: {text}")], good, met: BTreeSet::new() };
    }
    let missed = |m: &&Mark| format!("MISSED {name}:{} {}: {}", m.line, m.name, m.text);
    // What cannot be read hides every other finding of the file, so it alone is said.
    if let Some(r) = reports.iter().flat_map(|r| &r.refusals).find(|r| r.name == "syntax") {
        return Outcome { lines: vec![format!("UNREADABLE {r}")], good: false, met: BTreeSet::new() };
    }
    let mut lines: Vec<String> = v.missed.iter().map(missed).collect();
    lines.extend(v.unexpected.iter().map(|(p, r)| format!("UNEXPECTED {p} {r}")));
    let met: BTreeSet<Name> =
        marks.iter().filter(|m| !v.missed.iter().any(|x| std::ptr::eq(*x, *m))).map(|m| m.name).collect();
    let good = lines.is_empty();
    let (n, k) = (marks.len(), marks.len() - v.missed.len());
    lines.push(format!("{name}: {k} of {n} refused as announced, {accepted} declarations accepted"));
    Outcome { lines, good, met }
}

/// Files of one batch share one checked program: the base (document, standard
/// library) is parsed and analysed once for the batch, not once per file.
/// Each file is still judged by its own refusals alone.
fn check_batch(d: &Doc, reader: &Arc<Reader>, cases: &[Case]) -> Vec<Outcome> {
    // One thread is enough, except for the files of thousands of small functions.
    let threads = 1 + cases.iter().map(|c| c.file.1.len()).sum::<usize>() / 50_000;
    let vc = Flags { files_only: true, threads, ..Flags::default() };
    let q = Request {
        files: cases.iter().map(|c| c.file.clone()).collect(),
        passes: PASSES.map(String::from).to_vec(),
        vc,
    };
    let reports: Vec<Report> = check::timed("batch", || check::run(d, reader, &q));
    cases
        .iter()
        .map(|c| {
            let mine: Vec<Report> = reports
                .iter()
                .map(|r| Report {
                    pass: r.pass,
                    refusals: r.refusals.iter().filter(|x| x.file == c.file.0).cloned().collect(),
                    facts: vec![],
                    notes: vec![],
                    summary: String::new(),
                })
                .collect();
            judge(c, mine)
        })
        .collect()
}

/// A wrong library behind a right `main`, for each pass (chk11 note): the
/// build goes through `check::check_program` and must refuse what the
/// library alone is refused for, in whichever pass refuses it. The last
/// pair is the same file name in two folders: wrong behind A, right behind
/// B — B builds although A/bshared.gab stands wrong in the tree.
fn buildcheck(d: &Doc, reader: &Arc<Reader>) -> bool {
    const CASES: [(&str, Option<&str>); 13] = [
        ("sem", Some("sem")),
        ("bor", Some("bor")),
        ("sig", Some("sig")),
        ("rules", Some("rules")),
        ("cost", Some("cost")),
        ("hold", Some("hold")),
        ("bnd", Some("bnd")),
        ("hand", Some("hand")),
        ("auth", Some("auth")),
        ("vc", Some("vc")),
        ("baseA", Some("sem")),
        ("baseB", None),
        ("ambig", Some("sem")),
    ];
    let mut good = true;
    for (case, pass) in CASES {
        let path = format!("{FOLDER}buildcheck/{case}/main.gab");
        let checked = check::check_program(d, reader, &[(path.clone(), read(&path))], &Flags::default());
        let bad = check::reached_refusals(&checked);
        let (ok, line) = match pass {
            Some(p) => {
                let ok = bad.iter().any(|l| l.starts_with(&format!("{p} ")));
                let line = if ok { format!("buildcheck {case}: refused by {p}") } else { format!("buildcheck {case}: ACCEPTED although the library is wrong; reached: {}", bad.join(" | ")) };
                (ok, line)
            }
            None => {
                let ok = bad.is_empty();
                let line = if ok { format!("buildcheck {case}: builds") } else { format!("buildcheck {case}: REFUSED although only its own library stands behind it: {}", bad.join(" | ")) };
                (ok, line)
            }
        };
        println!("{line}");
        good &= ok;
    }
    good
}

/// Crates (21.5): each command in a process of its own, for a process reads one crate.
fn crates() -> bool {
    let bin = std::path::Path::new("prototype/emit-out/crates");
    let run = |args: &[&str]| {
        let mut c = std::process::Command::new(std::env::current_exe().expect("its own path"));
        let out = c.args(args).output().expect("a run");
        (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
    };
    let mut good = true;
    let mut say = |what: &str, ok: bool, text: &str| {
        println!("crate {what}: {}", if ok { "as expected".to_string() } else { format!("WRONG: {text}") });
        good &= ok;
    };
    for p in ["app/crates/tallies", "app/crates/report", "app"] {
        let (ok, text) = run(&["check", &format!("{FOLDER}crates/{p}")]);
        say(&format!("check {p}"), ok, &text);
    }
    let app = format!("{FOLDER}crates/app");
    let ends = |name: &str| std::process::Command::new(bin.join(name)).status().ok().and_then(|s| s.code());
    // Without the flag, then with it: the two programs, their dependencies and what `when` chooses.
    for (flags, code) in [(vec![], 0), (vec!["--flag", "trace"], 40)] {
        let to = bin.to_string_lossy().into_owned();
        let (ok, text) = run(&[vec!["build", &app, "-o", &to], flags.clone()].concat());
        let codes = (ends("main"), ends("tool"));
        say(&format!("build app {}", flags.join(" ")), ok && codes == (Some(code), Some(7)), &format!("{codes:?} {text}"));
    }
    let flags = format!("{FOLDER}crates/flags");
    for (on, code) in [(vec![], 21), (vec!["--flag", "trace"], 24), (vec!["--flag", "deep"], 21), (vec!["--flag", "trace", "--flag", "deep"], 164)] {
        let to = bin.join("flags").to_string_lossy().into_owned();
        let (ok, text) = run(&[vec!["build", &flags, "-o", &to], on.clone()].concat());
        say(&format!("build flags {}", on.join(" ")), ok && ends("flags") == Some(code), &format!("{:?} {text}", ends("flags")));
    }
    for (p, name) in [
        ("wrongflag", "declaration-argument: the crate file lists no flag"),
        ("wrongprivate", "access-private"),
        ("wronguser", "name-unknown: use shelf"),
        ("wrongargument", "declaration-argument: `crate` knows no `warnings`"),
        ("wrongtwo", "declaration-argument: a crate file holds one"),
        ("wrongcycle", "declaration-cycle"),
        ("wrongstd", "name-twice"),
        ("wronglanguage", "name-twice"),
        ("wrongpath", "name-unknown: `a.b` is no name"),
        ("wrongeffort", "declaration-argument: the efforts"),
        ("wrongpolicy", "declaration-argument: a policy"),
        ("wronglayout", "declaration-argument: the crate file lists no flag"),
        // Two types of one name, and one of a library with two sets of flags.
        ("wrongtype", "type-mismatch"),
        ("wrongflags", "type-mismatch"),
        ("wrongdeep", "access-private"),
        ("wrongimplement", "tool-model"),
    ] {
        let (ok, text) = run(&["check", &format!("{FOLDER}crates/{p}")]);
        say(p, !ok && text.contains(name), &text);
    }
    good
}

/// The refusals of the table that neither a test nor an example of the document provokes.
fn without_test<'a>(d: &'a Doc, met: &BTreeSet<Name>) -> (usize, Vec<&'a str>) {
    let (table, _) = d.marked("refusals").expect("the table of the refusals");
    let all = rx(r"(?m)^\| `([a-z0-9-]+)`").all(table);
    (all.len(), all.iter().map(|c| c.g(1)).filter(|n| !met.contains(n)).collect())
}

/// Files per shared checked program, and the batches that run at once. Four
/// batches of forty-eight at once keep the whole test run bounded; a batch
/// re-analyses the standard library, so batches are as large as memory allows.
const BATCH: usize = 48;
const WORKERS: usize = 4;

pub fn run(d: &Doc, reader: &Arc<Reader>, asked: &[String]) -> bool {
    // A thread for each batch: the expressions of a batch live as long as its thread.
    // The largest files come first, and the outcomes stand in the order of the files.
    let orig: Vec<Case> = cases(asked);
    let mut all: Vec<(usize, Case)> = orig.iter().cloned().enumerate().collect();
    all.sort_by_key(|(_, c)| std::cmp::Reverse(c.file.1.len()));
    let batches: Vec<Vec<(usize, Case)>> = all.chunks(BATCH).map(|b| b.to_vec()).collect();
    let files = || {
        let mut done: Vec<(usize, Outcome)> = work::each_of(WORKERS, batches, |batch| {
            std::thread::scope(|s| {
                let own = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || {
                    let cases: Vec<Case> = batch.iter().map(|(_, c)| Case { file: c.file.clone(), wrong: c.wrong }).collect();
                    check_batch(d, reader, &cases)
                        .into_iter()
                        .zip(batch.iter().map(|(i, _)| *i))
                        .map(|(o, i)| (i, o))
                        .collect::<Vec<_>>()
                });
                own.expect("a thread").join().expect("a batch that ends")
            })
        })
        .into_iter()
        .flatten()
        .collect();
        done.sort_by_key(|x| x.0);
        // A file shares its batch's program, so a batchmate can change what it
        // shows (a name it also declares, a call it also answers). Any file
        // whose batch outcome is not good is checked again by itself, and
        // that outcome stands.
        let alones: Vec<usize> = done.iter().filter(|(_, o)| !o.good).map(|(i, _)| *i).collect();
        if !alones.is_empty() {
            let redone: Vec<(usize, Outcome)> = work::each_of(WORKERS, alones, |i| {
                std::thread::scope(|s| {
                    let own = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || {
                        check_batch(d, reader, std::slice::from_ref(&orig[i])).into_iter().next().unwrap()
                    });
                    (i, own.expect("a thread").join().expect("a file that ends"))
                })
            });
            for (i, o) in redone {
                done[i].1 = o;
            }
        }
        done.into_iter().map(|x| x.1).collect::<Vec<Outcome>>()
    };
    // The refusals of the forms of the machine need a thread for as long as all the files together.
    let (done, stage) = std::thread::scope(|s| {
        let stage = asked.is_empty().then(|| {
            let own = std::thread::Builder::new().stack_size(256 << 20);
            own.spawn_scoped(s, crate::stage::examples::refusals).expect("a thread")
        });
        (files(), stage.map(|t| t.join().expect("the refusals")).unwrap_or_default())
    });
    done.iter().flat_map(|o| &o.lines).for_each(|l| println!("{l}"));
    let good = done.iter().all(|o| o.good) && (asked.is_empty() && { let b = buildcheck(d, reader); crates() && b } || !asked.is_empty());
    if asked.is_empty() {
        let mut met: BTreeSet<Name> = done.iter().flat_map(|o| o.met.iter().copied()).collect();
        met.extend(expect::of_document(&d.text).iter().map(|m| m.name));
        met.extend(crate::pass::programs::SHOWN);
        let (n, mut without) = without_test(d, &met);
        without.retain(|x| !stage.contains(&x[..]));
        println!("{} of {n} refusals have a test; not: {}", n - without.len(), without.join(" "));
    }
    println!("tests: {} files, {}", done.len(), if good { "all as announced" } else { "NOT ALL AS ANNOUNCED" });
    good
}
