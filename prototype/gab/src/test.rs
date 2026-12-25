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
struct Outcome {
    lines: Vec<String>,
    good: bool,
    met: BTreeSet<Name>,
}

/// A text to check, and whether something in it has to be refused although no line says what.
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

fn check_one(d: &Doc, reader: &Arc<Reader>, case: Case) -> Outcome {
    let name = case.file.0.clone();
    let marks = expect::of_file(&case.file);
    let declared = rx(r"(@\w+(\(.*?\))? )?(pub )?(fn|record|layout|union|const|implement|type|interface)\b");
    let accepted = case.file.1.split('\n').filter(|l| declared.begin(l).is_some() && !l.contains(" // ")).count();
    // One thread is enough, except for the files of thousands of small functions.
    let threads = 1 + case.file.1.len() / 50_000;
    let vc = Flags { files_only: true, threads, ..Flags::default() };
    let q = Request { files: vec![case.file], passes: PASSES.map(String::from).to_vec(), vc };
    let mut reports: Vec<Report> = check::timed(&format!("file {name}"), || check::run(d, reader, &q));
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

/// The refusals of the table that neither a test nor an example of the document provokes.
fn without_test<'a>(d: &'a Doc, met: &BTreeSet<Name>) -> (usize, Vec<&'a str>) {
    let (table, _) = d.marked("refusals").expect("the table of the refusals");
    let all = rx(r"(?m)^\| `([a-z0-9-]+)`").all(table);
    (all.len(), all.iter().map(|c| c.g(1)).filter(|n| !met.contains(n)).collect())
}

pub fn run(d: &Doc, reader: &Arc<Reader>, asked: &[String]) -> bool {
    // A thread for each file: the expressions of a file live as long as its thread. A file takes some 500 MB: six at a time stay below 4 GB.
    // The largest file comes first, and the outcomes stand in the order of the files.
    let mut all: Vec<(usize, Case)> = cases(asked).into_iter().enumerate().collect();
    all.sort_by_key(|(_, c)| std::cmp::Reverse(c.file.1.len()));
    let files = || {
        let mut done = work::each_of(6, all, |(i, c)| {
            let o = std::thread::scope(|s| {
                let own = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || check_one(d, reader, c));
                own.expect("a thread").join().expect("a file that ends")
            });
            (i, o)
        });
        done.sort_by_key(|x| x.0);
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
    let good = done.iter().all(|o| o.good);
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
