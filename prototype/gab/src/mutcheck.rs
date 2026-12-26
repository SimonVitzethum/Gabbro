//! `gab mutate-check`: measure whether our tests and fuzzers notice when one checker
//! refusal place (see mutate.rs) is switched off.
//!   mutate-check list                      the places: id, area, file:line, code
//!   mutate-check cover                     phase A: which place fires on which test file
//!   mutate-check mutate [lo hi]            phase B: per place, mute it and re-run its test files
//!   mutate-check fuzz [seed]               phase C: which places fire under small fuzzer budgets
//! Cover and mutate print TSV lines; the caller keeps them. Phase B proves "seen by a test
//! file" by an announced refusal going missing under the mute, phase C records firing.
use crate::base::doc::{read, Doc};
use crate::base::rx::rx;
use crate::base::tree::Reader;
use crate::check::{self, File, Request};
use crate::expect;
use crate::mutate;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const FOLDER: &str = "prototype/tests/";
const PASSES: [&str; 10] = ["sem", "bor", "sig", "rules", "cost", "hold", "bnd", "hand", "auth", "vc"];

fn test_files() -> Vec<File> {
    let all = std::fs::read_dir(FOLDER).expect("the folder of the tests").flatten();
    let mut names: Vec<String> = all.map(|e| e.file_name().into_string().expect("a name")).collect();
    names.sort();
    let is_test = |n: &String| rx(r"(neg\w*|text67|bits|prio)\.gab").full(n).is_some();
    names.retain(|n| is_test(n));
    names.into_iter().map(|n| (n.clone(), read(format!("{FOLDER}{n}")))).collect()
}

/// Check one batch of test files; returns per file the refinement names that went missing
/// and the set of (site, refusal-name) pairs that fired on a line the file announces.
fn run_batch(d: &Doc, reader: &Arc<Reader>, batch: &[File]) -> Vec<(String, BTreeSet<String>, BTreeSet<(u32, String)>)> {
    let q = Request {
        files: batch.to_vec(),
        passes: PASSES.map(String::from).to_vec(),
        vc: crate::vc::Flags { files_only: true, threads: 2, ..Default::default() },
    };
    let reports = check::run(d, reader, &q);
    batch.iter().map(|f| {
        let mine: Vec<crate::pass::Report> = reports.iter().map(|r| crate::pass::Report {
            pass: r.pass,
            refusals: r.refusals.iter().filter(|x| &x.file.to_string() == &f.0).cloned().collect(),
            facts: vec![],
            notes: vec![],
            summary: String::new(),
        }).collect();
        let marks = expect::of_file(f);
        let v = expect::judge(&mine, &marks);
        let missing: BTreeSet<String> = v.missed.iter().map(|m| m.name.to_string()).collect();
        let announced: BTreeSet<String> = marks.iter().map(|m| m.name.to_string()).collect();
        let mut fired = BTreeSet::new();
        for r in mine.iter().flat_map(|r| &r.refusals) {
            if r.site != 0 && announced.contains(&r.name.to_string()) {
                fired.insert((r.site, r.name.to_string()));
            }
        }
        (f.0.clone(), missing, fired)
    }).collect()
}

fn batches(files: &[File]) -> Vec<Vec<File>> {
    files.chunks(12).map(|c| c.to_vec()).collect()
}

fn cover(d: &Doc, reader: &Arc<Reader>) -> BTreeMap<u32, BTreeSet<String>> {
    let mut by_site: BTreeMap<u32, BTreeSet<String>> = BTreeMap::new();
    for batch in batches(&test_files()) {
        for (name, _missing, fired) in run_batch(d, reader, &batch) {
            for (site, _code) in fired {
                by_site.entry(site).or_default().insert(name.clone());
            }
        }
    }
    by_site
}

pub fn run(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let phase = args.first().map(String::as_str).unwrap_or("list");
    match phase {
        "list" => {
            for s in mutate::SITES {
                println!("{}\t{}\t{}:{}\t{}", s.id, s.area, s.file, s.line, s.code);
            }
            println!("{} places", mutate::SITES.len());
            true
        }
        "cover1" => {
            let name = args.get(1).expect("a test file name");
            let base = name.rsplit('/').next().unwrap().to_string();
            let text = if name.contains('/') { read(name) } else { read(&format!("{FOLDER}{name}")) };
            for (n, missing, fired) in run_batch(d, reader, &[(base, text)]) {
                for (site, code) in &fired {
                    let s = mutate::SITES.iter().find(|s| s.id == *site).expect("site");
                    println!("{site}\t{}\t{}:{}:{}:{}", code, s.area, s.file, s.line, s.code);
                }
                println!("{n}\tmissing={}", missing.iter().cloned().collect::<Vec<_>>().join("+"));
            }
            true
        }
        "cover" => {
            let by_site = cover(d, reader);
            for s in mutate::SITES {
                match by_site.get(&s.id) {
                    Some(fs) => println!("{}\tCOVER\t{}", s.id, fs.iter().cloned().collect::<Vec<_>>().join(",")),
                    None => println!("{}\tUNSEEN", s.id),
                }
            }
            true
        }
        "mutate" => {
            let lo: u32 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(1);
            let hi: u32 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(u32::MAX);
            let by_site = cover(d, reader);
            let all = test_files();
            let by_name: BTreeMap<String, File> = all.iter().cloned().map(|f| (f.0.clone(), f)).collect();
            for s in mutate::SITES.iter().filter(|s| s.id >= lo && s.id <= hi) {
                let Some(fs) = by_site.get(&s.id) else {
                    println!("{}\tNOFIRE", s.id);
                    continue;
                };
                let batch: Vec<File> = fs.iter().filter_map(|n| by_name.get(n).cloned()).collect();
                mutate::set_mute(s.id);
                let mut seen = false;
                for (name, missing, _f) in run_batch(d, reader, &batch) {
                    if !missing.is_empty() {
                        seen = true;
                        println!("{}\tSEEN\t{}:missing={}", s.id, name, missing.iter().cloned().collect::<Vec<_>>().join("+"));
                    }
                }
                mutate::set_mute(0);
                if !seen {
                    println!("{}\tSURVIVES\t{}", s.id, fs.iter().cloned().collect::<Vec<_>>().join(","));
                }
            }
            true
        }
        "fuzz" => {
            let seed: u64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(424242);
            let budget: usize = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(2000);
            let mut seen: BTreeSet<u32> = BTreeSet::new();
            let mut go = |label: &str, f: &mut dyn FnMut()| {
                mutate::take_fired();
                f();
                let fired = mutate::take_fired();
                for id in &fired { seen.insert(*id); }
                println!("{label}\tfired={}", fired.len());
            };
            go("borrow-fuzz", &mut || { crate::borfuzz::run(d, reader, seed, budget); });
            go("loan-fuzz", &mut || { crate::loanfuzz::run(d, reader, seed, budget); });
            go("flow-fuzz", &mut || { crate::flowfuzz::run(d, reader, seed, budget); });
            go("uninit-fuzz", &mut || { crate::uninitfuzz::run(d, reader, seed, budget); });
            go("race-fuzz", &mut || { crate::racefuzz::run(d, reader, seed, budget / 2); });
            go("cond-fuzz", &mut || { crate::condfuzz::run(d, reader, seed, budget / 10, 0); });
            for id in &seen {
                println!("{id}\tFUZZFIRED");
            }
            true
        }
        _ => {
            println!("mutate-check list|cover|mutate [lo hi]|fuzz [seed budget]");
            false
        }
    }
}
