//! `gab header-run <manifest>` and `gab gen-texts <seed> <first> <n> <dir>`:
//! the runner of the header mutation tool (see `headermut.py` beside the
//! scratch folder). The manifest is TSV, one mutant per line:
//! id, kind, item, judge, group, orig_name, mutant_name, mutant_path, orig_path, evidence, decl
//! `judge` is `marks` (a test file: refused is an unannounced refusal of the
//! mutant file) or `base` (the unmutated file is checked beside it and
//! refused is a refusal the mutant adds). `group` is the `Doc.files` key of
//! the file whose block stands in the document, `-` for files outside it.
//! Results are TSV: id, verdict, extra count, first extra refusal.
use crate::base::doc::{read, Doc};
use crate::base::tree::Reader;
use crate::check::{self, File, Request};
use crate::expect;
use crate::pass::Report;
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const PASSES: [&str; 10] = ["sem", "bor", "sig", "rules", "cost", "hold", "bnd", "hand", "auth", "vc"];

#[derive(Clone)]
struct Mutant {
    id: String,
    kind: String,
    judge: String,
    group: String,
    orig_name: String,
    mutant_name: String,
    mutant_path: String,
    orig_path: String,
}

type Counts = BTreeMap<(String, String, usize, String), usize>;

fn counts(reports: &[Report]) -> Counts {
    let mut c: Counts = BTreeMap::new();
    for r in reports {
        for x in &r.refusals {
            *c.entry((r.pass.to_string(), x.file.to_string(), x.line, x.name.to_string())).or_default() += 1;
        }
    }
    c
}

fn extras(base: &Counts, mine: &Counts) -> Vec<(String, String, usize, String)> {
    let mut out = vec![];
    for (k, n) in mine {
        if *n > base.get(k).copied().unwrap_or(0) {
            out.push(k.clone());
        }
    }
    out
}

/// The document with one file's own block taken out, so the mutant of that
/// file stands alone instead of beside its original.
fn filtered(d: &Doc, group: &str) -> Doc {
    let head = format!("// {group}\n");
    Doc {
        text: d.text.clone(),
        files: d.files.clone(),
        blocks: d
            .blocks
            .iter()
            .filter(|b| group == "-" || !b.text.starts_with(&head))
            .map(|b| crate::base::doc::Block { tag: b.tag.clone(), text: b.text.clone(), line: b.line })
            .collect(),
        problems: vec![],
    }
}

fn vc_kind(kind: &str) -> bool {
    matches!(kind, "requires" | "ensures" | "invariant" | "bound")
}

fn run_one(d: &Doc, reader: &Arc<Reader>, group: &str, file: File, vc: bool) -> Vec<Report> {
    let own = filtered(d, group);
    let passes: Vec<String> = if vc {
        PASSES.map(String::from).to_vec()
    } else {
        PASSES.iter().filter(|p| **p != "vc").map(|p| p.to_string()).collect()
    };
    let q = Request {
        files: vec![file],
        passes,
        vc: crate::vc::Flags { files_only: true, threads: 1, ..Default::default() },
    };
    check::run(&own, reader, &q)
}

pub fn run(d: &Doc, reader: &Arc<Reader>, args: &[&str]) -> bool {
    let phase = args.first().copied().unwrap_or("header-run");
    if phase == "gen-texts" {
        let seed: u64 = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(1);
        let first: usize = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(0);
        let n: usize = args.get(3).and_then(|x| x.parse().ok()).unwrap_or(10);
        let dir = args.get(4).copied().unwrap_or("prototype/gen");
        let _ = std::fs::create_dir_all(dir);
        for (i, (text, _flags)) in crate::frontfuzz::gen_texts(seed, first, n).iter().enumerate() {
            let name = format!("gen{seed}_{}.gab", first + i);
            if std::fs::write(format!("{dir}/{name}"), text).is_err() {
                return false;
            }
        }
        println!("gen-texts: {n} files in {dir}");
        return true;
    }
    let manifest = args.get(1).copied().unwrap_or("prototype/tests/chk9/manifest.tsv");
    let workers: usize = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(4).max(1);
    let mut mutants: Vec<Mutant> = vec![];
    for line in read(manifest).lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 11 || f[0].starts_with('#') {
            continue;
        }
        mutants.push(Mutant {
            id: f[0].into(),
            kind: f[1].into(),
            judge: f[3].into(),
            group: f[4].into(),
            orig_name: f[5].into(),
            mutant_name: f[6].into(),
            mutant_path: f[7].into(),
            orig_path: f[8].into(),
        });
    }
    // Baselines for the `base` mutants, once per original file.
    let origs: Vec<(String, String, String, bool)> = {
        let mut seen: Vec<(String, String, String, bool)> = vec![];
        for m in &mutants {
            let key = (m.orig_path.clone(), m.group.clone(), m.orig_name.clone(), vc_kind(&m.kind));
            if !seen.contains(&key) {
                seen.push(key);
            }
        }
        seen
    };
    let base_of: Arc<Mutex<HashMap<String, (Counts, bool)>>> = Arc::new(Mutex::new(HashMap::new()));
    let next_orig = Arc::new(AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            let (d, reader, origs, base_of, next_orig) = (d, reader, &origs, &base_of, &next_orig);
            scope.spawn(move || loop {
                let i = next_orig.fetch_add(1, Ordering::Relaxed);
                if i >= origs.len() {
                    break;
                }
                let (path, group, name, vc) = &origs[i];
                let text = read(path);
                let reports = run_one(d, reader, group, (name.clone(), text), *vc);
                let refused_in_file = reports.iter().flat_map(|r| &r.refusals).any(|r| &r.file.to_string() == name);
                base_of.lock().expect("a lock").insert(format!("{path}|{vc}"), (counts(&reports), refused_in_file));
            });
        }
    });
    let next = Arc::new(AtomicUsize::new(0));
    let out: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(vec![]));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            let (d, reader, mutants, base_of, next, out) = (d, reader, &mutants, &base_of, &next, &out);
            scope.spawn(move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(m) = mutants.get(i) else { break };
                let text = read(&m.mutant_path);
                let reports = run_one(d, reader, &m.group, (m.mutant_name.clone(), text.clone()), vc_kind(&m.kind));
                let (verdict, extra, first) = {
                    // Every mutant is judged against its own file unmutated:
                    // refused is a refusal the mutant adds over that baseline
                    // (for a test file the baseline refusals are the announced
                    // ones, so a refusal that stands as announced is no
                    // acceptance and a mark gone missing is a change).
                    let bases = base_of.lock().expect("a lock");
                    let Some((base, _)) = bases.get(&format!("{}|{}", m.orig_path, vc_kind(&m.kind))) else {
                        ("baseline-refused", 0, String::new());
                        continue;
                    };
                    let mine = counts(&reports);
                    let ex = extras(base, &mine);
                    let f = ex.first().map(|(p, file, line, name)| format!("{p}:{file}:{line}:{name}")).unwrap_or_default();
                    let bt: usize = base.values().sum();
                    let mt: usize = mine.values().sum();
                    (if ex.is_empty() { "accepted" } else { "refused" }, ex.len(), format!("{f}\t{bt}\t{mt}"))
                };
                out.lock().expect("a lock").push(format!("{}\t{}\t{}\t{}", m.id, verdict, extra, first));
            });
        }
    });
    let mut lines = out.lock().expect("a lock").clone();
    lines.sort();
    for l in &lines {
        println!("{l}");
    }
    println!("header-run: {} mutants", lines.len());
    true
}
