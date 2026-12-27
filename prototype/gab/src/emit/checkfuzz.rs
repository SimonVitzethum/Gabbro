//! run-check-fuzz: random programs the checker accepts (from the borrow, flow,
//! condition and stack generators), compiled in batches with and without
//! `--check` and run on the same inputs. Exit, output and traps must agree: a
//! check that fires, a crash, or a difference in an accepted program is a
//! finding against the checker or the compiler, printed with its program.
//! Programs `vc` refuses (only `sem`/`bor`/`rules` accepted) are not findings
//! however they run: their traps and crashes are the refusal made visible and
//! counted apart, as in run-fuzz. The loan generator is probed for the planted
//! checker errors (`GAB_PLANT_LOAN=1..6`): programs accepted only under a
//! plant are compiled and run to see whether the plant shows in a real run.

use crate::base::doc::Doc;
use crate::base::tree::Reader;
use std::sync::Arc;

const BATCH: usize = 40;

fn build_run(d: &Doc, reader: &Arc<Reader>, path: &str, check: bool, stem: &str) -> Result<(i32, String), String> {
    let cli = super::driver::Cli {
        simulated_machine: false,
        files: vec![path.to_string()],
        target: super::cx::Target::X86,
        out: None,
        check,
        unchecked: true,
        refused_too: true,
        gpu: false,
        opt: true,
        sanitize: None,
        after: vec![],
    };
    let Some((s, pp, _proved_checks, _facts)) = super::driver::load_checked_pub(d, reader, &cli) else {
        return Err("load failed".to_string());
    };
    let (mut cx, _notes) = super::driver::build_for_fuzz(s, pp, &cli);
    cx.finish();
    if !cx.errors.is_empty() {
        return Err(cx.errors[0].clone());
    }
    let ll = super::driver::assemble_pub(&mut cx);
    let exe = super::driver::compile_exe_pub(&ll, stem)?;
    Ok(super::driver::run_process_pub(&exe, 25))
}

/// vc verdicts per program of a rendered batch, by line range.
fn vc_accepted(d: &Doc, reader: &Arc<Reader>, fname: &str, text: &str, ranges: &[(usize, usize)]) -> Vec<bool> {
    let files = vec![(fname.to_string(), text.to_string())];
    let s = crate::sem::top::check(crate::sem::source::sources(d, &files), reader);
    let flags = crate::vc::Flags { files_only: true, threads: 4, ..Default::default() };
    let rep = crate::vc::run(&s, &flags);
    let mut ok = vec![true; ranges.len()];
    for r in &rep.refusals {
        if r.file.to_string() == fname {
            for (i, (a, b)) in ranges.iter().enumerate() {
                if r.line >= *a && r.line <= *b {
                    ok[i] = false;
                }
            }
        }
    }
    ok
}

struct Stats {
    generated: usize,
    accepted: usize,
    vc_refused: usize,
    unharnessed: usize,
    not_translated: usize,
    ran: usize,
    findings: usize,
    checker_holes: usize,
    vc_traps: usize,
}

impl Stats {
    fn new() -> Stats {
        Stats { generated: 0, accepted: 0, vc_refused: 0, unharnessed: 0, not_translated: 0, ran: 0, findings: 0, checker_holes: 0, vc_traps: 0 }
    }
    fn line(&self, source: &str, seed: u64, count: usize) {
        println!(
            "run-check-fuzz {source} SEED {seed} N {count}: {} generated, {} accepted, {} of them refused by vc, {} unharnessed, {} batches not translated, {} batches executed, {} findings ({} interpreter-condemned checker holes), {} --check traps in vc-refused programs",
            self.generated, self.accepted, self.vc_refused, self.unharnessed, self.not_translated, self.ran, self.findings, self.checker_holes, self.vc_traps
        );
    }
}

/// Compile one batch plain and checked, execute both, compare. `ranges` maps
/// batch-local program indices to their line ranges in `text`; `vc_ok` gates
/// what counts as a finding. Returns the number of findings in this batch.
#[allow(clippy::too_many_arguments)]
fn run_one_batch(
    d: &Doc,
    reader: &Arc<Reader>,
    source: &str,
    batch_id: usize,
    text: &str,
    fname: &str,
    ranges: &[(usize, usize)],
    vc_ok: &[bool],
    condemned: &[bool],
    call_progs: &[usize],
    prog_texts: &[String],
    st: &mut Stats,
) -> (usize, bool) {
    let dir = super::driver::out_dir_pub();
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join(fname);
    if std::fs::write(&path, text).is_err() {
        return (0, false);
    }
    let path_s = path.to_string_lossy().into_owned();
    let stem = format!("checkfuzz-{source}-{batch_id}");
    let checked = build_run(d, reader, &path_s, true, &format!("{stem}c"));
    let plain = build_run(d, reader, &path_s, false, &format!("{stem}p"));
    let mut findings_here = 0usize;
    let report = |note: &str, line: Option<usize>, prog: Option<usize>, st: &mut Stats, findings_here: &mut usize| {
        *findings_here += 1;
        st.findings += 1;
        println!("finding {source} batch {batch_id}: {note}");
        let which = prog.or_else(|| line.and_then(|l| ranges.iter().position(|(a, b)| l >= *a && l <= *b)));
        match which {
            Some(i) => {
                let hole = condemned.get(i).copied().unwrap_or(false);
                if hole {
                    st.checker_holes += 1;
                }
                println!("program {i} (vc accepted: {}, interpreter condemns: {}):\n{}", vc_ok.get(i).copied().unwrap_or(false), hole, prog_texts[i]);
            }
            None => println!("whole batch kept at {path_s}"),
        }
    };
    match (&checked, &plain) {
        (Err(e), Err(e2)) => {
            let _ = (e, e2);
            st.not_translated += 1;
        }
        (Err(e), Ok(_)) => {
            if e.starts_with("not translated") {
                st.not_translated += 1;
            } else {
                report(&format!("--check build: {e}"), None, None, st, &mut findings_here);
            }
        }
        (Ok(_), Err(e)) => {
            if e.starts_with("not translated") {
                st.not_translated += 1;
            } else {
                report(&format!("plain build: {e}"), None, None, st, &mut findings_here);
            }
        }
        (Ok((c1, o1)), Ok((c2, o2))) => {
            st.ran += 1;
            let trap_line = |o: &str| -> Option<usize> {
                // Trap messages read `file:line: what`.
                for tok in o.split_whitespace() {
                    let tok = tok.trim_end_matches(':');
                    if let Some((f, rest)) = tok.rsplit_once(':') {
                        if f.ends_with(".gab") {
                            if let Ok(l) = rest.parse::<usize>() {
                                return Some(l);
                            }
                        }
                    }
                }
                None
            };
            if *c1 == 124 || *c2 == 124 {
                report(&format!("timeout (check {c1}, plain {c2})"), None, None, st, &mut findings_here);
            } else if *c1 >= 128 || *c2 >= 128 {
                // A crash in a program vc refuses is the refusal made visible
                // (the plain build may equally die there), counted apart: only
                // accepted programs are findings.
                let line = trap_line(o1);
                let prog = line
                    .and_then(|l| ranges.iter().position(|(a, b)| l >= *a && l <= *b))
                    .or_else(|| {
                        let a: Vec<&str> = o1.lines().collect();
                        let b: Vec<&str> = o2.lines().collect();
                        (0..a.len().max(b.len()))
                            .find(|&i| a.get(i) != b.get(i))
                            .and_then(|i| call_progs.get(i).copied())
                    });
                if prog.map_or(true, |i| vc_ok.get(i).copied().unwrap_or(false)) {
                    report(&format!("crash (check exits {c1}, plain exits {c2}); output: {}", o1.trim()), line, prog, st, &mut findings_here);
                } else {
                    st.vc_traps += 1;
                }
            } else if c1 != c2 || o1 != o2 {
                let line = trap_line(o1);
                // The first checkpoint line where the outputs part names the program.
                let diff_prog = {
                    let a: Vec<&str> = o1.lines().collect();
                    let b: Vec<&str> = o2.lines().collect();
                    let k = (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i));
                    k.and_then(|i| call_progs.get(i).copied())
                };
                let prog = diff_prog.or_else(|| line.and_then(|l| ranges.iter().position(|(a, b)| l >= *a && l <= *b)));
                let gate = prog.map_or(true, |i| vc_ok.get(i).copied().unwrap_or(false));
                if gate {
                    report(
                        &format!("observable difference: --check exits {c1} with {:?}, plain exits {c2} with {:?}", o1.trim(), o2.trim()),
                        line,
                        prog,
                        st,
                        &mut findings_here,
                    );
                } else {
                    st.vc_traps += 1;
                }
            }
        }
    }
    let translated = !(matches!(&plain, Err(e) if e.starts_with("not translated"))
        || matches!(&checked, Err(e) if e.starts_with("not translated")));
    (findings_here, translated)
}

fn main_text(calls: &[String]) -> String {
    // A checkpoint line after every call: the first line where the plain and
    // checked outputs part names the program whose values diverged.
    let mut s = String::from("fn main() -> u8 on start {\n    let mut acc: u64 = 0;\n");
    for c in calls {
        s.push_str(&format!("    acc = acc *% 1000003 +% {c}();\n    files.print(\"{{acc}}\\n\") else return 1;\n"));
    }
    s.push_str("    return 0;\n}\n");
    s
}

// ---- borrow-fuzz ----

fn run_borrow(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> Stats {
    let mut st = Stats::new();
    st.generated = count;
    let dir = super::driver::out_dir_pub();
    let _ = std::fs::create_dir_all(&dir);
    let mut batch_id = 0usize;
    for chunk in (0..count).step_by(BATCH) {
        let n = BATCH.min(count - chunk);
        let progs: Vec<crate::borfuzz::Prog> = (0..n)
            .map(|i| crate::borfuzz::gen_program(seed.wrapping_add(((chunk + i) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
            .collect();
        let (accepted, _) = crate::borfuzz::accepted(d, reader, &progs);
        st.accepted += accepted.iter().filter(|b| **b).count();
        // Rendered prog-only text for the vc gate (same lines as the batch).
        let mut prog_text = crate::borfuzz::PREAMBLE.to_string();
        let mut ranges: Vec<(usize, usize)> = vec![];
        let mut prog_texts: Vec<String> = vec![];
        for (i, p) in progs.iter().enumerate() {
            let rendered = crate::borfuzz::render_fn(p, i);
            let start = prog_text.matches('\n').count() + 1;
            prog_text.push_str(&rendered);
            ranges.push((start, prog_text.matches('\n').count()));
            prog_texts.push(rendered);
        }
        let vc_ok = vc_accepted(d, reader, "borfuzz.gab", &prog_text, &ranges);
        st.vc_refused += (0..n).filter(|&i| accepted[i] && !vc_ok[i]).count();
        let condemned: Vec<bool> = progs.iter().map(|p| !crate::borfuzz::replay(p).is_empty()).collect();
        // Batch text with harnesses for the accepted programs.
        let mut text = String::from("use std.files;\n");
        text.push_str(&prog_text);
        let mut calls: Vec<String> = vec![];
        let mut call_progs: Vec<usize> = vec![];
        for (i, p) in progs.iter().enumerate() {
            if !accepted[i] {
                continue;
            }
            let _ = p;
            call_progs.push(i);
            text.push_str(&format!(
                "fn run_{i}() -> u64 {{\n    let mut spare = fresh_node(9) else return 1;\n    let mut root = fresh_node(3) else return 1;\n    let mut reserved = List.create::[&Node](1) else return 1;\n    reserved.push(&*spare) else return 1;\n    let mut b = Box(root: root, peek: .none, direct: &*spare, refs: reserved, inner: Inner(peek: .none, deep: .none, plain: 0));\n    let acc = probe_{i}(&mut b) else return 2;\n    return acc;\n}}\n"
            ));
            calls.push(format!("run_{i}"));
        }
        if calls.is_empty() {
            continue;
        }
        text.push_str(&main_text(&calls));
        // Line ranges shift by the one added use line.
        let shifted: Vec<(usize, usize)> = ranges.iter().map(|(a, b)| (a + 1, b + 1)).collect();
        let _ = run_one_batch(d, reader, "borrow", batch_id, &text, &format!("checkfuzz-borrow-{batch_id}.gab"), &shifted, &vc_ok, &condemned, &call_progs, &prog_texts, &mut st);
        batch_id += 1;
    }
    st
}

// ---- flow-fuzz ----

const FLOW_ARGS: &str = r#"    let sx: secret[u64] = secret.new(3);
    let sy: secret[u64] = secret.new(5);
    let sbig: secret[u64] = secret.new(1000000);
    let si: secret[usize] = secret.new(1);
    let hx: secret[u64, .hi] = secret.new(7);
    let ox: secret[u64, .other] = secret.new(11);
    let sb: secret[bool] = secret.new(true);
    let sr0: R = R(s: secret.new(1), p: 2);
    let sr1: R = R(s: secret.new(3), p: 4);
    let sw0: W = W(r: R(s: secret.new(5), p: 6), q: 7);
    let sw1: W = W(r: R(s: secret.new(8), p: 9), q: 10);
    let sa: [4]secret[u64] = [secret.new(1), secret.new(2), secret.new(3), secret.new(4)];
    let pa: [4]u64 = [5, 6, 7, 8];
    let or0: optional[R] = .none;
    let or1: optional[R] = .some(R(s: secret.new(9), p: 10));
    let os0: optional[secret[u64]] = .none;
    let os1: optional[secret[u64]] = .some(secret.new(13));
    let ra0: [2]R = [R(s: secret.new(1), p: 1), R(s: secret.new(2), p: 2)];
    let ra1: [2]R = [R(s: secret.new(3), p: 3), R(s: secret.new(4), p: 4)];
    let uu0: U = .b(17);
    let uu1: U = .a(secret.new(19));
    let ba0: [3]secret[u8] = [secret.new(1), secret.new(2), secret.new(3)];
    let ba1: [3]secret[u8] = [secret.new(4), secret.new(5), secret.new(6)];
"#;

fn run_flow(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> Stats {
    let mut st = Stats::new();
    st.generated = count;
    let mut batch_id = 0usize;
    for chunk in (0..count).step_by(BATCH) {
        let n = BATCH.min(count - chunk);
        let progs: Vec<crate::flowfuzz::Prog> = (0..n)
            .map(|i| crate::flowfuzz::gen_program(seed.wrapping_add(((chunk + i) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
            .collect();
        let (accepted, _) = crate::flowfuzz::accepted(d, reader, &progs);
        st.accepted += accepted.iter().filter(|b| **b).count();
        let mut prog_text = crate::flowfuzz::PREAMBLE.to_string();
        let mut ranges: Vec<(usize, usize)> = vec![];
        let mut prog_texts: Vec<String> = vec![];
        for (i, p) in progs.iter().enumerate() {
            let rendered = crate::flowfuzz::render_fn(p, i);
            let start = prog_text.matches('\n').count() + 1;
            prog_text.push_str(&rendered);
            ranges.push((start, prog_text.matches('\n').count()));
            prog_texts.push(rendered);
        }
        let vc_ok = vc_accepted(d, reader, "flowfuzz.gab", &prog_text, &ranges);
        st.vc_refused += (0..n).filter(|&i| accepted[i] && !vc_ok[i]).count();
        let mut text = String::from("use std.files;\n");
        text.push_str(&prog_text);
        let mut calls: Vec<String> = vec![];
        let mut call_progs: Vec<usize> = vec![];
        for i in 0..n {
            if !accepted[i] {
                continue;
            }
            call_progs.push(i);
            // Questions and reveals are not translated by the emitter yet; a
            // probe that touches one cannot be run compiled. Plain sends are
            // (the channel queue in the runtime).
            let t = &prog_texts[i];
            if [".ask(", ".wait(", "ask_pub"].iter().any(|m| t.contains(m)) {
                st.unharnessed += 1;
                continue;
            }
            text.push_str(&format!(
                "fn run_{i}() -> u64 {{\n{FLOW_ARGS}    let r = probe_{i}(sx, sy, sbig, si, hx, ox, sb, sr0, sr1, sw0, sw1, sa, pa, 3, 2, or0, or1, os0, os1, ra0, ra1, uu0, uu1, &ba0[0 ..< 3], &ba1[0 ..< 3]) else return 1;\n    return r;\n}}\n"
            ));
            calls.push(format!("run_{i}"));
        }
        if calls.is_empty() {
            continue;
        }
        text.push_str(&main_text(&calls));
        let shifted: Vec<(usize, usize)> = ranges.iter().map(|(a, b)| (a + 1, b + 1)).collect();
        let _ = run_one_batch(d, reader, "flow", batch_id, &text, &format!("checkfuzz-flow-{batch_id}.gab"), &shifted, &vc_ok, &[], &call_progs, &prog_texts, &mut st);
        batch_id += 1;
    }
    st
}

// ---- cond-fuzz ----

fn run_cond(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> Stats {
    let mut st = Stats::new();
    st.generated = count;
    let mut batch_id = 0usize;
    let mut start = 0usize;
    while start < count {
        let n = 320.min(count - start);
        let mut progs: Vec<crate::condfuzz::Prog> = Vec::with_capacity(n);
        for i in 0..n {
            let mut p = crate::condfuzz::gen_program(seed, start + i);
            crate::condfuzz::derive_ensures(&mut p, seed);
            progs.push(p);
        }
        let verdicts = crate::condfuzz::check_batch(d, reader, &progs, seed as usize + start);
        let accepted: Vec<bool> = verdicts.iter().map(|v| v.is_empty()).collect();
        st.accepted += accepted.iter().filter(|b| **b).count();
        for chunk in (0..n).step_by(BATCH) {
            let m = BATCH.min(n - chunk);
            let mut text = String::from("use std.files;\ndeclare app: domain(memory: 1 << 20);\n");
            text.push_str(crate::condfuzz::FILE_HEAD);
            let mut ranges: Vec<(usize, usize)> = vec![];
            let mut prog_texts: Vec<String> = vec![];
            let mut calls: Vec<String> = vec![];
            let mut cond_call_progs: Vec<usize> = vec![];
            let mut harness_fns: Vec<String> = vec![];
            for (off, p) in progs[chunk..chunk + m].iter().enumerate() {
                let gi = start + chunk + off;
                let lines = crate::condfuzz::prog_lines(p);
                let ptext = format!("{}\n", lines.join("\n"));
                let l0 = text.matches('\n').count() + 1;
                text.push_str(&ptext);
                ranges.push((l0, l0 + lines.len().saturating_sub(1)));
                prog_texts.push(lines.join("\n"));
                if !accepted[chunk + off] {
                    continue;
                }
                match crate::condfuzz::harness_text(p, seed, gi) {
                    Some((h, skipped)) => {
                        st.unharnessed += skipped;
                        // Entry function names for the calls: hr_<tag>_<f> for each pub non-generic f.
                        // harness_text emits one fn per entry in order; recover names by scanning.
                        for line in h.lines() {
                            if let Some(rest) = line.strip_prefix("fn hr_") {
                                if let Some(name) = rest.split('(').next() {
                                    calls.push(format!("hr_{name}"));
                                    cond_call_progs.push(off);
                                }
                            }
                        }
                        harness_fns.push(h);
                    }
                    None => {
                        st.unharnessed += 1;
                    }
                }
            }
            if calls.is_empty() {
                continue;
            }
            for h in &harness_fns {
                text.push_str(h);
                text.push('\n');
            }
            text.push_str(&main_text(&calls));
            let vc_ok: Vec<bool> = (0..m).map(|i| accepted[chunk + i]).collect();
            let _ = run_one_batch(d, reader, "cond", batch_id, &text, &format!("checkfuzz-cond-{batch_id}.gab"), &ranges, &vc_ok, &[], &cond_call_progs, &prog_texts, &mut st);
            batch_id += 1;
        }
        start += n;
    }
    st
}

// ---- loan plants ----

fn loan_accepted_indices(d: &Doc, reader: &Arc<Reader>, progs: &[crate::loanfuzz::Prog]) -> Vec<usize> {
    let (accepted, _) = crate::loanfuzz::accepted(d, reader, progs);
    accepted.iter().enumerate().filter(|(_, b)| **b).map(|(i, _)| i).collect()
}

fn run_loan_plants(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> usize {
    // Acceptance now (under whatever GAB_PLANT_LOAN the caller set) and, in
    // child processes, under no plant and under each plant 1..=6. A plant is
    // found when a program it lets through is refused without it and its
    // compiled runs show it (trap, crash, or a --check difference).
    let exe = std::env::current_exe().ok();
    let probe = |plant_env: Option<&str>| -> Option<Vec<usize>> {
        let exe = exe.as_ref()?;
        let mut cmd = std::process::Command::new(exe);
        cmd.arg("run-check-fuzz-loanprobe").arg(seed.to_string()).arg(count.to_string());
        cmd.env_remove("GAB_PLANT_LOAN");
        if let Some(v) = plant_env {
            cmd.env("GAB_PLANT_LOAN", v);
        }
        let out = cmd.output().ok()?;
        let text = String::from_utf8_lossy(&out.stdout);
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("accepted:") {
                let idx: Vec<usize> = rest.split(',').filter_map(|x| x.trim().parse().ok()).collect();
                return Some(idx);
            }
        }
        None
    };
    let n = count.min(400);
    let progs: Vec<crate::loanfuzz::Prog> = (0..n)
        .map(|i| crate::loanfuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
        .collect();
    let base_set: std::collections::HashSet<usize> = probe(None).map(|v| v.into_iter().collect()).unwrap_or_default();
    println!("run-check-fuzz loan: {} programs probed, {} accepted without a plant", n, base_set.len());
    let mut found = 0usize;
    for plant in 1..=6u8 {
        let Some(set) = probe(Some(&plant.to_string())) else {
            println!("run-check-fuzz loan plant {plant}: probe failed");
            continue;
        };
        let extra: Vec<usize> = set.iter().copied().filter(|i| !base_set.contains(i)).collect();
        if extra.is_empty() {
            println!("run-check-fuzz loan plant {plant}: no extra accepted programs in {n}");
            continue;
        }
        // Compile the extra-accepted programs (best-effort harness: their own
        // probe functions over a dummy queue) and look for a showing.
        let showing = loan_extra_showing(d, reader, &progs, &extra, plant);
        match showing {
            Some(note) => {
                found += 1;
                println!("run-check-fuzz loan plant {plant}: FOUND ({note})");
            }
            None => println!("run-check-fuzz loan plant {plant}: {} extra accepted, none showed in compiled runs (not translated or unobservable)", extra.len()),
        }
    }
    let _ = (d, reader);
    found
}

fn loan_extra_showing(d: &Doc, reader: &Arc<Reader>, progs: &[crate::loanfuzz::Prog], extra: &[usize], plant: u8) -> Option<String> {
    // Render the extra programs with their batch indices and try to build
    // and run them. The harness needs a queue and lent views; if the
    // compiler refuses them, the plant does not show in compiled runs here.
    let mut text = String::from("use std.files;\n");
    text.push_str(crate::loanfuzz::PREAMBLE);
    let mut ranges: Vec<(usize, usize)> = vec![];
    let mut texts: Vec<String> = vec![];
    for (k, &gi) in extra.iter().enumerate() {
        let rendered = crate::loanfuzz::render_fn(&progs[gi], k);
        let l0 = text.matches('\n').count() + 1;
        text.push_str(&rendered);
        ranges.push((l0, text.matches('\n').count()));
        texts.push(rendered);
    }
    let _ = (ranges, texts);
    let dir = super::driver::out_dir_pub();
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join("checkfuzz-loan-plant.gab");
    std::fs::write(&path, &text).ok()?;
    let path_s = path.to_string_lossy().into_owned();
    let checked = build_run(d, reader, &path_s, true, "checkfuzz-loan-plant-c");
    let plain = build_run(d, reader, &path_s, false, "checkfuzz-loan-plant-p");
    match (&checked, &plain) {
        (Ok((c1, o1)), Ok((c2, o2))) if c1 != c2 || o1 != o2 => Some(format!("plant {plant}: --check exits {c1} with {:?}, plain {c2} with {:?}", o1.trim(), o2.trim())),
        (Ok((c1, _)), Ok((c2, _))) if *c1 >= 128 || *c2 >= 128 => Some(format!("plant {plant}: crash (check {c1}, plain {c2})")),
        _ => None,
    }
}

/// The probe form: print the accepted loan indices for SEED N under the
/// caller's GAB_PLANT_LOAN (unset = no plant).
pub fn loan_probe(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let n = count.min(400);
    let progs: Vec<crate::loanfuzz::Prog> = (0..n)
        .map(|i| crate::loanfuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
        .collect();
    let idx = loan_accepted_indices(d, reader, &progs);
    println!("accepted:{}", idx.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(","));
    true
}

// ---- stack-fuzz (hosted shapes: each text has its own main) ----

fn run_stack(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> Stats {
    let mut st = Stats::new();
    // Generate hosted texts until `count` are accepted (by sem + rules, as
    // stack-fuzz judges), capped at three times that many generated.
    let mut accepted_texts: Vec<(usize, String)> = vec![];
    let mut i = 0usize;
    while accepted_texts.len() < count && i < count.saturating_mul(3).max(count) {
        let end = (i + 250).min(count.saturating_mul(3).max(count));
        let texts: Vec<String> = (i..end).map(|k| crate::stackfuzz::gen_hosted(k, seed)).collect();
        let ok = crate::stackfuzz::hosted_accepted(d, reader, &texts);
        st.generated += texts.len();
        for (k, t) in texts.into_iter().enumerate() {
            if ok[k] && accepted_texts.len() < count {
                accepted_texts.push((i + k, t));
            }
        }
        i = end;
    }
    st.accepted = accepted_texts.len();
    if accepted_texts.is_empty() {
        return st;
    }
    // vc verdicts per accepted program, by its sf<idx>.gab file name.
    let files: Vec<(String, String)> = accepted_texts
        .iter()
        .map(|(idx, t)| (format!("sf{idx}.gab"), t.clone()))
        .collect();
    let s = crate::sem::top::check(crate::sem::source::sources(d, &files), reader);
    let flags = crate::vc::Flags { files_only: true, threads: 4, ..Default::default() };
    let rep = crate::vc::run(&s, &flags);
    let mut vc_ok: Vec<bool> = vec![true; accepted_texts.len()];
    for r in &rep.refusals {
        let f = r.file.to_string();
        if let Some(k) = f.strip_prefix("sf").and_then(|t| t.strip_suffix(".gab")).and_then(|t| t.parse::<usize>().ok()) {
            if let Some(pos) = accepted_texts.iter().position(|(idx, _)| *idx == k) {
                vc_ok[pos] = false;
            }
        }
    }
    st.vc_refused = vc_ok.iter().filter(|b| !**b).count();
    let mut batch_id = 0usize;
    for chunk in accepted_texts.chunks(BATCH) {
        let mut text = String::from("use std.files;\n");
        let mut ranges: Vec<(usize, usize)> = vec![];
        let mut prog_texts: Vec<String> = vec![];
        let mut calls: Vec<String> = vec![];
        let mut call_progs: Vec<usize> = vec![];
        let mut batch_vc: Vec<bool> = vec![];
        for (off, (idx, t)) in chunk.iter().enumerate() {
            let renamed = t.replacen("fn main() -> u8 on start", &format!("fn main{idx}() -> u8 on start"), 1);
            if renamed == *t {
                st.unharnessed += 1;
                continue;
            }
            let pos = accepted_texts.iter().position(|(x, _)| x == idx).unwrap();
            batch_vc.push(vc_ok[pos]);
            let l0 = text.matches('\n').count() + 1;
            text.push_str(&renamed);
            if !renamed.ends_with('\n') {
                text.push('\n');
            }
            ranges.push((l0, text.matches('\n').count()));
            prog_texts.push(t.clone());
            text.push_str(&format!("fn run_{idx}() -> u64 {{ return main{idx}() as u64; }}\n"));
            calls.push(format!("run_{idx}"));
            call_progs.push(off);
        }
        if calls.is_empty() {
            continue;
        }
        text.push_str(&main_text(&calls));
        // Ranges are in the batch text already (the use line is counted in l0 via the initial offset below).
        let (_findings, translated) = run_one_batch(d, reader, "stack", batch_id, &text, &format!("checkfuzz-stack-{batch_id}.gab"), &ranges, &batch_vc, &[], &call_progs, &prog_texts, &mut st);
        if !translated {
            // One text the emitter cannot translate poisons the batch: run
            // each on its own (its main intact) and count the rest.
            for (off, (idx, t)) in chunk.iter().enumerate() {
                let single_vc = vec![batch_vc.get(off).copied().unwrap_or(false)];
                let single_ranges = vec![(1usize, t.matches('\n').count())];
                let _ = run_one_batch(d, reader, "stack", batch_id * 1000 + off, t, &format!("checkfuzz-stack-one-{idx}.gab"), &single_ranges, &single_vc, &[], &[0usize], std::slice::from_ref(t), &mut st);
            }
        }
        batch_id += 1;
    }
    st
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let mut findings = 0usize;
    let st = run_borrow(d, reader, seed, count);
    st.line("borrow", seed, count);
    findings += st.findings;
    let st = run_flow(d, reader, seed, count);
    st.line("flow", seed, count);
    findings += st.findings;
    let st = run_cond(d, reader, seed, count);
    st.line("cond", seed, count);
    findings += st.findings;
    let st = run_stack(d, reader, seed, count);
    st.line("stack", seed, count);
    findings += st.findings;
    let _ = run_loan_plants(d, reader, seed, count);
    findings == 0
}
