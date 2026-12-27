//! run-fuzz over the borrow generator: programs the checker accepts (sem, bor, rules and vc
//! over the probe's own lines, as borrow-fuzz judges them) are built with and without
//! `--check`, executed, and compared on what both runs can see: exit, output and traps.
//! The generator's interpreter marks ended memory in its own cells; a compiled program
//! cannot see that (addresses are reused, values copied), so a condemnation the compiled
//! runs do not show is counted apart, not as a finding. A finding is a difference between
//! the two compiled runs, a crash or timeout in either, or emitted code clang refuses.
use super::types::Bind;
use crate::base::doc::Doc;
use crate::base::tree::Reader;
use std::sync::Arc;

const HARNESS: &str = r#"
fn main() -> u8 on start {
    let mut spare = fresh_node(9) else return 1;
    let mut root = fresh_node(3) else return 1;
    let mut reserved = List.create::[&Node](1) else return 1;
    reserved.push(&*spare) else return 1;
    let mut b = Box(root: root, peek: .none, direct: &*spare, refs: reserved, inner: Inner(peek: .none, deep: .none, plain: 0));
    let acc = probe_0(&mut b) else return 2;
    let _ = acc;
    return 0;
}
"#;

/// Is the probe (lines lo..=hi of this file) accepted by sem, bor and rules, and
/// separately by vc? Refusals in the preamble or harness do not count, as in
/// borrow-fuzz. vc loses list-length facts across calls in these programs, so
/// most probes are only base-accepted; those still run, but a `--check` trap in
/// them is the vc refusal made visible, not a finding.
fn probe_accepted(d: &Doc, reader: &Arc<Reader>, base: &str, text: &str, lo: usize, hi: usize) -> (bool, bool) {
    let files = vec![(base.to_string(), text.to_string())];
    let s = crate::sem::top::check(crate::sem::source::sources(d, &files), reader);
    let in_range = |file: &str, line: usize| file == base && (lo..=hi).contains(&line);
    if s.refusals().iter().any(|r| in_range(&r.file.to_string(), r.line)) {
        return (false, false);
    }
    let mut s2 = s.clone();
    if crate::pass::bor::run(&mut s2).refusals.iter().any(|r| in_range(&r.file.to_string(), r.line)) {
        return (false, false);
    }
    let mut s3 = s.clone();
    if crate::pass::rules::run(&mut s3).refusals.iter().any(|r| in_range(&r.file.to_string(), r.line)) {
        return (false, false);
    }
    let flags = crate::vc::Flags { files_only: true, threads: 2, ..Default::default() };
    let rep = crate::vc::run(&s, &flags);
    let vc_ok = !rep.refusals.iter().any(|r| in_range(&r.file.to_string(), r.line));
    (true, vc_ok)
}

fn build_run(d: &Doc, reader: &Arc<Reader>, path: &str, check: bool, stem: &str) -> Result<(i32, String), String> {
    build_run_san(d, reader, path, check, stem, None)
}

fn build_run_san(d: &Doc, reader: &Arc<Reader>, path: &str, check: bool, stem: &str, sanitize: Option<&str>) -> Result<(i32, String), String> {
    build_run_san_stacked(d, reader, path, check, stem, sanitize, false, true, false)
}

/// One build at one optimization level (`opt` false is `-O0`, true is
/// `--release`): the wide fuzzer compares the two against its model.
fn build_run_opt(d: &Doc, reader: &Arc<Reader>, path: &str, stem: &str, opt: bool) -> Result<(i32, String), String> {
    build_run_opt_mode(d, reader, path, stem, opt, false)
}

/// One build at one optimization level, with (`facts`) or without
/// (`--unchecked`) the checker and its facts. The mix and race fuzzers build
/// both ways and compare: a fact the compiler tells LLVM is proved by the
/// checker, so only the checked build can go wrong through it.
fn build_run_opt_mode(d: &Doc, reader: &Arc<Reader>, path: &str, stem: &str, opt: bool, facts: bool) -> Result<(i32, String), String> {
    build_run_san_stacked(d, reader, path, false, stem, None, false, opt, facts)
}

/// A checked `--release` build with its IR handed back: the mix fuzzer reads
/// the range attributes the boundary block's functions carry, which a wrong
/// end, a dropped sign or a branch fact at the entry would falsify whether
/// or not this clang exploits them (the calls inline away, constants and
/// all, so execution alone does not always show a lying attribute).
fn build_run_ll(d: &Doc, reader: &Arc<Reader>, path: &str, stem: &str) -> Result<(String, (i32, String)), String> {
    build_run_san_stacked_ll(d, reader, path, false, stem, None, false, true, true)
}

fn build_run_san_stacked(d: &Doc, reader: &Arc<Reader>, path: &str, check: bool, stem: &str, sanitize: Option<&str>, stacked: bool, opt: bool, facts: bool) -> Result<(i32, String), String> {
    build_run_san_stacked_ll(d, reader, path, check, stem, sanitize, stacked, opt, facts).map(|(_, r)| r)
}

fn build_run_san_stacked_ll(d: &Doc, reader: &Arc<Reader>, path: &str, check: bool, stem: &str, sanitize: Option<&str>, stacked: bool, opt: bool, facts: bool) -> Result<(String, (i32, String)), String> {
    let cli = super::driver::Cli {
        simulated_machine: false,
        files: vec![path.to_string()],
        target: super::cx::Target::X86,
        out: None,
        check,
        unchecked: !facts,
        refused_too: !facts,
        gpu: false,
        opt,
        sanitize: sanitize.map(str::to_string),
        after: vec![],
    };
    let Some((s, pp, proved_checks, loaded_facts)) = super::driver::load_checked_pub(d, reader, &cli) else {
        return Err(if facts { "checked load failed (the checker refuses)".to_string() } else { "load failed".to_string() });
    };
    let (mut cx, _notes) = super::driver::build_for_fuzz_facts(s, pp, proved_checks, loaded_facts, &cli);
    cx.finish();
    if !cx.errors.is_empty() {
        return Err(format!("compiler refuses an accepted program: {}", cx.errors[0]));
    }
    let ll = super::driver::assemble_pub_stacked(&mut cx, stacked);
    let exe = super::driver::compile_exe_pub_opt(&ll, stem, opt)?;
    Ok((ll, super::driver::run_process_pub(&exe, 10)))
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings, mut interp_only, mut vc_refused, mut vc_traps) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let p = crate::borfuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let condemned = crate::borfuzz::replay(&p);
        let mut text = crate::borfuzz::PREAMBLE.to_string();
        text.push_str(&crate::borfuzz::render_fn(&p, 0));
        text.push_str(HARNESS);
        let path = dir.join(format!("fuzz{i}.gab"));
        if std::fs::write(&path, &text).is_err() {
            continue;
        }
        let base = format!("fuzz{i}.gab");
        let probe_start = crate::borfuzz::PREAMBLE.matches('\n').count() + 1;
        let probe_end = probe_start + crate::borfuzz::render_fn(&p, 0).matches('\n').count();
        let (base_ok, vc_ok) = probe_accepted(d, reader, &base, &text, probe_start, probe_end);
        if !base_ok {
            refused += 1;
            continue;
        }
        accepted += 1;
        if !vc_ok {
            vc_refused += 1;
        }
        let path_s = path.to_string_lossy().into_owned();
        let checked = build_run(d, reader, &path_s, true, &format!("fuzz{i}"));
        let plain = build_run(d, reader, &path_s, false, &format!("fuzz{i}p"));
        let mut note: Option<String> = None;
        match (&checked, &plain) {
            (Err(e), _) => note = Some(format!("--check build: {e}")),
            (_, Err(e)) => note = Some(format!("plain build: {e}")),
            (Ok((c1, o1)), Ok((c2, o2))) => {
                ran += 1;
                if *c1 == 124 || *c2 == 124 {
                    note = Some(format!("timeout (check {c1}, plain {c2})"));
                } else if *c1 >= 128 || *c2 >= 128 {
                    note = Some(format!("crash (check exits {c1}, plain exits {c2}); output: {}", o1.trim()));
                } else if c1 != c2 || o1 != o2 {
                    if vc_ok {
                        note = Some(format!(
                            "observable difference: --check exits {c1} with {:?}, plain exits {c2} with {:?}",
                            o1.trim(),
                            o2.trim()
                        ));
                    } else {
                        vc_traps += 1;
                    }
                } else if !condemned.is_empty() {
                    interp_only += 1;
                }
            }
        }
        if let Some(note) = note {
            findings += 1;
            println!("finding fuzz{i}: {note}");
            let shrunk = crate::borfuzz::shrink(d, reader, &p);
            print!("{}", crate::borfuzz::render_fn(&shrunk, 0));
        }
    }
    println!(
        "run-fuzz (borrow): {count} generated, {accepted} accepted by sem/bor/rules ({vc_refused} of them refused by vc), {refused} refused, {ran} executed, {findings} findings, {interp_only} condemned only by the interpreter (not observable), {vc_traps} --check traps in vc-refused programs (the refusal made visible)"
    );
    findings == 0
}

const UNINIT_HARNESS: &str = r#"
fn main() -> u8 on start {
    let mut acc: u32 = 0;
    probe_0(&mut acc, true) else return 2;
    probe_0(&mut acc, false) else return 3;
    return (acc % 251) as u8;
}
"#;

pub fn run_uninit(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings, mut interp_only, mut vc_refused, mut vc_traps) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let p = crate::uninitfuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let condemned = crate::uninitfuzz::replay(&p);
        let mut text = "declare app: domain(memory: 1 << 20);\n".to_string();
        text.push_str(crate::uninitfuzz::PREAMBLE);
        text.push_str(&crate::uninitfuzz::render_fn(&p, 0));
        text.push_str(UNINIT_HARNESS);
        let path = dir.join(format!("uninit{i}.gab"));
        if std::fs::write(&path, &text).is_err() {
            continue;
        }
        let base = format!("uninit{i}.gab");
        let probe_start = crate::uninitfuzz::PREAMBLE.matches('\n').count() + 2;
        let probe_end = probe_start + crate::uninitfuzz::render_fn(&p, 0).matches('\n').count();
        let (base_ok, vc_ok) = probe_accepted(d, reader, &base, &text, probe_start, probe_end);
        if !base_ok {
            refused += 1;
            continue;
        }
        accepted += 1;
        if !vc_ok {
            vc_refused += 1;
        }
        let path_s = path.to_string_lossy().into_owned();
        let checked = build_run(d, reader, &path_s, true, &format!("uninit{i}"));
        let plain = build_run(d, reader, &path_s, false, &format!("uninit{i}p"));
        let mut note: Option<String> = None;
        match (&checked, &plain) {
            (Err(e), _) => note = Some(format!("--check build: {e}")),
            (_, Err(e)) => note = Some(format!("plain build: {e}")),
            (Ok((c1, o1)), Ok((c2, o2))) => {
                ran += 1;
                if *c1 == 124 || *c2 == 124 {
                    note = Some(format!("timeout (check {c1}, plain {c2})"));
                } else if *c1 >= 128 || *c2 >= 128 {
                    note = Some(format!("crash (check exits {c1}, plain exits {c2}); output: {}", o1.trim()));
                } else if c1 != c2 || o1 != o2 {
                    if vc_ok {
                        note = Some(format!(
                            "observable difference: --check exits {c1} with {:?}, plain exits {c2} with {:?}",
                            o1.trim(),
                            o2.trim()
                        ));
                    } else {
                        vc_traps += 1;
                    }
                } else if !condemned.is_empty() {
                    interp_only += 1;
                }
            }
        }
        if let Some(note) = note {
            findings += 1;
            println!("finding uninit{i}: {note}");
            print!("{}", crate::uninitfuzz::render_fn(&p, 0));
        }
    }
    println!(
        "run-uninit-fuzz: {count} generated, {accepted} accepted by sem/bor/rules ({vc_refused} of them refused by vc), {refused} refused, {ran} executed, {findings} findings, {interp_only} condemned only by the interpreter (not observable), {vc_traps} --check traps in vc-refused programs"
    );
    findings == 0
}

/// Compiled front-fuzz: for each generated file, the functions the checker accepts
/// (sem/rules/vc, by line, as front-fuzz judges them) are called for every small
/// input the judge explores (p, n, m; the helpers' `some` stands at its written
/// return 0) and the --check and plain runs are compared on exit and output.
pub fn run_front(d: &Doc, reader: &Arc<Reader>, seed: u64, files: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let texts = crate::frontfuzz::gen_texts(seed, 0, files);
    let (mut accepted, mut refused, mut ran, mut findings) = (0usize, 0usize, 0usize, 0usize);
    for (fi, (ftext, has_out)) in texts.iter().enumerate() {
        let fname = format!("front{fi}.gab");
        // Acceptance per function line, as front-fuzz's part() computes it.
        let q = crate::check::Request {
            files: vec![(fname.clone(), ftext.clone())],
            passes: ["sem", "rules", "vc"].map(String::from).to_vec(),
            vc: crate::vc::Flags { files_only: true, ..Default::default() },
        };
        let reports = crate::check::run(d, reader, &q);
        let mut bad_lines: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut helper_bad = false;
        for r in &reports {
            for x in &r.refusals {
                if x.file.starts_with("front") {
                    if x.line > 40 {
                        helper_bad = true;
                    } else {
                        bad_lines.insert(x.line);
                    }
                }
            }
        }
        if helper_bad {
            refused += 1;
            continue;
        }
        let mut harness = String::from("use std.files;\ndeclare app: domain(memory: 1 << 20);\n");
        harness.push_str(ftext);
        harness.push_str("\nfn main() -> u8 on start {\n    let full: [6]u8 = [1, 2, 3, 4, 5, 6];\n    let mut acc: u64 = 0;\n");
        harness.push_str("    for pv in 0 ..< 2 {\n        let p = pv == 1;\n        for n in 0 ..< 7 {\n            for m in 0 ..< 7 {\n");
        for (k, out) in has_out.iter().enumerate() {
            if bad_lines.contains(&(k + 1)) {
                continue;
            }
            accepted += 1;
            if *out {
                harness.push_str(&format!("                let mut b{k}: [6]u8 = uninit;\n"));
                harness.push_str(&format!("                f{k}(p, n, m, &full, &out b{k});\n"));
                harness.push_str(&format!("                acc +%= 1;\n"));
            } else {
                harness.push_str(&format!("                f{k}(p, n, m, &full);\n"));
            }
        }
        harness.push_str("            }\n        }\n    }\n    files.print(\"{acc}\\n\");\n    return 0;\n}\n");
        let path = dir.join(format!("frontcomp{fi}.gab"));
        if std::fs::write(&path, &harness).is_err() {
            continue;
        }
        let path_s = path.to_string_lossy().into_owned();
        let checked = build_run(d, reader, &path_s, true, &format!("frontcomp{fi}"));
        let plain = build_run(d, reader, &path_s, false, &format!("frontcomp{fi}p"));
        let mut note: Option<String> = None;
        match (&checked, &plain) {
            (Err(e), _) => note = Some(format!("--check build: {e}")),
            (_, Err(e)) => note = Some(format!("plain build: {e}")),
            (Ok((c1, o1)), Ok((c2, o2))) => {
                ran += 1;
                if *c1 == 124 || *c2 == 124 {
                    note = Some(format!("timeout (check {c1}, plain {c2})"));
                } else if *c1 >= 128 || *c2 >= 128 {
                    note = Some(format!("crash (check exits {c1}, plain exits {c2}); output: {}", o1.trim()));
                } else if c1 != c2 || o1 != o2 {
                    note = Some(format!(
                        "observable difference: --check exits {c1} with {:?}, plain exits {c2} with {:?}",
                        o1.trim(),
                        o2.trim()
                    ));
                }
            }
        }
        if let Some(note) = note {
            findings += 1;
            println!("finding front{fi}: {note}");
        }
    }
    println!(
        "run-front-fuzz: {files} files, {accepted} accepted functions executed, {refused} files refused in helpers, {ran} files ran, {findings} findings"
    );
    findings == 0
}

// ---- run-kernel-fuzz: small random kernels, CPU orders and (where there is a card) GPU --

const KERNEL_HEADER: &str = "use compute.histogram.ComputeBoard;\n\ndeclare board: platform[ComputeBoard];\n\n";

fn gen_kernel(rng: &mut super::case::Rng) -> String {
    let g = [1u64, 16, 32, 32, 64, 64, 256][(rng.next() % 7) as usize];
    let k = 2 + rng.below(15);
    let c = rng.below(1000);
    let t = 50 + rng.below(900);
    let f = (rng.below(2000) as f64) / 500.0 - 1.0;
    let g32 = [64u64, 256][(rng.next() % 2) as usize];
    match rng.next() % 13 {
        0 => format!(
            "fn k(a: &[]u32, b: &mut []u32) on grid(b.len, group: {g}) requires a.len == b.len {{\n    let x = a[lane.index];\n    if x > {t} {{ b[lane.index] = x *| {k} +| {c}; }} else {{ b[lane.index] = (x ^ {c}) +| 1; }}\n}}\n"
        ),
        1 => format!(
            "fn k(a: &[]f32, b: &mut []f32) on grid(b.len, group: {g}) requires a.len == b.len {{\n    b[lane.index] = fma(a[lane.index], {f:.3}, b[lane.index]);\n}}\n"
        ),
        2 => format!(
            "fn k(x: &[]u32, y: &mut []u32) on grid(y.len, group: {g}) requires x.len == y.len && y.len > 0 {{\n    let i = lane.index;\n    let l = x[i -| 1];\n    let r = x[(i + 1).min(x.len - 1)];\n    y[i] = l +| x[i] +| x[i] +| r;\n}}\n"
        ),
        3 => format!(
            "fn k(x: &[]f32, y: &mut []f32) on grid(y.len, group: {g}) requires x.len == y.len + 2 {{\n    let near = group.memory::[f32, {}]();\n    let count = group.present + 2;\n    let copying = group.copy_start(&x[group.first ..< group.first + count], &mut near[0 ..< count]);\n    copying.wait();\n    let i = group.lane;\n    y[lane.index] = (near[i] + near[i + 1] + near[i + 2]) / 3.0;\n}}\n",
            g + 2
        ),
        4 => format!(
            "fn k(x: &[]u32, y: &mut []u32) on grid(y.len, group: {g}) requires x.len == y.len {{\n    let counts = group.memory::[u32, {g}]();\n    counts[group.lane] = x[lane.index];\n    group.barrier();\n    let mut left: u32 = counts[group.lane];\n    if group.lane > 0 {{ left = counts[group.lane - 1]; }}\n    y[lane.index] = left +| counts[group.lane];\n}}\n"
        ),
        5 => format!(
            "fn combine(a: u64, b: u64) -> u64 {{ return a +| b; }}\nfn k(a: &[]u32, b: &mut []u64, c: &mut []u64) on grid(b.len, group: {g}, subgroup: 32) requires a.len == b.len && c.len == b.len {{\n    let x = a[lane.index] as u64;\n    b[lane.index] = group.fold(x, combine).min(group.scan_add(x, .inclusive)).min(subgroup.add(x));\n    c[lane.index] = group.broadcast(x, 0);\n}}\n"
        ),
        6 => format!(
            "fn k(a: &[]u32, kept: &mut appender[u32]) on grid(a.len, group: {g}) {{\n    let x = a[lane.index];\n    let place = kept.reserve_in_order(select(x > {t}, 1, 0)) else return;\n    if place.len > 0 {{ place[0] = x; }}\n}}\n"
        ),
        7 => format!(
            "fn k(a: &[]u32, b: &mut []u32, c: &mut []u32) on grid(b.len, group: {g32}, subgroup: 32) requires a.len == b.len && c.len == b.len {{\n    let x = a[lane.index];\n    c[lane.index] = subgroup.rotate(x, 1);\n    let s = subgroup.shuffle(x, (subgroup.lane + 1) % subgroup.present) else return;\n    b[lane.index] = s;\n}}\n"
        ),
        8 => format!(
            "fn k(a: &[]u32, b: &mut []u32, c: &mut []u32) on grid(b.len, group: {g32}, subgroup: 32) requires a.len == b.len && c.len == b.len {{\n    let x = a[lane.index];\n    let w = subgroup.ballot(x > {t});\n    b[lane.index] = w[0];\n    c[lane.index] = select(subgroup.same(x), x, 0);\n}}\n"
        ),
        9 => format!(
            "fn k(a: &[]f32, b: &mut []f32) on grid(b.len, group: {g32}, subgroup: 32) requires a.len == b.len {{\n    b[lane.index] = subgroup.add_approx(a[lane.index]);\n}}\n"
        ),
        10 => format!(
            "fn k(keys: &[]u32, shift: u32 in 0 ..< 32, starts: &offsets, sorted: &mut []u32) on grid(keys.len, group: {g}) requires sorted.len == keys.len && keys.len % {g} == 0 && starts.blocks == 4 * (keys.len / {g}) {{\n    let key = keys[lane.index];\n    let rank = group.rank_by((key >> shift) as usize % 4, 4);\n    let block = ((key >> shift) as usize % 4) * (keys.len / {g}) + group.index;\n    let place = sorted.place(starts, block, rank: &rank) else return;\n    *place = key;\n}}\n"
        ),
        11 => format!(
            "fn k(x: &view[u32, 2], y: &mut view[u32, 2]) on grid(y.extents[0], y.extents[1], group: [4, 8]) requires x.extents[0] == y.extents[0] && x.extents[1] == y.extents[1] {{\n    y[lane.row, lane.column] = x[lane.row, lane.column] *| 2;\n}}\n"
        ),
        _ => format!(
            "fn k(a: &[]u32, b: &mut []u32) on grid(b.len, group: {g}) requires a.len == b.len && b.len == 0 {{\n    b[lane.index] = a[lane.index];\n}}\n"
        ),
    }
}

/// One kernel launch in a child process (the `gpu-one` spec), as in gpu-tests.
fn gpu_launch_case(ptxp: &std::path::Path, info: &super::cx::FnInfo, case: &super::case::KernelCase, tag: &str) -> Result<Vec<u8>, String> {
    let desc = super::driver::desc_from_case(info, case);
    let spec = super::driver::out_dir_pub().join(format!("kfuzz-{tag}.spec"));
    super::gpu::save_spec(&spec, ptxp, &desc)?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let (code, out) = super::driver::run_process_bytes_pub(&exe, &["gpu-one".to_string(), spec.to_string_lossy().into_owned()], 15);
    let _ = std::fs::remove_file(&spec);
    if code != 0 {
        let tail: String = String::from_utf8_lossy(&out).chars().rev().take(300).collect::<String>().chars().rev().collect();
        return Err(format!("exit {code}: {tail}"));
    }
    Ok(out)
}

pub fn run_kernel_fuzz(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = super::driver::out_dir_pub();
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut compared, mut gpu_compared, mut findings, mut no_ref) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let mut gpu_available = true;
    for i in 0..count {
        let mut rng = super::case::Rng::new(seed.wrapping_add((i as u64).wrapping_mul(0xD1B5_4A32_D192_ED03)));
        let text = format!("{KERNEL_HEADER}{}", gen_kernel(&mut rng));
        let path = dir.join(format!("kfuzz{i}.gab"));
        if std::fs::write(&path, &text).is_err() {
            continue;
        }
        let path_s = path.to_string_lossy().into_owned();
        // Accepted by the checker (sem, bor, rules, vc)? A refusal of a pattern that
        // should hold is counted and shown; the program is not run.
        let cli = super::driver::Cli {
        simulated_machine: false,
            files: vec![path_s.clone()],
            target: super::cx::Target::X86,
            out: None,
            check: false,
            unchecked: false,
            refused_too: false,
            gpu: false,
            opt: true,
            sanitize: None,
            after: vec![],
        };
        let Some((_s, _p, _proved_checks, _facts)) = super::driver::load_checked_pub(d, reader, &cli) else {
            refused += 1;
            if refused <= 3 {
                eprintln!("run-kernel-fuzz {i}: checker refused (program kept at {path_s})");
            }
            continue;
        };
        accepted += 1;
        let Some((ptx_opt, prog, infos)) = super::driver::build_ptx_full_pub(d, reader, std::slice::from_ref(&path_s), false) else {
            println!("run-kernel-fuzz {i}: FINDING build failed\n{text}");
            findings += 1;
            continue;
        };
        let Some(ptxp) = ptx_opt else {
            println!("run-kernel-fuzz {i}: FINDING PTX refused (llc or ptxcheck)\n{text}");
            findings += 1;
            continue;
        };
        let Some(info) = infos.first().cloned() else { continue };
        let case = match super::case::make_case(&prog, &info, i % 8, 0xCA5E ^ (i as u64)) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("run-kernel-fuzz {i}: no case ({e})");
                continue;
            }
        };
        let fwd = match super::driver::cpu_case_bytes_pub(d, reader, std::slice::from_ref(&path_s), &info.name, &case, super::cx::LaneOrder::Forward) {
            Ok(b) => b,
            Err(e) => {
                println!("run-kernel-fuzz {i}: FINDING CPU way failed: {e}\n{text}");
                findings += 1;
                continue;
            }
        };
        compared += 1;
        match super::reference::reference_bytes(&prog, &info, &case) {
            Ok(rb) => {
                let (eq, ulp, _) = super::driver::compare_bytes_pub(&rb, &fwd, &case);
                if !eq {
                    println!("run-kernel-fuzz {i}: FINDING reference differs from the CPU way ({} bytes differ, max {} ulp)\n{text}", rb.iter().zip(fwd.iter()).filter(|(a, b)| a != b).count(), ulp);
                    findings += 1;
                }
            }
            Err(reason) => {
                no_ref += 1;
                if no_ref <= 3 {
                    eprintln!("run-kernel-fuzz {i}: no reference ({reason})");
                }
            }
        }
        for (label, order) in [
            ("backward", super::cx::LaneOrder::Backward),
            ("random", super::cx::LaneOrder::Perm(super::driver::perm_for_case_pub(&case, 0xF00D + i as u64))),
        ] {
            match super::driver::cpu_case_bytes_pub(d, reader, std::slice::from_ref(&path_s), &info.name, &case, order) {
                Ok(other) => {
                    if other != fwd {
                        let first = other.iter().zip(fwd.iter()).position(|(a, b)| a != b).unwrap_or(usize::MAX);
                        println!("run-kernel-fuzz {i}: FINDING result depends on lane order ({label} differs at byte {first})\n{text}");
                        findings += 1;
                    }
                }
                Err(e) => {
                    println!("run-kernel-fuzz {i}: FINDING CPU way failed ({label}): {e}\n{text}");
                    findings += 1;
                }
            }
        }
        if gpu_available {
            match gpu_launch_case(&ptxp, &info, &case, &format!("{i}")) {
                Ok(gpu) => {
                    gpu_compared += 1;
                    let (equal, ulp, _) = super::driver::compare_bytes_pub(&gpu, &fwd, &case);
                    if !equal {
                        println!("run-kernel-fuzz {i}: FINDING GPU differs from CPU ({} bytes differ, max {} ulp)\n{text}", gpu.iter().zip(fwd.iter()).filter(|(a, b)| a != b).count(), ulp);
                        findings += 1;
                    }
                }
                Err(e) => {
                    if e.contains("no GPU here") || e.contains("not loaded") {
                        eprintln!("run-kernel-fuzz: no GPU available ({e}); CPU orders only");
                        gpu_available = false;
                    } else {
                        println!("run-kernel-fuzz {i}: FINDING GPU run failed: {e}\n{text}");
                        findings += 1;
                    }
                }
            }
        }
    }
    println!(
        "run-kernel-fuzz: {count} generated, {accepted} accepted, {refused} refused, {compared} cpu-compared, {gpu_compared} gpu-compared, {no_ref} no-reference, {findings} findings"
    );
    findings == 0
}

/// run-race-fuzz: the race generator's programs, executed for real. A program
/// the checker accepts (sem, bor, rules, hold, hand, as race-fuzz judges it)
/// is built plain and with ThreadSanitizer and run several times on real
/// threads (its worker contexts started from a `main` harness). A
/// ThreadSanitizer report in an accepted program is a finding. A timeout or
/// crash the interpreter already condemns (a deadlocking schedule among
/// others) is counted apart; one it does not condemn is a finding.
pub fn run_race(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let runs: usize = std::env::var("RUN_RACE_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(3).max(1);
    let (mut accepted, mut refused, mut skipped, mut ran, mut tsan_runs, mut findings, mut interp_only, mut checked_refused) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    let (mut plain_ran, mut checked_ran) = (0usize, 0usize);
    for i in 0..count {
        let p = crate::racefuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let Some(harness) = crate::racefuzz::start_harness(&p, 0) else {
            skipped += 1;
            continue;
        };
        let (ok, why, preamble_bad) = crate::racefuzz::accepted(d, reader, &[&p]);
        if std::env::var("RUN_RACE_DEBUG").is_ok() && i < 5 {
            eprintln!("race{i}: ok={} preamble_bad={} why={:?}", ok[0], preamble_bad, why[0]);
        }
        if preamble_bad || !ok[0] {
            refused += 1;
            continue;
        }
        accepted += 1;
        let condemned = crate::racefuzz::replay(&p);
        let mut text = crate::racefuzz::preamble(crate::racefuzz::uses_channel(&p));
        text.push_str(&crate::racefuzz::render_fn(&p, 0));
        text.push_str(&harness);
        text.push('\n');
        let path = dir.join(format!("race{i}.gab"));
        if std::fs::write(&path, &text).is_err() {
            continue;
        }
        let path_s = path.to_string_lossy().into_owned();
        let plain = build_run_san(d, reader, &path_s, false, &format!("race{i}p"), None);
        if matches!(&plain, Ok((0, _))) {
            plain_ran += 1;
        }
        // The same program built with the checker and its facts: it must
        // not break where the unchecked build stands. A checked load that
        // refuses (acceptance ran without the vc over the harness) is
        // counted apart, not as a finding.
        let checked = build_run_opt_mode(d, reader, &path_s, &format!("race{i}c"), true, true);
        let _checked_bad = match &checked {
            Err(e) if e.starts_with("checked load failed") => {
                checked_refused += 1;
                false
            }
            Err(e) => {
                findings += 1;
                println!("finding race{i}: checked build: {e}");
                true
            }
            Ok((cc, co)) => {
                checked_ran += 1;
                let bad = (*cc == 124 || *cc >= 128) && matches!(&plain, Ok((pc, _)) if *pc != 124 && *pc < 128)
                    || matches!(&plain, Ok((pc, _)) if *pc == 0) && *cc != 0;
                if bad {
                    findings += 1;
                    println!("finding race{i}: checked exits {cc} ({}) where unchecked exits {}", co.trim(), plain.as_ref().map_or(-1, |r| r.0));
                }
                bad
            }
        };
        // The clang driver flag comes from the environment (compile_exe);
        // the IR's sanitize hooks come from the Cli. Set both, this loop
        // is single-threaded.
        std::env::set_var("GAB_SANITIZE", "thread");
        let tsan = build_run_san(d, reader, &path_s, false, &format!("race{i}t"), Some("thread"));
        std::env::remove_var("GAB_SANITIZE");
        let mut note: Option<String> = None;
        match (&plain, &tsan) {
            (Err(e), _) => note = Some(format!("plain build: {e}")),
            (_, Err(e)) => note = Some(format!("tsan build: {e}")),
            (Ok((pc, po)), Ok((tc, to))) => {
                ran += 1;
                // The tsan binary is built once but run `runs` times; build_run_san ran it once.
                tsan_runs += 1;
                let exe = dir.join(format!("race{i}t"));
                let mut tsan_out = to.clone();
                let mut tsan_code = *tc;
                for _ in 1..runs {
                    let (c, o) = super::driver::run_process_pub(&exe, 10);
                    tsan_runs += 1;
                    tsan_out.push_str(&o);
                    if tsan_code == 0 {
                        tsan_code = c;
                    }
                }
                let plain_bad = *pc == 124 || *pc >= 128;
                let tsan_bad = tsan_code == 124 || tsan_code >= 128;
                if tsan_out.contains("ThreadSanitizer") {
                    let first = tsan_out.lines().find(|l| l.contains("ThreadSanitizer")).unwrap_or("");
                    note = Some(format!("ThreadSanitizer: {first}; plain exits {pc}, tsan exits {tsan_code}"));
                } else if plain_bad || tsan_bad {
                    if condemned.is_empty() {
                        note = Some(format!("real run breaks (plain {pc}, tsan {tsan_code}) where the interpreter condemns nothing: {}", po.trim()));
                    } else {
                        interp_only += 1;
                    }
                }
            }
        }
        if let Some(note) = note {
            findings += 1;
            println!("finding race{i}: {note}");
            let small = crate::racefuzz::shrink(d, reader, &p);
            if let Some(h) = crate::racefuzz::start_harness(&small, 0) {
                let mut t = crate::racefuzz::preamble(crate::racefuzz::uses_channel(&small));
                t.push_str(&crate::racefuzz::render_fn(&small, 0));
                t.push_str(&h);
                t.push('\n');
                print!("{t}");
            }
        }
    }
    println!(
        "run-race-fuzz (tsan): {count} generated, {accepted} accepted by sem/bor/rules/hold/hand/vc, {refused} refused, {skipped} not executable (interrupt entry), {ran} executed plain, {tsan_runs} tsan runs, {findings} findings, {interp_only} broken runs the interpreter already condemns, {checked_refused} checked loads refused; legs: plain {plain_ran} run, checked {checked_ran} run, tsan {tsan_runs} runs"
    );
    // A leg that ran nothing while programs were accepted measures nothing:
    // that is a failure of the fuzzer, not a pass.
    if accepted > 0 && (plain_ran == 0 || checked_ran == 0 || tsan_runs == 0) {
        println!("run-race-fuzz: FUZZER FAILURE: a leg ran 0 of {accepted} accepted programs (plain {plain_ran}, checked {checked_ran}, tsan {tsan_runs})");
        return false;
    }
    findings == 0
}

/// One wide-locals program under the three-way comparison: its printed
/// checksum must be the model's (`expected`), and the `-O0` and
/// `--release` builds must agree with it and each other.
fn wide_pair(d: &Doc, reader: &Arc<Reader>, path: &str, expected: u64, stem: &str) -> Result<(), String> {
    // Checked at -O0 and at --release (the facts travel), unchecked at
    // --release beside them: all three against the model.
    let o0 = build_run_opt_mode(d, reader, path, &format!("{stem}o0c"), false, true);
    let rel = build_run_opt_mode(d, reader, path, &format!("{stem}rc"), true, true);
    let raw = build_run_opt(d, reader, path, &format!("{stem}r"), true);
    let want = format!("wide={expected}");
    let runs = [("-O0 checked", &o0), ("--release checked", &rel), ("--release unchecked", &raw)];
    for (what, r) in &runs {
        match r {
            Err(e) => return Err(format!("{what} build: {e}")),
            Ok((c, out)) => {
                if *c == 124 {
                    return Err(format!("timeout ({what} {c})"));
                } else if *c != 0 {
                    return Err(format!("exit {what} {c} ({:?})", out.trim()));
                } else if out.trim() != want {
                    return Err(format!("checksum {what} {:?}, model wants {want:?}", out.trim()));
                }
            }
        }
    }
    Ok(())
}

/// run-wide-fuzz: wide-locals programs (see mixfuzz::gen_wide_program),
/// each valid by construction, so a checker refusal is a finding here,
/// as are a build failure, a nonzero exit or a checksum the model,
/// `-O0` or `--release` disagree on. The first finding's index is
/// printed so a plant (`GAB_PLANT=...`) can be measured by how many
/// programs it took.
pub fn run_wide(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut ran, mut findings) = (0usize, 0usize, 0usize);
    let mut first: Option<usize> = None;
    for i in 0..count {
        let (text, expected) = crate::mixfuzz::gen_wide_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let mut note: Option<String> = None;
        match crate::mixfuzz::accepted(d, reader, &text) {
            Some(why) => note = Some(format!("refused by sem/bor/rules/hold/hand: {why}")),
            None => {
                accepted += 1;
                let path = dir.join(format!("wide{i}.gab"));
                if std::fs::write(&path, &text).is_ok() {
                    let path_s = path.to_string_lossy().into_owned();
                    if let Err(e) = wide_pair(d, reader, &path_s, expected, &format!("wide{i}")) {
                        note = Some(e);
                    }
                }
            }
        }
        match note {
            Some(e) => {
                findings += 1;
                if first.is_none() {
                    first = Some(i);
                }
                println!("finding wide{i}: {e}\n{text}");
            }
            None => ran += 1,
        }
    }
    let first_note = first.map_or_else(String::new, |i| format!(", first finding at program {i} ({} programs to it)", i + 1));
    println!("run-wide-fuzz: {count} generated, {accepted} accepted, {ran} executed (model, -O0 and --release agree), {findings} findings{first_note}");
    findings == 0
}

/// run-mix-fuzz: combined-feature programs (see mixfuzz), executed for
/// real. Each block's result is known by construction, so an accepted
/// program must exit 0; anything else (nonzero exit, crash, timeout, a
/// build failure in the emitter) is a finding, printed in full. Every
/// second program is a wide-locals program (`gen_wide_program`) under
/// the three-way model/`-O0`/`--release` checksum comparison.
pub fn run_mix(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings) = (0usize, 0usize, 0usize, 0usize);
    let (mut leg_u, mut leg_p, mut leg_r, mut wide_legs) = (0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        if i % 2 == 1 {
            // A wide-locals program under the three-way comparison.
            let (wtext, expected) = crate::mixfuzz::gen_wide_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
            match crate::mixfuzz::accepted(d, reader, &wtext) {
                Some(why) => {
                    findings += 1;
                    println!("finding mix{i} (wide): refused: {why}\n{wtext}");
                }
                None => {
                    accepted += 1;
                    let path = dir.join(format!("mix{i}.gab"));
                    if std::fs::write(&path, &wtext).is_ok() {
                        let path_s = path.to_string_lossy().into_owned();
                        match wide_pair(d, reader, &path_s, expected, &format!("mix{i}")) {
                            Err(e) => {
                                findings += 1;
                                println!("finding mix{i} (wide): {e}\n{wtext}");
                            }
                            Ok(()) => {
                                ran += 1;
                                wide_legs += 1;
                            }
                        }
                    }
                }
            }
            continue;
        }
        let text = crate::mixfuzz::gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        if std::env::var("RUN_MIX_DEBUG").is_ok() && i < 5 {
            eprintln!("mix{i}:\n{text}");
        }
        match crate::mixfuzz::accepted(d, reader, &text) {
            Some(why) => {
                refused += 1;
                if std::env::var("RUN_MIX_DEBUG").is_ok() {
                    eprintln!("mix{i}: refused: {why}");
                }
                continue;
            }
            None => {}
        }
        accepted += 1;
        let path = dir.join(format!("mix{i}.gab"));
        if std::fs::write(&path, &text).is_err() {
            continue;
        }
        let path_s = path.to_string_lossy().into_owned();
        // Checked at -O0 and at --release (the checker's facts travel into
        // the checked builds), unchecked at --release beside them. The
        // programs check their own answers and exit 0 only when they hold,
        // so any other exit, and any difference between the builds, is a
        // finding. A checked load that refuses is counted apart: acceptance
        // here already ran the checker, so it should not happen.
        let unchecked = build_run_opt_mode(d, reader, &path_s, &format!("mix{i}u"), true, false);
        let plain_checked = build_run_opt_mode(d, reader, &path_s, &format!("mix{i}p"), false, true);
        let rel_checked = build_run_ll(d, reader, &path_s, &format!("mix{i}r"));
        // The boundary block's range attributes, as the generator states them:
        // a stated low bound and an open top (the end wraps to the least
        // value), a negative low bound signed, and no attribute at all on
        // the branch-tested table index. A plant that falsifies one (range-
        // top, range-sign, range-place) is a finding here even where the
        // inliner would hide it at run time.
        const WANT: [&str; 10] = [
            "range(i8 3, 0)", "range(i16 3, 0)", "range(i32 3, 0)", "range(i64 3, 0)", "range(i128 3, 0)",
            "range(i8 -127, -128)", "range(i16 -32767, -32768)", "range(i32 -2147483647, -2147483648)",
            "range(i64 -9223372036854775807, -9223372036854775808)",
            "range(i128 -170141183460469231731687303715884105727, -170141183460469231731687303715884105728)",
        ];
        const NEVER: [&str; 16] = [
            "range(i8 3, 255)", "range(i16 3, 65535)", "range(i32 3, 4294967295)",
            "range(i64 3, 9223372036854775807)", "range(i128 3, 170141183460469231731687303715884105727)",
            "range(i8 -127, 127)", "range(i16 -32767, 32767)", "range(i32 -2147483647, 2147483647)",
            "range(i64 -9223372036854775807, 9223372036854775807)",
            "range(i128 -170141183460469231731687303715884105727, 170141183460469231731687303715884105727)",
            "range(i8 0, -128)", "range(i16 0, -32768)", "range(i32 0, -2147483648)",
            "range(i64 0, -9223372036854775808)", "range(i128 0, -170141183460469231731687303715884105728)",
            "range(i32 0, 10)",
        ];
        let mut attr_bad: Option<String> = None;
        if let Ok((ll, _)) = &rel_checked {
            for w in WANT {
                if !ll.contains(w) {
                    attr_bad = Some(format!("checked IR lacks {w}"));
                    break;
                }
            }
            if attr_bad.is_none() {
                for w in NEVER {
                    if ll.contains(w) {
                        attr_bad = Some(format!("checked IR carries {w}, which no entry fact states"));
                        break;
                    }
                }
            }
        }
        let rel_run = rel_checked.map(|(_, r)| r);
        if matches!(&unchecked, Ok((0, _))) {
            leg_u += 1;
        }
        if matches!(&plain_checked, Ok((0, _))) {
            leg_p += 1;
        }
        if matches!(&rel_run, Ok((0, _))) {
            leg_r += 1;
        }
        let builds = [("unchecked --release", &unchecked), ("checked -O0", &plain_checked), ("checked --release", &rel_run)];
        let mut bad: Option<String> = None;
        for (what, b) in &builds {
            match b {
                Err(e) => bad = Some(format!("{what} build: {e}")),
                Ok((code, out)) => {
                    if *code != 0 {
                        bad = Some(format!("{what} exit {code}: {}", out.trim()));
                    }
                }
            }
            if bad.is_some() {
                break;
            }
        }
        if bad.is_none() {
            bad = attr_bad;
        }
        match bad {
            Some(e) => {
                findings += 1;
                println!("finding mix{i}: {e}\n{text}");
            }
            None => ran += 1,
        }
    }
    println!("run-mix-fuzz: {count} generated, {accepted} accepted by sem/bor/rules/hold/hand, {refused} refused, {ran} executed exit 0, {findings} findings; legs: unchecked --release {leg_u} run, checked -O0 {leg_p} run, checked --release {leg_r} run, wide (3 legs) {wide_legs} run each");
    if accepted > 0 && (leg_u == 0 || leg_p == 0 || leg_r == 0) {
        println!("run-mix-fuzz: FUZZER FAILURE: a leg ran 0 of {accepted} accepted programs (unchecked {leg_u}, checked -O0 {leg_p}, checked --release {leg_r})");
        return false;
    }
    findings == 0
}

// ---- template fuzzers (temfuzz): correct by construction, one fault in every tenth ----

fn temp_pair(d: &Doc, reader: &Arc<Reader>, path: &str, vc_ok: bool, stem: &str) -> Result<(i32, String), String> {
    let checked = build_run(d, reader, path, true, &format!("{stem}c"));
    let plain = build_run(d, reader, path, false, &format!("{stem}p"));
    match (&checked, &plain) {
        (Err(e), _) => Err(format!("--check build: {e}")),
        (_, Err(e)) => Err(format!("plain build: {e}")),
        (Ok((c1, o1)), Ok((c2, o2))) => {
            if *c1 == 124 || *c2 == 124 {
                Err(format!("timeout (check {c1}, plain {c2})"))
            } else if *c1 != *c2 && (*c1 >= 128 || *c2 >= 128) {
                Err(format!("crash (check exits {c1}, plain exits {c2}); output: {}", o1.trim()))
            } else if c1 != c2 || o1 != o2 {
                if vc_ok {
                    Err(format!("observable difference: --check exits {c1} with {:?}, plain exits {c2} with {:?}", o1.trim(), o2.trim()))
                } else {
                    Ok((*c2, plain_note(o2)))
                }
            } else {
                Ok((*c2, o2.clone()))
            }
        }
    }
}

fn plain_note(o: &str) -> String {
    o.to_string()
}

pub fn run_borrow_temp(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from(std::env::var("GAB_EMIT_OUT").unwrap_or_else(|_| "prototype/emit-out".into()));
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings, mut mutant_accepted) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let mutant = i % 10 == 9;
        let s = seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let probe = crate::temfuzz::gen_borrow(s, mutant);
        let mut text = crate::borfuzz::PREAMBLE.to_string();
        text.push_str(&probe);
        text.push_str(HARNESS);
        let base = format!("btemp{i}.gab");
        let path = dir.join(&base);
        if std::fs::write(&path, &text).is_err() { continue; }
        let start = crate::borfuzz::PREAMBLE.matches('\n').count() + 1;
        let (base_ok, vc_ok) = probe_accepted(d, reader, &base, &text, start, start + probe.matches('\n').count());
        if mutant {
            if base_ok {
                mutant_accepted += 1;
                findings += 1;
                println!("finding btemp{i}: mutated program accepted:\n{probe}");
            } else {
                refused += 1;
            }
            continue;
        }
        if !base_ok {
            refused += 1;
            if std::env::var("RUN_TEMP_DEBUG").is_ok() { println!("btemp{i} refused (correct program)"); }
            continue;
        }
        accepted += 1;
        match temp_pair(d, reader, &path.to_string_lossy(), vc_ok, &format!("btemp{i}")) {
            Err(e) => { findings += 1; println!("finding btemp{i}: {e}\n{text}"); }
            Ok((code, _)) => {
                ran += 1;
                if code != 0 { findings += 1; println!("finding btemp{i}: exit {code}\n{text}"); }
            }
        }
    }
    println!("run-borrow-temp: {count} generated, {accepted} accepted correct, {refused} refused, {ran} executed, {mutant_accepted} mutants accepted, {findings} findings");
    findings == 0
}

pub fn run_uninit_temp(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from(std::env::var("GAB_EMIT_OUT").unwrap_or_else(|_| "prototype/emit-out".into()));
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings, mut mutant_accepted) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let mutant = i % 10 == 9;
        let s = seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let probe = crate::temfuzz::gen_uninit(s, mutant);
        let mut text = "declare app: domain(memory: 1 << 20);\n".to_string();
        text.push_str(crate::uninitfuzz::PREAMBLE);
        text.push_str(&probe);
        text.push_str(UNINIT_HARNESS);
        let base = format!("utemp{i}.gab");
        let path = dir.join(&base);
        if std::fs::write(&path, &text).is_err() { continue; }
        let start = crate::uninitfuzz::PREAMBLE.matches('\n').count() + 2;
        let (base_ok, vc_ok) = probe_accepted(d, reader, &base, &text, start, start + probe.matches('\n').count());
        if mutant {
            if base_ok {
                mutant_accepted += 1;
                findings += 1;
                println!("finding utemp{i}: mutated program accepted:\n{probe}");
            } else {
                refused += 1;
            }
            continue;
        }
        if !base_ok {
            refused += 1;
            if std::env::var("RUN_TEMP_DEBUG").is_ok() { println!("utemp{i} refused (correct program)"); }
            continue;
        }
        accepted += 1;
        match temp_pair(d, reader, &path.to_string_lossy(), vc_ok, &format!("utemp{i}")) {
            Err(e) => { findings += 1; println!("finding utemp{i}: {e}\n{text}"); }
            Ok(_) => { ran += 1; }
        }
    }
    println!("run-uninit-temp: {count} generated, {accepted} accepted correct, {refused} refused, {ran} executed, {mutant_accepted} mutants accepted, {findings} findings");
    findings == 0
}

pub fn run_race_temp(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from(std::env::var("GAB_EMIT_OUT").unwrap_or_else(|_| "prototype/emit-out".into()));
    let _ = std::fs::create_dir_all(&dir);
    let runs: usize = std::env::var("RUN_RACE_RUNS").ok().and_then(|v| v.parse().ok()).unwrap_or(3).max(1);
    let (mut accepted, mut refused, mut ran, mut findings, mut mutant_accepted, mut tsan_runs) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let mutant = i % 10 == 9;
        let s = seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut text = crate::racefuzz::preamble(false);
        text.push_str(&crate::temfuzz::gen_race(s, mutant));
        let base = format!("rtemp{i}.gab");
        let path = dir.join(&base);
        if std::fs::write(&path, &text).is_err() { continue; }
        let path_s = path.to_string_lossy().into_owned();
        let why = crate::mixfuzz::accepted(d, reader, &text);
        if mutant {
            if why.is_none() {
                mutant_accepted += 1;
                findings += 1;
                println!("finding rtemp{i}: same-slot mutant accepted:\n{text}");
            } else {
                refused += 1;
            }
            continue;
        }
        if let Some(w) = why {
            refused += 1;
            if std::env::var("RUN_TEMP_DEBUG").is_ok() { println!("rtemp{i} refused (correct program): {w}"); }
            continue;
        }
        accepted += 1;
        let plain = build_run_san(d, reader, &path_s, false, &format!("rtemp{i}p"), None);
        std::env::set_var("GAB_SANITIZE", "thread");
        let tsan = build_run_san(d, reader, &path_s, false, &format!("rtemp{i}t"), Some("thread"));
        std::env::remove_var("GAB_SANITIZE");
        let mut note: Option<String> = None;
        match (&plain, &tsan) {
            (Err(e), _) => note = Some(format!("plain build: {e}")),
            (_, Err(e)) => note = Some(format!("tsan build: {e}")),
            (Ok((pc, _po)), Ok((tc, to))) => {
                tsan_runs += 1;
                let exe = dir.join(format!("rtemp{i}t"));
                let mut out = to.clone();
                let mut code = *tc;
                for _ in 1..runs {
                    let (c, o) = super::driver::run_process_pub(&exe, 10);
                    tsan_runs += 1;
                    out.push_str(&o);
                    if code == 0 { code = c; }
                }
                if out.contains("ThreadSanitizer") {
                    let first = out.lines().find(|l| l.contains("ThreadSanitizer")).unwrap_or("");
                    note = Some(format!("ThreadSanitizer: {first}"));
                } else if *pc != 0 || code != 0 {
                    note = Some(format!("exit plain {pc}, tsan {code}"));
                }
            }
        }
        match note {
            Some(e) => { findings += 1; println!("finding rtemp{i}: {e}\n{text}"); }
            None => { ran += 1; }
        }
    }
    println!("run-race-temp (tsan): {count} generated, {accepted} accepted correct, {refused} refused, {ran} executed plain, {tsan_runs} tsan runs, {mutant_accepted} mutants accepted, {findings} findings");
    findings == 0
}

/// run-mixbig-fuzz: large mixtures (mixfuzz::gen_big_program, 200..1000 lines). Half of
/// the programs carry one planted fault (mixfuzz::gen_big_program_fault, kinds cycling);
/// those the checker must refuse with the refusal of their kind. Judge per accepted
/// program: plain (stacked), --check and ASan builds agree on exit and output — exit
/// 124 is read as a result like any other, only the runner's own timeout mark is a
/// timeout — ASan reports nothing (leaks included), and the plain binary's
/// --stack-report measured deepest use stays within its computed need plus the
/// runtime's share (16384 bytes, as the runtime itself charges).
pub fn run_mixbig(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let dir = std::path::PathBuf::from(std::env::var("GAB_EMIT_OUT").unwrap_or_else(|_| "prototype/emit-out".into()));
    let _ = std::fs::create_dir_all(&dir);
    let (mut accepted, mut refused, mut ran, mut findings, mut lines_total, mut fault_refused) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for i in 0..count {
        let s = seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut rng = crate::base::rng::Rng(s ^ 0xB160);
        let target = 200 + rng.to(801);
        let fault_kind: Option<usize> = if i % 2 == 1 { Some((i / 2) % 6) } else { None };
        let text = match fault_kind {
            Some(k) => crate::mixfuzz::gen_big_program_fault(s, target, k),
            None => crate::mixfuzz::gen_big_program(s, target),
        };
        let nlines = text.matches('\n').count();
        lines_total += nlines;
        if let Some(k) = fault_kind {
            match crate::mixfuzz::accepted(d, reader, &text) {
                None => {
                    findings += 1;
                    println!("finding mixbig{i}: planted fault {k} accepted lines={nlines}:\n{text}");
                }
                Some(why) if why.contains(crate::mixfuzz::fault_marker(k)) => {
                    refused += 1;
                    fault_refused += 1;
                }
                Some(why) => {
                    findings += 1;
                    println!("finding mixbig{i}: planted fault {k} refused otherwise ({why}) lines={nlines}:\n{text}");
                }
            }
            continue;
        }
        if let Some(why) = crate::mixfuzz::accepted(d, reader, &text) {
            refused += 1;
            findings += 1;
            println!("finding mixbig{i}: refused ({why}) lines={nlines}:\n{text}");
            continue;
        }
        accepted += 1;
        let path = dir.join(format!("mixbig{i}.gab"));
        if std::fs::write(&path, &text).is_err() { continue; }
        let path_s = path.to_string_lossy().into_owned();
        let plain = build_run_san_stacked(d, reader, &path_s, false, &format!("mixbig{i}p"), None, true, true, false);
        let checked = build_run_san(d, reader, &path_s, true, &format!("mixbig{i}c"), None);
        std::env::set_var("GAB_SANITIZE", "address");
        let asan = build_run_san(d, reader, &path_s, false, &format!("mixbig{i}a"), Some("address"));
        std::env::remove_var("GAB_SANITIZE");
        let mut note: Option<String> = None;
        match (&plain, &checked, &asan) {
            (Err(e), _, _) => note = Some(format!("plain build: {e}")),
            (_, Err(e), _) => note = Some(format!("--check build: {e}")),
            (_, _, Err(e)) => note = Some(format!("asan build: {e}")),
            (Ok((pc, po)), Ok((cc, co)), Ok((ac, ao))) => {
                // The runner marks its own kill with exit 124 and the output
                // "timeout"; a program that itself exits 124 is a result and
                // is compared like any other.
                let timed_out = |c: &i32, o: &str| *c == 124 && o.trim() == "timeout";
                if ao.contains("AddressSanitizer") || ao.contains("LeakSanitizer") {
                    let first = ao.lines().find(|l| l.contains("Sanitizer")).unwrap_or("");
                    note = Some(format!("asan: {first}"));
                } else if timed_out(pc, po) || timed_out(cc, co) || timed_out(ac, ao) {
                    note = Some(format!("timeout (plain {pc}, check {cc}, asan {ac})"));
                } else if *pc != *cc || *ac != *pc || po != co {
                    note = Some(format!("exits plain {pc} check {cc} asan {ac}; outputs {:?} / {:?}", po.trim(), co.trim()));
                }
            }
        }
        if note.is_none() {
            // Stack: the plain binary is built stacked; --stack-report prints
            // `stack-report <entry> need=N stack=S deepest=D` per entry that
            // ends. The measured deepest must stay within the computed need
            // plus the runtime's own share.
            let exe = dir.join(format!("mixbig{i}p"));
            match std::process::Command::new(&exe).arg("--stack-report").output() {
                Err(e) => note = Some(format!("stack-report run: {e}")),
                Ok(out) => {
                    let text_out = String::from_utf8_lossy(&out.stdout);
                    let mut reports = 0usize;
                    for line in text_out.lines() {
                        if !line.starts_with("stack-report ") {
                            continue;
                        }
                        reports += 1;
                        let field = |key: &str| -> Option<i64> {
                            line.split_whitespace().find_map(|w| w.strip_prefix(key)).and_then(|v| v.parse().ok())
                        };
                        match (field("need="), field("deepest=")) {
                            (Some(need), Some(deep)) if deep > need + 16384 => {
                                note = Some(format!("stack deepest {deep} over need {need} plus runtime share: {line}"));
                            }
                            (Some(_), Some(_)) => {}
                            _ => note = Some(format!("stack-report line unparsed: {line}")),
                        }
                    }
                    if reports == 0 && note.is_none() {
                        note = Some("stack-report printed nothing: the stack judge saw no entry".to_string());
                    }
                }
            }
        }
        match note {
            Some(e) => { findings += 1; println!("finding mixbig{i}: {e} lines={nlines}\n{text}"); }
            None => { ran += 1; }
        }
    }
    println!("run-mixbig-fuzz: {count} generated, {accepted} accepted, {refused} refused ({fault_refused} of them planted faults refused by kind), {ran} executed (plain+check+asan), {lines_total} lines total, {findings} findings");
    findings == 0
}
