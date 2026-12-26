//! Combined-feature fuzz: one small program exercising several features at
//! once — a fn value stored in a record and called with a loan, a generic
//! over an interface constant, `parallel.scope` threads writing through
//! loans into array places (plus an atomic tick), a `defer else` whose
//! value is handed on in one match arm and still there in the other,
//! `select` choices stored in an array, and a lock held across the end of
//! a job scope whose job takes that lock — the implicit join deadlock of
//! SYNTAX 11.2, beside its two safe neighbours (the lock taken inside the
//! scope, a job that takes nothing). The deadlock shape must be refused;
//! were it accepted, the run would hang and the timeout is a finding.
//! Each block is a template whose result is known by construction, so
//! `main` returns 0 exactly when every block matches its folded
//! expectation. A checker refusal counts as refused; an accepted program
//! that exits nonzero, crashes or times out is a finding.

use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::pass::{bor, hand, rules, steps};
use crate::sem;
use std::sync::Arc;

/// One generated program (valid by construction; `main` exits 0 iff every
/// block behaves as folded at generation time). With `fault` the lock block
/// may take the deadlock shape (a lock held across the join of a job that
/// takes it), which the checker must refuse; without, only its safe shapes.
pub fn gen_program(seed: u64) -> String {
    gen_program_fault(seed, true)
}

pub fn gen_program_fault(seed: u64, fault: bool) -> String {
    let mut rng = Rng(seed);
    // Pick 3..6 of the 6 blocks.
    let mut blocks: Vec<usize> = vec![0, 1, 2, 3, 4, 5];
    for i in (1..blocks.len()).rev() {
        let j = rng.to(i + 1);
        blocks.swap(i, j);
    }
    let take: Vec<usize> = blocks[..3 + rng.to(4)].to_vec();
    let has = |b: usize| take.contains(&b);

    let mut out = String::from("\ndeclare app: domain(memory: 1 << 20);\n");
    let mut checks: Vec<String> = vec![];
    let mut code = 10u8;

    // Block 0: fn value in a record, called with a loan of the accumulator.
    if has(0) {
        let nadd = 1 + rng.to(4);
        let adds: Vec<u64> = (0..nadd).map(|_| 1 + rng.to(200) as u64).collect();
        let total: u64 = adds.iter().sum();
        out.push_str(&format!(
            "\ntype Apply = fn(acc: &u64, v: u64) -> u64 requires *acc <= 100000 && v <= 100000 ensures result == *acc + v;\n\
             fn addv(acc: &u64, v: u64) -> u64 requires *acc <= 100000 && v <= 100000 ensures result == *acc + v {{ return *acc + v; }}\n\
             record Job {{ f: Apply; }}\n"
        ));
        let mut body = String::from("let mut acc: u64 = 0;\nlet job = Job(f: addv);\n");
        for a in &adds {
            body.push_str(&format!("acc = (job.f)(&acc, {});\n", a));
        }
        body.push_str("let job2 = job;\nacc = (job2.f)(&acc, 1);\n");
        checks.push(format!("{{ {}if acc != {} {{ return {}; }} }}", body, total + 1, code));
        code += 1;
    }

    // Block 1: generic function over an interface constant, two implementations.
    if has(1) {
        let max_a = 10 + rng.to(40) as u64;
        let max_b = max_a + 10 + rng.to(40) as u64;
        let (va, vb) = (rng.to(120) as u64, rng.to(160) as u64);
        let (ea, eb) = (va.min(max_a), vb.min(max_b));
        out.push_str(&format!(
            "\ninterface Cap {{ const MAX: u64; fn val(self: &Self) -> u64; }}\n\
             record BoxA {{ v: u64; }}\nrecord BoxB {{ v: u64; }}\n\
             implement Cap for BoxA {{ const MAX: u64 = {}; fn val(self: &Self) -> u64 {{ return self.v; }} }}\n\
             implement Cap for BoxB {{ const MAX: u64 = {}; fn val(self: &Self) -> u64 {{ return self.v; }} }}\n\
             fn capped[T: Cap](b: &T) -> u64 {{ let v = b.val(); if v > T.MAX as u64 {{ return T.MAX as u64; }} return v; }}\n",
            max_a, max_b
        ));
        checks.push(format!(
            "{{ let ba = BoxA(v: {}); let bb = BoxB(v: {}); if capped(&ba) != {} {{ return {}; }} if capped(&bb) != {} {{ return {}; }} }}",
            va, vb, ea, code, eb, code
        ));
        code += 1;
    }

    // Block 2: scoped threads writing through loans into array places, plus an atomic tick.
    if has(2) {
        let len = 3 + rng.to(4);
        let vals: Vec<u64> = (0..len).map(|_| 11 + rng.to(88) as u64).collect();
        out.push_str("\nstatic tick: atomic[u32] = atomic.new(0);\nfn fill(dst: &mut u64, v: u64) on worker(count: 4) { *dst = v; let _ = tick.fetch_add(1, .relaxed); }\n");
        let mut body = format!("let mut arr: [{}]u64 = [{}];\nwith t = parallel.scope() {{\n", len, vec!["0"; len].join(", "));
        for (i, v) in vals.iter().enumerate() {
            body.push_str(&format!("fill.spawn(t, &mut arr[{}], {}) else {{ }}\n", i, v));
        }
        body.push_str("}\n");
        for (i, v) in vals.iter().enumerate() {
            body.push_str(&format!("if arr[{}] != {} {{ return {}; }}\n", i, v, code));
        }
        body.push_str(&format!("if tick.load(.relaxed) != {} {{ return {}; }}\n", len, code));
        checks.push(body);
        code += 1;
    }

    // Block 3: defer else with the value handed on in one arm, still there in the other.
    if has(3) {
        let shape = rng.to(2);
        let pick_ok = 1 + rng.to(5) as u32;
        out.push_str(
            "\nrecord Kept { bytes: own[[]u8]; }\n\
             fn mayfail(x: u32) -> u32 else Failed { if x == 0 { fail Failed(); } return x; }\n",
        );
        let mut body = if shape == 0 {
            // dfe always fails (mayfail(0)): both calls take the else arm (0),
            // never the success value 7.
            out.push_str(
                "fn dfe(pick: u32) -> u32 else Failed uses allocate {\n\
                 let buf = memory.allocate_slice::[u8](64)?;\ndefer else buf.free();\n\
                 match pick { 1 => { let kept = Kept(bytes: buf); kept.bytes.free(); } _ => { buf.free(); } }\n\
                 let _ = mayfail(0)?;\nreturn 7;\n}\n",
            );
            format!("let mut seen: u64 = 0;\nlet _ = dfe(1) else {{ seen += 1; }}\nlet _ = dfe(2) else {{ seen += 1; }}\nif seen != 2 {{ return {}; }}\n", code)
        } else {
            out.push_str(
                "fn dfe(pick: u32) -> u32 else Failed uses allocate {\n\
                 let buf = memory.allocate_slice::[u8](64)?;\ndefer else buf.free();\n\
                 match pick { 1 => { let kept = Kept(bytes: buf); kept.bytes.free(); } _ => { buf.free(); } }\n\
                 let r = mayfail(pick)?;\nreturn r;\n}\n",
            );
            format!("let r = dfe({}) else {{ return {}; }}\nif r != {} {{ return {}; }}\n", pick_ok, code, pick_ok, code)
        };
        body.pop();
        checks.push(body);
        code += 1;
    }

    // Block 4: choices (select) stored in an array, summed at literal indices.
    if has(4) {
        let len = 4 + rng.to(3);
        let (x, y) = (10 + rng.to(21) as u64, 10 + rng.to(21) as u64);
        let pick = 1 + rng.to(len);
        let expect = x + (len as u64 - 1) * y;
        let mut stores = String::new();
        for i in 0..len {
            stores.push_str(&format!("arr[{}] = select(pick == {}, {}, {});\n", i, i + 1, x, y));
        }
        let sum: Vec<String> = (0..len).map(|i| format!("arr[{}]", i)).collect();
        out.push_str(&format!(
            "\nfn choices(pick: u32) -> u64 {{\nlet mut arr: [{}]u64 = [{}];\n{}return {};\n}}\n",
            len,
            vec!["0"; len].join(", "),
            stores,
            sum.join(" + ")
        ));
        checks.push(format!("if choices({}) != {} {{ return {}; }}", pick, expect, code));
        code += 1;
    }

    // Block 5: a lock and the implicit join at the end of a job scope.
    // Shape 0 holds the lock across the join of a job that takes it (the
    // deadlock; refused, and a hang if ever accepted); shape 1 takes the
    // lock inside the scope only; shape 2 joins a job that takes nothing.
    let mut block5_uses: Vec<&str> = vec![];
    if has(5) {
        let v = 3 + rng.to(40) as u64;
        let shape = if fault { rng.to(3) } else { 1 + rng.to(2) };
        out.push_str(
            "\nstatic tally: locked[u64] = locked.new(0);\n\
             fn tallyjob(n: u64) on worker(count: 2) { with t = tally.lock() { *t = *t +% n; } }\n\
             fn purejob(n: u64) on worker(count: 2) { }\n",
        );
        let body = match shape {
            0 => format!(
                "{{ with t = tally.lock() {{ with s = parallel.scope() {{ tallyjob.spawn(s, {}) else {{ }} }} }} with t = tally.lock() {{ if *t != {} {{ return {}; }} }} }}",
                v, v, code
            ),
            1 => format!(
                "{{ with s = parallel.scope() {{ tallyjob.spawn(s, {}) else {{ }} with t = tally.lock() {{ *t = *t +% {}; }} }} with t = tally.lock() {{ if *t != {} {{ return {}; }} }} }}",
                v, v, 2 * v, code
            ),
            _ => format!(
                "{{ with t = tally.lock() {{ with s = parallel.scope() {{ purejob.spawn(s, {}) else {{ }} }} }} with t = tally.lock() {{ if *t != 0 {{ return {}; }} }} }}",
                v, code
            ),
        };
        block5_uses.push("lock tally");
        block5_uses.push(if shape == 2 { "join purejob" } else { "join tallyjob" });
        block5_uses.push("wait");
        checks.push(body);
        code += 1;
    }

    let mut uses: Vec<&str> = vec![];
    if has(2) {
        uses.push("read tick");
        uses.push("join fill");
        uses.push("wait");
    }
    if has(3) {
        uses.push("allocate");
    }
    uses.extend(block5_uses);
    let alloc = if uses.is_empty() { String::new() } else { format!(" uses {}", uses.join(", ")) };
    out.push_str(&format!("\nfn main() -> u8 on start{} {{\n", alloc));
    for c in &checks {
        out.push_str(c);
        out.push('\n');
    }
    out.push_str("return 0;\n}\n");
    out
}

/// The checker passes (sem, bor, rules, hold, hand) over one generated
/// program: `Some(reason)` when refused, `None` when accepted.
pub fn accepted(d: &Doc, reader: &Arc<Reader>, text: &str) -> Option<String> {
    let files = vec![("mixfuzz.gab".to_string(), text.to_string())];
    let s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut why: Option<String> = None;
    let mut mark = |line: usize, file: &str, name: &str, t: &str, why: &mut Option<String>| {
        if file == "mixfuzz.gab" && why.is_none() {
            *why = Some(format!("{}: line {}: {}", name, line, t));
        }
    };
    for r in s.refusals() {
        mark(r.line, &r.file, &r.name, &r.text, &mut why);
    }
    let mut own = s.clone();
    for r in &bor::run(&mut own).refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut why);
    }
    let mut own = s.clone();
    for r in &rules::run(&mut own).refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut why);
    }
    let mut own = s.clone();
    for r in &steps::hold(&mut own).refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut why);
    }
    let mut own = s.clone();
    for r in &hand::run(&mut own).refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut why);
    }
    why
}

/// A large mixture: K ordinary mix programs, their declarations renamed apart and merged
/// into one program whose `main` runs every block's checks in its own braces. The result
/// is still known by construction (exit 0 iff every block behaves), only larger: the
/// features meet each other in one program instead of five at a time.
pub fn gen_big_program(seed: u64, target_lines: usize) -> String {
    const NAMES: [&str; 16] = ["BoxA", "BoxB", "Apply", "addv", "Job", "Cap", "capped", "tick", "fill", "Kept", "mayfail", "dfe", "choices", "tally", "tallyjob", "purejob"];
    let rename = |text: &str, k: usize| -> String {
        let mut out = text.to_string();
        for n in NAMES {
            let rx = crate::base::rx::rx(&format!(r"\b{}\b", n));
            let mut done = String::new();
            let mut pos = 0;
            for m in rx.all(&out) {
                done.push_str(&out[pos..m.start()]);
                done.push_str(&format!("{n}_{k}"));
                pos = m.end();
            }
            done.push_str(&out[pos..]);
            out = done;
        }
        out
    };
    let mut decls = String::from("\ndeclare app: domain(memory: 1 << 20);\n");
    let mut checks: Vec<String> = vec![];
    let mut uses: Vec<String> = vec![];
    let mut lines = 2usize;
    for k in 0..40usize {
        let sub = gen_program_fault(seed.wrapping_add((k as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)), false);
        let Some(mi) = sub.find("\nfn main() -> u8 on start") else { continue };
        let (decl, mainpart) = sub.split_at(mi);
        let decl = decl.replace("\ndeclare app: domain(memory: 1 << 20);\n", "");
        let head_end = mainpart.find('{').expect("main body");
        let header = &mainpart[..head_end];
        if let Some(u) = header.find(" uses ") {
            for one in header[u + 6..].split(", ") {
                let one = rename(one.trim(), k);
                if !one.is_empty() && !uses.contains(&one) {
                    uses.push(one);
                }
            }
        }
        let body = &mainpart[head_end + 1..mainpart.rfind('}').expect("main end")];
        let body = body.replace("return 0;\n", "");
        decls.push_str(&rename(&decl, k));
        lines += decl.matches('\n').count() + body.matches('\n').count();
        checks.push(format!("{{\n{}\n}}", rename(&body, k)));
        if lines >= target_lines {
            break;
        }
    }
    let alloc = if uses.is_empty() { String::new() } else { format!(" uses {}", uses.join(", ")) };
    format!("{decls}\nfn main() -> u8 on start{alloc} {{\n{}\nreturn 0;\n}}\n", checks.join("\n"))
}

/// A large mixture with one planted fault of the given kind appended (a
/// function the checker checks whether main calls it or not): 0 use after
/// move, 1 race (two jobs writing one place), 2 missing lock (a lock given
/// by value, never taken), 3 bound (300 in a u8), 4 label (a secret word
/// where a plain one is asked), 5 leak (a list never freed). The checker
/// must refuse the program, and with the refusal of its kind
/// (`fault_marker`); accepted, or refused otherwise, is a finding.
pub fn gen_big_program_fault(seed: u64, target_lines: usize, kind: usize) -> String {
    let mut text = gen_big_program(seed, target_lines);
    let k = seed % 100000;
    let fault = match kind % 6 {
        0 => format!(
            "\nfn faultmov{k}() -> u64 uses allocate {{\n    let xs = List.create::[u64](2) else return 0;\n    let ys = xs;\n    let n = xs.len;\n    ys.free();\n    if n == 2 {{ return 1; }}\n    return 0;\n}}\n"
        ),
        1 => format!(
            "\nfn fracewr{k}(v: &mut u64) on worker(count: 2) {{ *v = 1; }}\nfn faultrace{k}() -> u64 uses join fracewr{k}, wait {{\n    let mut x: u64 = 0;\n    with s = parallel.scope() {{ fracewr{k}.spawn(s, &mut x) else {{ }} fracewr{k}.spawn(s, &mut x) else {{ }} }}\n    return x;\n}}\n"
        ),
        2 => format!(
            "\nstatic faultlk{k}: locked[u64] = locked.new(0);\nfn faultlock{k}() -> locked[u64] {{ return faultlk{k}; }}\n"
        ),
        3 => format!("\nfn faultbound{k}() -> u8 {{ let x: u8 = 300; return x; }}\n"),
        4 => format!(
            "\nfn faulttakep{k}(v: u64) -> u64 {{ return v; }}\nfn faultlab{k}(x: secret[u64]) -> u64 {{ return faulttakep{k}(x); }}\n"
        ),
        _ => format!(
            "\nfn faultleak{k}() -> u64 uses allocate {{\n    let xs = List.create::[u64](2) else return 0;\n    let n = xs.len;\n    if n == 2 {{ return 1; }}\n    return 0;\n}}\n"
        ),
    };
    if kind % 6 == 0 || kind % 6 == 5 {
        text = format!("use std.list.List;\n{text}");
    }
    if kind % 6 == 4 {
        text = text.replace("domain(memory: 1 << 20)", "domain(level: .secret, memory: 1 << 20)");
    }
    text.push_str(&fault);
    text
}

/// The words of the refusal each planted fault kind must draw.
pub fn fault_marker(kind: usize) -> &'static str {
    match kind % 6 {
        0 => "used-after-move",
        1 => "written while",
        2 => "never given by value",
        3 => "overflow-possible",
        4 => "flow-forbidden",
        _ => "value-leaked",
    }
}
