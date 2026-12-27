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
//!
//! `gen_wide_program` (below) is the wide-locals generator: records,
//! arrays, optionals and unions by value of 17 to 4096 bytes, several
//! living at once (dead and living mixed), in branches, loops and match
//! arms (payload bound by place), returned, passed, written in part and
//! `uninit` filled on part of the paths. It maintains a small model of
//! every value it builds (the interpreter of the run: the folded
//! expectation), prints one checksum of everything it holds, and the
//! runner compares that checksum between the model, a `-O0` build and a
//! `--release` build. Each compiler shortcut it guards carries a
//! planted wrong variant (`GAB_PLANT=wide-slot`, `skip-copy`,
//! `skip-zero`, `skip-load`, `skip-match-check`, `assign-self`) that
//! this generator catches; see `emit/cx.rs` (`gab_plant`).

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

    // Block 6 (always): values at the ends of every integer type, signed ones
    // included, and a use behind a branch test. The functions state no upper
    // bound (unsigned) or only a negative low bound (signed), so the range
    // the compiler tells LLVM rests on entry facts alone; a wrong end, a
    // dropped sign or a branch fact taken at the entry changes an answer
    // here (plants range-top, range-sign, range-place).
    {
        let unsigned: [(&str, &str); 6] = [
            ("u8", "255"),
            ("u16", "65535"),
            ("u32", "4294967295"),
            ("u64", "18446744073709551615"),
            ("u128", "340282366920938463463374607431768211455"),
            ("usize", "18446744073709551615"),
        ];
        let signed: [(&str, &str, &str); 6] = [
            ("i8", "-127", "127"),
            ("i16", "-32767", "32767"),
            ("i32", "-2147483647", "2147483647"),
            ("i64", "-9223372036854775807", "9223372036854775807"),
            ("i128", "-170141183460469231731687303715884105727", "170141183460469231731687303715884105727"),
            ("isize", "-9223372036854775807", "9223372036854775807"),
        ];
        let mut decls = String::new();
        let mut body = String::new();
        for (i, (t, max)) in unsigned.iter().enumerate() {
            // A stated low bound, so the open top carries an attribute at all.
            decls.push_str(&format!("fn bnd{i}(x: {t}) -> u64 requires x >= 3 {{ if x == {max} {{ return 1; }} return 3; }}\n"));
            body.push_str(&format!(
                "if bnd{i}({max}) != 1 || bnd{i}(3) != 3 || bnd{i}(4) != 3 {{ return {code}; }}\n",
                i = i
            ));
        }
        for (j, (t, lo, max)) in signed.iter().enumerate() {
            let i = unsigned.len() + j;
            decls.push_str(&format!("fn bnd{i}(x: {t}) -> u64 requires x >= {lo} {{ if x < 0 {{ return 1; }} if x == {max} {{ return 2; }} return 3; }}\n"));
            body.push_str(&format!(
                "if bnd{i}({lo}) != 1 || bnd{i}(-1) != 1 || bnd{i}({max}) != 2 || bnd{i}(0) != 3 {{ return {code}; }}\n",
                i = i
            ));
        }
        decls.push_str("fn bnd_tab(t: &[10]u32, x: u32) -> u32 { if x < 10 { return t[x]; } return x; }\n");
        body.push_str(&format!(
            "{{ let bt: [10]u32 = [1; 10]; if bnd_tab(&bt, 2) != 1 || bnd_tab(&bt, 10) != 10 || bnd_tab(&bt, 4294967295) != 4294967295 {{ return {code}; }} }}\n"
        ));
        out.push_str(&decls);
        checks.push(body);
        code += 1;
    }

    // Block 7 (always): sizes that do not fit. A count near 2^64/esize or
    // extents whose product wraps must fail OutOfMemory (alloc_size /
    // alloc_product), never wrap to a small block the program then writes
    // past (plant size-wrap). The counts are computed at run time, so the
    // register path of the size helpers is the one exercised.
    {
        out.push_str(
            "\nfn wz_two(k: u64) -> usize { let mut x: usize = 1; for i in 0 ..< k { x = x *% 2; } return x; }\n\
             fn wz_slice() -> bool uses allocate { let mut a = memory.allocate_slice::[u64](wz_two(61) +% 1) else return true; defer a.free(); if a.len > 999 { a[999] = 77; } return false; }\n\
             fn wz_view() -> bool uses allocate { let n = wz_two(33); let mut v = memory.allocate_view::[u64, 2]([n, n]) else return true; defer v.free(); if n > 5 { v[5, 5] = 77; } return false; }\n\
             record WzPair { a: u64; b: u64; }\n\
             fn wz_arena() -> bool uses allocate { let a = memory.allocate_arena::[WzPair](wz_two(60) +% 1) else return true; defer a.free(); return false; }\n",
        );
        checks.push(format!("if !wz_slice() || !wz_view() || !wz_arena() {{ return {}; }}\n", code));
        code += 1;
    }

    let mut uses: Vec<&str> = vec![];
    if !has(3) {
        uses.push("allocate");
    }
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
    // The vc too: the checked builds below refuse what it refuses, and the
    // facts it proves are what the checked compiler may tell LLVM.
    let flags = crate::vc::Flags { files_only: true, threads: 2, ..Default::default() };
    for r in &crate::vc::run(&s, &flags).refusals {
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

// ---------------- the wide-locals generator ----------------

const WIDE_COEFF: [u64; 8] = [1, 3, 5, 7, 11, 13, 17, 19];

fn ckw_model(fields: &[u64]) -> u64 {
    fields.iter().enumerate().fold(0u64, |s, (i, v)| s.wrapping_add(v.wrapping_mul(WIDE_COEFF[i % WIDE_COEFF.len()])))
}

fn ckarr_model(vals: &[u64], tag: u64) -> u64 {
    vals.iter().enumerate().fold(tag, |s, (i, v)| s.wrapping_add(v.wrapping_mul(i as u64 + 1)))
}

fn wexpr(fields: &[u64]) -> String {
    let parts: Vec<String> = fields.iter().enumerate().map(|(i, v)| format!("f{i}: {v}")).collect();
    format!("W({})", parts.join(", "))
}

fn mkfields(rng: &mut Rng, k: usize) -> Vec<u64> {
    (0..k).map(|_| 1 + rng.to(1000) as u64).collect()
}

fn mkw_fields(x: u64, k: usize) -> Vec<u64> {
    (0..k).map(|i| x.wrapping_add(i as u64)).collect()
}

/// One wide-locals program and the checksum its model (the interpreter
/// of the run: every value is folded in wrapping u64 arithmetic here,
/// as the generated text computes it) expects it to print as
/// `wide=<n>`. Records `W` (3..8 u64 fields), array records `A`
/// (3..511 u64 plus a tag: 32..4096 bytes) and `[..]u64` arrays
/// (3..512 entries) stand several-at-once in `main`; see the module
/// comment for the shapes and the plants each shape baits.
pub fn gen_wide_program(seed: u64) -> (String, u64) {
    let mut rng = Rng(seed);
    let k = 3 + rng.to(6) as usize;
    let la_choices: [usize; 7] = [3, 5, 17, 64, 129, 256, 511];
    let la = la_choices[rng.to(la_choices.len())];
    let lu_choices: [usize; 6] = [3, 9, 33, 128, 300, 512];
    let lu = lu_choices[rng.to(lu_choices.len())];

    let wfields: Vec<String> = (0..k).map(|i| format!("f{i}: u64;")).collect();
    let wcoeff_body: Vec<String> = (0..k).map(|i| {
        if i == 0 { "w.f0".to_string() } else { format!("w.f{i} *% {}", WIDE_COEFF[i]) }
    }).collect();
    let mkw_body: Vec<String> = (0..k).map(|i| {
        if i == 0 { "f0: x".to_string() } else { format!("f{i}: x +% {i}") }
    }).collect();
    let mut out = String::from("use std.files;\ndeclare app: domain(memory: 64 * MiB);\n");
    out.push_str(&format!(
        "record W {{ {} }}\nrecord A {{ xs: [{la}]u64; tag: u64; }}\nrecord B16 {{ xs: [16]u8; tag: u64; }}\nunion Ch {{ big(W); also(W); empty; }}\n\
         fn ckw(w: &W) -> u64 {{ return {}; }}\n\
         fn ckarr(a: &A) -> u64 {{ let mut s: u64 = a.tag; for i in 0 ..< {la} {{ s +%= a.xs[i as usize] *% ((i as u64) +% 1); }} return s; }}\n\
         fn ck16(a: &B16) -> u64 {{ let mut s: u64 = a.tag; for i in 0 ..< 16 {{ s +%= (a.xs[i as usize] as u64) *% ((i as u64) +% 1); }} return s; }}\n\
         fn mkw(x: u64) -> W {{ return W({}); }}\n\
         fn passw(w: W) -> u64 {{ return ckw(&w); }}\n\
         fn backw(x: u64) -> W {{ return mkw(x); }}\n",
        wfields.join(" "),
        wcoeff_body.join(" +% "),
        mkw_body.join(", ")
    ));
    out.push_str("fn main() -> u8 on start {\nlet mut acc: u64 = 0;\n");

    let mut acc: u64 = 0;
    let mut living_w: Vec<(String, Vec<u64>)> = vec![];
    let mut living_a: Vec<(String, Vec<u64>, u64)> = vec![];

    // Dead and living mixed (baits wide-slot): a0 is read once into s0,
    // then a1, a2, ... of the same type are built; every one of them is
    // checksummed at the end, so a shared place shows.
    let nextra = 3 + rng.to(3) as usize;
    let mut s0val: u64 = 0;
    for idx in 0..nextra {
        let fields = mkfields(&mut rng, k);
        if idx == 0 {
            s0val = fields[0];
            out.push_str(&format!("let a{idx} = {};\nlet s0 = a0.f0;\n", wexpr(&fields)));
        } else {
            out.push_str(&format!("let a{idx} = {};\n", wexpr(&fields)));
        }
        living_w.push((format!("a{idx}"), fields));
    }

    // Copy, then mutate the source (baits skip-copy) and write the copy
    // in part.
    let ofields = mkfields(&mut rng, k);
    let d1 = 1 + rng.to(500) as u64;
    let d2 = 1 + rng.to(500) as u64;
    out.push_str(&format!("let mut orig = {};\nlet mut dupw = orig;\n", wexpr(&ofields)));
    out.push_str(&format!("orig.f0 = orig.f0 +% {d1};\ndupw.f1 = dupw.f1 +% {d2};\n"));
    let mut of = ofields.clone();
    of[0] = of[0].wrapping_add(d1);
    let mut df = ofields;
    df[1] = df[1].wrapping_add(d2);
    living_w.push(("orig".to_string(), of));
    living_w.push(("dupw".to_string(), df));

    // Assign a value built from the place itself (baits assign-self):
    // the fields stand reversed, so building into the place field by
    // field clobbers the last field read.
    let sfields = mkfields(&mut rng, k);
    let rev: Vec<u64> = sfields.iter().rev().copied().collect();
    let revrhs: Vec<String> = (0..k).map(|i| format!("f{i}: sw.f{}", k - 1 - i)).collect();
    out.push_str(&format!("let mut sw = {};\nsw = W({});\n", wexpr(&sfields), revrhs.join(", ")));
    living_w.push(("sw".to_string(), rev));

    // Returned and passed by value.
    let x = 20 + rng.to(500) as u64;
    out.push_str(&format!("let retw = backw({x});\n"));
    living_w.push(("retw".to_string(), mkw_fields(x, k)));
    let y = 30 + rng.to(500) as u64;
    out.push_str(&format!("acc +%= passw(mkw({y}));\n"));
    acc = acc.wrapping_add(ckw_model(&mkw_fields(y, k)));
    let byv = mkfields(&mut rng, k);
    out.push_str(&format!("let byv = {};\nacc +%= passw(byv);\n", wexpr(&byv)));
    acc = acc.wrapping_add(ckw_model(&byv));
    living_w.push(("byv".to_string(), byv));

    // Two array records living at once, one written in part.
    let v1 = 1 + rng.to(90) as u64;
    let t1 = 1 + rng.to(90) as u64;
    let v2 = 1 + rng.to(90) as u64;
    let t2 = 1 + rng.to(90) as u64;
    let da = 1 + rng.to(50) as u64;
    out.push_str(&format!("let mut biga: A = A(xs: [{v1}; {la}], tag: {t1});\nlet bigb: A = A(xs: [{v2}; {la}], tag: {t2});\n"));
    out.push_str(&format!("biga.xs[0] = biga.xs[0] +% {da};\n"));
    let mut vals1 = vec![v1; la];
    vals1[0] = vals1[0].wrapping_add(da);
    living_a.push(("biga".to_string(), vals1, t1));
    living_a.push(("bigb".to_string(), vec![v2; la], t2));

    // An uninit array filled in a loop, then read in a second loop.
    let base = 1 + rng.to(50) as u64;
    out.push_str(&format!("let mut ua: [{lu}]u64 = uninit;\nfor i in 0 ..< {lu} {{ ua[i as usize] = {base} +% i as u64; }}\n"));
    out.push_str(&format!("for i in 0 ..< {lu} {{ acc +%= ua[i as usize] *% ((i as u64) +% 1); }}\n"));
    let uavals: Vec<u64> = (0..lu).map(|i| base.wrapping_add(i as u64)).collect();
    acc = acc.wrapping_add(uavals.iter().enumerate().fold(0u64, |s, (i, v)| s.wrapping_add(v.wrapping_mul(i as u64 + 1))));

    // A wide local in each branch.
    let cval = 1 + rng.to(1000) as u64;
    let bw = mkfields(&mut rng, k);
    let bv = 1 + rng.to(90) as u64;
    let bt = 1 + rng.to(90) as u64;
    out.push_str(&format!(
        "let cw: u64 = {cval};\nif cw % 2 == 0 {{ let bw = {}; acc +%= ckw(&bw); }} else {{ let ba: A = A(xs: [{bv}; {la}], tag: {bt}); acc +%= ckarr(&ba); }}\n",
        wexpr(&bw)
    ));
    if cval % 2 == 0 {
        acc = acc.wrapping_add(ckw_model(&bw));
    } else {
        acc = acc.wrapping_add(ckarr_model(&vec![bv; la], bt));
    }

    // A wide temporary in a loop.
    let ln = 2 + rng.to(3) as u64;
    let lbase = 40 + rng.to(200) as u64;
    out.push_str(&format!("for i in 0 ..< {ln} {{ let lw = mkw({lbase} +% i as u64); acc +%= ckw(&lw); }}\n"));
    for i in 0..ln {
        acc = acc.wrapping_add(ckw_model(&mkw_fields(lbase.wrapping_add(i), k)));
    }

    // Match arms with the payload bound by place (baits
    // skip-match-check): the scrutinee stands in the second arm, and
    // each arm adds its own constant.
    let pf = mkfields(&mut rng, k);
    out.push_str(&format!("let chv = Ch.also({});\n", wexpr(&pf)));
    out.push_str("match &chv { .big(w) => { acc +%= 10000 +% ckw(w); } .also(w) => { acc +%= 20000 +% ckw(w); } .empty => { acc +%= 30000; } }\n");
    acc = acc.wrapping_add(20000).wrapping_add(ckw_model(&pf));
    let ovf = mkfields(&mut rng, k);
    out.push_str(&format!("let ov0: optional[W] = .some({});\n", wexpr(&ovf)));
    out.push_str("match &ov0 { .some(w) => { acc +%= ckw(w); } .none => { acc +%= 777; } }\n");
    acc = acc.wrapping_add(ckw_model(&ovf));
    out.push_str("let ov1: optional[W] = .none;\nmatch &ov1 { .some(w) => { acc +%= ckw(w); } .none => { acc +%= 778; } }\n");
    acc = acc.wrapping_add(778);

    // Alternating .some/.none in a loop (baits skip-zero): one result
    // slot per pass, so the `.none` pass stands on the zeroing of that
    // slot against the `.some` pass before it.
    let obase = 60 + rng.to(200) as u64;
    out.push_str(&format!("for i in 0 ..< 4 {{\nlet good: optional[W] = if i % 2 == 0 {{ .some(mkw({obase} +% i as u64)) }} else {{ .none }}\nmatch &good {{ .some(w) => {{ acc +%= ckw(w); }} .none => {{ acc +%= 555; }} }}\n}}\n"));
    for i in 0..4u64 {
        if i % 2 == 1 {
            acc = acc.wrapping_add(555);
        } else {
            acc = acc.wrapping_add(ckw_model(&mkw_fields(obase.wrapping_add(i), k)));
        }
    }

    // Literal fills in a loop over one result slot (baits skip-zero at
    // the fill memset): the fill value alternates by pass.
    out.push_str("for i in 0 ..< 4 {\nlet bb: B16 = if i % 2 == 0 { B16(xs: [7; 16], tag: 1) } else { B16(xs: [9; 16], tag: 2) }\nacc +%= ck16(&bb);\n}\n");
    for i in 0..4u64 {
        let (v, t) = if i % 2 == 0 { (7u64, 1u64) } else { (9u64, 2u64) };
        acc = acc.wrapping_add(ckarr_model(&vec![v; 16], t));
    }

    // An uninit record filled in part of the paths, then in the rest.
    let ucond = 1 + rng.to(1000) as u64;
    let (uf0, uf1) = (1 + rng.to(200) as u64, 1 + rng.to(200) as u64);
    let (ug0, ug1) = (1 + rng.to(200) as u64, 1 + rng.to(200) as u64);
    let mut uwf: Vec<u64> = vec![0; k];
    if ucond % 2 == 0 {
        uwf[0] = uf0;
        uwf[1] = uf1;
    } else {
        uwf[0] = ug0;
        uwf[1] = ug1;
    }
    out.push_str("let mut uw: W = uninit;\n");
    out.push_str(&format!("let uc: u64 = {ucond};\nif uc % 2 == 0 {{ uw.f0 = {uf0}; uw.f1 = {uf1}; }} else {{ uw.f0 = {ug0}; uw.f1 = {ug1}; }}\n"));
    for i in 2..k {
        let v = 1 + rng.to(200) as u64;
        uwf[i] = v;
        out.push_str(&format!("uw.f{i} = {v};\n"));
    }
    living_w.push(("uw".to_string(), uwf));

    // The checksum of everything still held, then print it.
    for (name, fields) in &living_w {
        out.push_str(&format!("acc +%= ckw(&{name});\n"));
        acc = acc.wrapping_add(ckw_model(fields));
    }
    for (name, vals, tag) in &living_a {
        out.push_str(&format!("acc +%= ckarr(&{name});\n"));
        acc = acc.wrapping_add(ckarr_model(vals, *tag));
    }
    out.push_str("acc +%= s0 *% 100000;\n");
    acc = acc.wrapping_add(s0val.wrapping_mul(100000));
    out.push_str("files.print(\"wide={acc}\\n\") else return 9;\nreturn 0;\n}\n");
    (out, acc)
}
