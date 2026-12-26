//! Correct-by-construction template programs for the executed fuzzers: a random sequence of
//! operations that are valid by construction over the borrow/uninit/race preambles, then (in
//! mutated programs) exactly one fault. The correct ones must be accepted and run; a mutated
//! one that is accepted is a finding. This raises the executed share from the random
//! generators' few percent to (nearly) every generated program.
use crate::base::rng::Rng;

fn v(r: &mut Rng, hi: usize) -> u64 {
    1 + r.to(hi) as u64
}

/// A `probe_0` body over the borrow preamble: reads, clears, replaces and hands on, every
/// step valid in the state the previous steps left. `mutant` appends one fault at the end.
pub fn gen_borrow(seed: u64, mutant: bool) -> String {
    let mut r = Rng(seed);
    let mut body = String::from("fn probe_0(b: &mut Box) -> u64 else OutOfMemory\n    uses allocate\n{\n    let mut acc: u64 = 0;\n");
    for _ in 0..3 + r.to(6) {
        match r.to(13) {
            0 => body.push_str(&format!("    acc += {};\n", v(&mut r, 90))),
            1 => body.push_str("    acc += b.direct.value;\n    acc += b.root_ref().value;\n"),
            2 => body.push_str("    match b.peek { .some(n) => { acc += n.value; }, .none => { } }\n    match b.inner.peek { .some(n) => { acc += n.value; }, .none => { } }\n"),
            3 => body.push_str("    clear_peek(&mut b.peek);\n    b.peek = .none;\n    b.inner.peek = .none;\n    b.inner.deep = .none;\n    let _ = b.peek.take();\n"),
            4 => body.push_str(&format!("    end_root(b, {})?;\n", v(&mut r, 90))),
            5 => body.push_str(&format!("    {{ let f = fresh_node({})?; b.root.replace(f).free(); }}\n", v(&mut r, 90))),
            6 => body.push_str("    b.refs.clear();\n    acc += two_rr(b.direct, b.root_ref());\n"),
            7 => body.push_str("    { let g = give(b.direct); acc += g.value; }\n"),
            8 => body.push_str(&format!("    acc += take_with_read(b.direct, fresh_node({})?);\n", v(&mut r, 90))),
            9 => body.push_str("    { let mut xs = fresh_owners()?; for x in xs.take_all() { acc += x.value; x.free(); } }\n"),
            10 => body.push_str(&format!("    {{ let d = fresh_node({})?; defer {{ d.free(); }} acc += d.value; }}\n", v(&mut r, 90))),
            11 => body.push_str(&format!("    b.inner.plain = {};\n    acc += b.inner.plain;\n", v(&mut r, 90))),
            _ => body.push_str(&format!("    acc += write_then(b.root_mut(), {});\n    take_with_written(b.root_mut(), fresh_node({})?);\n", v(&mut r, 90), v(&mut r, 90))),
        }
    }
    if mutant {
        match r.to(3) {
            0 => body.push_str("    { let g = fresh_node(1)?; g.free(); acc += g.value; }\n"),
            1 => body.push_str("    { let o = fresh_node(1)?; acc += take_with_read(b.direct, o); acc += o.value; }\n"),
            _ => body.push_str("    { let spare = fresh_node(1)?; spare.free(); spare.free(); }\n"),
        }
    }
    body.push_str("    return acc;\n}\n");
    body
}

/// A `probe_0` body over the uninit preamble (`acc: &mut u32, cond: bool`): every part is
/// written on every way before it is read. `mutant` leaves one part unwritten and reads it.
pub fn gen_uninit(seed: u64, mutant: bool) -> String {
    let mut r = Rng(seed);
    let mut body = String::from("fn probe_0(acc: &mut u32, cond: bool) else Failed\n{\n");
    for _ in 0..2 + r.to(4) {
        match r.to(6) {
            0 => body.push_str(&format!("    {{ let mut s: u32 = uninit; s = {}; *acc +%= s; }}\n", v(&mut r, 90))),
            1 => body.push_str(&format!("    {{ let mut p: P = uninit; p.a = {}; p.b = {}; *acc +%= see(&p); *acc +%= p.b; }}\n", v(&mut r, 90), v(&mut r, 90))),
            2 => body.push_str("    { let mut a: [4]u8 = uninit; for i in 0 ..< 4 { a[i] = 1; } *acc +%= all(&a) as u32; }\n"),
            3 => body.push_str("    { let mut a: [4]u8 = uninit; fill_whole(&out a); *acc +%= all(&a) as u32; }\n"),
            4 => body.push_str(&format!("    {{ let mut p: P = uninit; if cond {{ p.a = {}; p.b = 1; }} else {{ p.a = 2; p.b = {}; }} *acc +%= see(&p) +% p.b; }}\n", v(&mut r, 90), v(&mut r, 90))),
            _ => body.push_str("    { let mut s: u32; if cond { s = 3; } else { s = 4; } *acc +%= s; }\n"),
        }
    }
    if mutant {
        match r.to(3) {
            0 => body.push_str("    { let mut s: u32 = uninit; *acc +%= s; }\n"),
            1 => body.push_str("    { let mut p: P = uninit; p.a = 1; *acc +%= p.b; }\n"),
            _ => body.push_str("    { let mut p: P = uninit; if cond { p.a = 1; p.b = 1; } else { p.a = 2; } *acc +%= p.b; }\n"),
        }
    }
    body.push_str("}\n");
    body
}

/// A whole race program over the race preamble: scoped workers on disjoint places, atomics,
/// a locked counter, a fifo, an own value handed through an atomic, and crew loops.
/// `main` returns 0 exactly when every check holds. A mutant (only kind 0) sends every
/// worker to the same slot: the checker must refuse it, and a ThreadSanitizer report on
/// an accepted mutant is the finding made visible.
pub fn gen_race(seed: u64, mutant: bool) -> String {
    let mut r = Rng(seed);
    let kind = if mutant { 0 } else { r.to(6) };
    let n = 2 + r.to(7); // 2..8 workers
    let mut t = String::from("\nfn put(dst: &mut u64, v: u64) on worker(count: 4) { *dst = v; let _ = tick.fetch_add(1, .relaxed); }\n");
    t.push_str("fn bump() on worker(count: 4) { with g = la.lock() { g.v +%= 1; } }\n");
    t.push_str("fn looper(k: u64) on worker(count: 4) { let mut i: u64 = 0; while i < k { let _ = tick.fetch_add(1, .relaxed); i += 1; } }\n");
    t.push_str("fn give_pic(v: u64) on worker(count: 2) { let p = mk_pic(v) else return; let old = newest.swap(.some(p), .acquire_release); match old { .some(o) => { o.free(); } .none => { } } }\n");
    t.push_str("fn main() -> u8 on start {\n");
    match kind {
        0 => {
            // disjoint scoped writes + atomic tick
            let vals: Vec<u64> = (0..n).map(|_| v(&mut r, 90)).collect();
            let vals: Vec<u64> = if mutant { vec![vals[0]; n as usize] } else { vals };
            t.push_str(&format!("    let mut arr: [{}]u64 = [{}];\n", n, vec!["0"; n as usize].join(", ")));
            t.push_str("    with t = parallel.scope() {\n");
            for (i, x) in vals.iter().enumerate() {
                let slot = if mutant { 0 } else { i };
                t.push_str(&format!("        put.spawn(t, &mut arr[{slot}], {x}) else {{ }}\n"));
            }
            t.push_str("    }\n");
            for (i, x) in vals.iter().enumerate() {
                t.push_str(&format!("    if arr[{i}] != {x} {{ return {}; }}\n", 10 + i));
            }
            t.push_str(&format!("    if tick.load(.relaxed) != {n} {{ return 90; }}\n"));
        }
        1 => {
            // locked counter from many workers
            t.push_str("    with t = parallel.scope() {\n");
            for _ in 0..n {
                t.push_str("        bump.spawn(t) else { }\n");
            }
            t.push_str("    }\n");
            t.push_str(&format!("    with g = la.lock() {{ if g.v != {n} {{ return 91; }} }}\n"));
        }
        2 => {
            // crew loops ticking one atomic
            let each = 3 + r.to(20);
            t.push_str("    with t = parallel.scope() {\n");
            for _ in 0..n {
                t.push_str(&format!("        looper.spawn(t, {each}) else {{ }}\n"));
            }
            t.push_str("    }\n");
            t.push_str(&format!("    if tick.load(.relaxed) != {} {{ return 92; }}\n", n * each));
        }
        3 => {
            // fifo round trip in main, values in order
            let k = 2 + r.to(3);
            let vals: Vec<u64> = (0..k).map(|_| v(&mut r, 90)).collect();
            for (i, x) in vals.iter().enumerate() {
                t.push_str(&format!("    fifo.push({x}) else {{ return {}; }};\n", 20 + i));
            }
            for (i, x) in vals.iter().enumerate() {
                t.push_str(&format!("    {{ let got = fifo.pop() else {{ return {}; }}; if got != {x} {{ return {}; }} }}\n", 30 + i, 30 + i));
            }
            t.push_str("    let _ = tick.fetch_add(1, .relaxed);\n    if tick.load(.relaxed) != 1 { return 93; }\n");
        }
        4 => {
            // own value handed over through an atomic by one worker
            let want = v(&mut r, 90);
            t.push_str("    with t = parallel.scope() {\n");
            t.push_str(&format!("        give_pic.spawn(t, {want}) else {{ }}\n"));
            t.push_str("    }\n");
            t.push_str("    let cur = newest.swap(.none, .acquire_release);\n");
            t.push_str(&format!("    match cur {{ .some(p) => {{ let bad = p.pixels != {want}; p.free(); if bad {{ return 94; }} }} .none => {{ return 95; }} }}\n"));
        }
        _ => {
            // wide atomic store/load + flag ordering in main and one scoped writer
            let a = v(&mut r, 90);
            t.push_str(&format!("    wide.store([{a}, {}], .release);\n", v(&mut r, 90)));
            t.push_str(&format!("    {{ let got = wide.load(.acquire); if got[0] != {a} {{ return 96; }} }}\n"));
            t.push_str("    flag.store(1, .release);\n    if flag.load(.acquire) != 1 { return 97; }\n");
        }
    }
    t.push_str("    return 0;\n}\n");
    t
}
