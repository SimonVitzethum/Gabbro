//! Move matrix: every kind of the document's table (SYNTAX 6.4 and 3.4) at every place
//! a value can stand in — a parameter, a local, a static, behind `&` and `&mut`, a field
//! of such a place, an element, captured by a closure, the result of a call — under every
//! use that takes a value: to a function, return, let, assignment, a match binding, a
//! field of a literal, a capture, a channel send, the start of a thread, a defer (and
//! `replace`, which puts a value back and so may take one out). The document decides:
//! plain values are copied by use everywhere; every other kind (unique and linear alike,
//! and a record, union, optional, array or tuple of them) is moved out of a place it owns
//! and stays in a place others still see — a static, behind a borrow, a loan, a shared
//! owner, an element — unless something is put in its place. A cell the generator cannot
//! build is counted apart with its reason, never silently passed. A hole (accepted where
//! the document refuses) is run under `--check` where a harness can be built, once, to see
//! the second cell or the doubled free made visible.
use crate::base::doc::Doc;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::{bor, rules};
use std::sync::Arc;

const PREAMBLE: &str = r#"declare app: domain(memory: 1 << 20);
declare peer: party;
declare crew: workers(tasks: 4);
use std.list.List;
record Rec { pub v: u64; }
fn workplain(v: u64) -> u64 on worker(domain: app) { return v; }
fn freshrec() -> own[Rec] else OutOfMemory uses allocate { return memory.allocate(Rec(v: 7)) else fail OutOfMemory(); }
fn endown(v: own[Rec]) -> u64 { let n = v.v; v.free(); return n; }
fn makelist() -> List[u64] else OutOfMemory uses allocate { return List.create(2) else fail OutOfMemory(); }
fn endlist(v: List[u64]) -> u64 { let n = v.len as u64; v.free(); return n; }
static wrk: locked[writer[wrk]] = locked.new(writer.new());
type Inc = fn(v: u64) -> u64;
fn applyinc(f: Inc, v: u64) -> u64 { return f(v); }
"#;

/// One kind of the table, with the pieces a probe needs.
struct Kind {
    s: &'static str,
    ty: &'static str,
    plain: bool,
    /// A non-failing first value, for statics and makers; `None` where none stands.
    init: Option<&'static str>,
    /// How a sink ends the value by value.
    sink: &'static str,
    /// `make` helper for locals and call results; `None` where the kind is only a parameter.
    make: bool,
    /// Places that cannot be built for this kind, with reasons, counted apart.
    skip: &'static [&'static str],
}

const KINDS: &[Kind] = &[
    Kind { s: "plain", ty: "u64", plain: true, init: Some("7"), sink: "return v;", make: true, skip: &[] },
    Kind { s: "own", ty: "own[Rec]", plain: false, init: None, sink: "let n = v.v; v.free(); return n;", make: true, skip: &["an own static needs a failing allocation, and a static's first value cannot fail"] },
    Kind { s: "list", ty: "List[u64]", plain: false, init: None, sink: "let n = v.len as u64; v.free(); return n;", make: true, skip: &["a List static needs a failing allocation, and a static's first value cannot fail"] },
    Kind { s: "locked", ty: "locked[u64]", plain: false, init: Some("locked.new(0)"), sink: "with g = v.lock() { return *g; }", make: true, skip: &[] },
    Kind { s: "atomic", ty: "atomic[u64]", plain: false, init: Some("atomic.new(0)"), sink: "return v.load(.relaxed);", make: true, skip: &[] },
    Kind { s: "percpu", ty: "per_cpu[u64]", plain: false, init: Some("per_cpu.new(0)"), sink: "return 7;", make: true, skip: &[] },
    Kind { s: "published", ty: "published[u64, wrk]", plain: false, init: Some("published.empty()"), sink: "return 7;", make: true, skip: &[] },
    Kind { s: "started", ty: "started[workplain]", plain: false, init: None, sink: "let _ = v.wait(); return 7;", make: false, skip: &["a started value exists only as the result of a start or a parameter"] },
    Kind { s: "lent", ty: "lent[Rec, peer, .read]", plain: false, init: None, sink: "return 7;", make: false, skip: &["a loan is made by lending, which needs a holder and a place; here it is a parameter"] },
    Kind { s: "borrow", ty: "&u64", plain: true, init: None, sink: "return *v;", make: false, skip: &["a shared borrow is only a parameter here"] },
    Kind { s: "borrowmut", ty: "&mut u64", plain: false, init: None, sink: "return *v;", make: false, skip: &["a &mut is only a parameter here"] },
];

fn decls(k: &Kind) -> String {
    let s = k.s;
    let mut t = String::new();
    t.push_str(&format!("fn sink{s}(v: {}) -> u64 {{ {} }}\n", k.ty, k.sink));
    if k.make {
        let made = match k.init {
            Some(i) => format!("return {i};"),
            None if s == "own" => "return freshrec()?;".to_string(),
            None if s == "list" => "return makelist()?;".to_string(),
            None => "return 7;".into(),
        };
        let (head, tail) = if made.contains('?') {
            (format!("fn make{s}() -> {} else OutOfMemory uses allocate", k.ty), made)
        } else {
            (format!("fn make{s}() -> {}", k.ty), made)
        };
        t.push_str(&format!("{head} {{ {tail} }}\n"));
    }
    t.push_str(&format!("record Wrap{s} {{ pub f: {}; }}\n", k.ty));
    t.push_str(&format!("record Arr{s} {{ pub xs: [2]{}; }}\n", k.ty));
    t.push_str(&format!("union U{s} {{ some({}); none; }}\n", k.ty));
    t.push_str(&format!("record UW{s} {{ pub u: U{s}; }}\n"));
    if let Some(i) = k.init {
        if s != "plain" {
            t.push_str(&format!("static s{s}: {} = {i};\n", k.ty));
        }
        t.push_str(&format!("static sw{s}: Wrap{s} = Wrap{s}(f: {i});\n"));
        t.push_str(&format!("static sa{s}: [2]{} = [{i}; 2];\n", k.ty));
        t.push_str(&format!("static so{s}: optional[{}] = .some({i});\n", k.ty));
        t.push_str(&format!("fn makewrap{s}() -> Wrap{s} {{ return Wrap{s}(f: {i}); }}\n"));
    }
    if !matches!(s, "lent" | "borrow" | "borrowmut" | "started") {
        t.push_str(&format!("declare ch{s}: channel[{}] to peer;\n", k.ty));
        t.push_str(&format!("fn work{s}(v: {}) -> u64 on worker(domain: app) {{ return sink{s}(v); }}\n", k.ty));
    }
    t
}

/// A place: its parameters, its setup inside the probe, the expression that stands
/// there, and whether others still see it (`shared`), we own it (`owned`), it is an
/// element of an owned array (`elem`) or a part of a call result (`temp`).
struct Place {
    name: &'static str,
    shared: bool,
    mut_ok: bool,
    elem: bool,
    temp: bool,
    params: String,
    setup: String,
    expr: String,
    main_setup: String,
    main_args: String,
}

fn places(k: &Kind) -> Vec<Place> {
    let s = k.s;
    let ty = k.ty;
    let mk = |name: &'static str, shared: bool, mut_ok: bool, elem: bool, temp: bool, params: String, setup: String, expr: String, main_setup: String, main_args: String| Place { name, shared, mut_ok, elem, temp, params, setup, expr, main_setup, main_args };
    let mut v = vec![mk("param", false, false, false, false, format!("x: {ty}"), String::new(), "x".into(), String::new(), "x".into())];
    if k.make {
        let (setup, call) = if s == "own" || s == "list" {
            (format!("let x = make{s}() else return 9;"), "x")
        } else {
            (format!("let x = make{s}();"), "x")
        };
        v.push(mk("local", false, false, false, false, String::new(), setup, "x".into(), format!("let x = {call};"), "x".into()));
        v.push(mk("call", false, false, false, true, String::new(), String::new(), format!("make{s}()"), String::new(), format!("make{s}()")));
    }
    if let Some(i) = k.init {
        if s != "plain" {
            v.push(mk("static", true, false, false, false, String::new(), String::new(), format!("s{s}"), String::new(), String::new()));
        }
        v.push(mk("static-field", true, false, false, false, String::new(), String::new(), format!("sw{s}.f"), String::new(), String::new()));
        v.push(mk("static-elem", true, false, false, false, String::new(), String::new(), format!("sa{s}[0]"), String::new(), String::new()));
        v.push(mk("call-field", false, false, false, true, String::new(), String::new(), format!("makewrap{s}().f"), String::new(), format!("makewrap{s}().f")));
        let _ = i;
    }
    if !matches!(s, "borrow" | "borrowmut") {
        v.push(mk("behind-&", true, false, false, false, format!("r: &Wrap{s}"), String::new(), "r.f".into(), format!("let w = Wrap{s}(f: make{s}());"), "&w".into()));
        v.push(mk("behind-&mut", true, true, false, false, format!("r: &mut Wrap{s}"), String::new(), "r.f".into(), format!("let mut w = Wrap{s}(f: make{s}());"), "&mut w".into()));
        v.push(mk("param-field", false, false, false, false, format!("w: Wrap{s}"), String::new(), "w.f".into(), String::new(), format!("Wrap{s}(f: make{s}())")));
        v.push(mk("param-elem", false, false, true, false, format!("xs: [2]{ty}"), String::new(), "xs[0]".into(), String::new(), format!("[make{s}(), make{s}()]")));
        v.push(mk("elem-behind-&", true, false, true, false, format!("r: &Arr{s}"), String::new(), "r.xs[0]".into(), format!("let a = Arr{s}(xs: [make{s}(), make{s}()]);"), "&a".into()));
    }
    v
}

#[derive(Clone)]
struct Probe {
    cell: String,
    text: String,
    allow: bool,
    main_setup: String,
    probe_ret: String,
    main_args: String,
}

fn body_for(k: &Kind, p: &Place, use_: &str) -> Option<String> {
    let s = k.s;
    let setup = &p.setup;
    // A maker that can fail, used as a bare expression, is bound first so the failure is handled.
    let (e_owned, pre0) = if (s == "own" || s == "list") && p.expr.starts_with(&format!("make{s}()")) && p.temp {
        ("m9".to_string(), format!("let m9 = {} else return 9; ", p.expr))
    } else {
        (p.expr.clone(), String::new())
    };
    let e = &e_owned;
    // Returning the kind itself: the failing maker's other way is the function's own failure.
    let setup_owned;
    let setup = if use_ == "ret" {
        setup_owned = setup.replace("else return 9", "else fail OutOfMemory()");
        &setup_owned
    } else {
        setup
    };
    let pre = if setup.is_empty() { pre0 } else { format!("{pre0}{setup} ") };
    let b = match use_ {
        "tofn" => format!("return sink{s}({e});"),
        "ret" => format!("return {e};"),
        "let" => format!("let y = {e}; return sink{s}(y);"),
        "assign" => format!("let y: {}; y = {e}; return sink{s}(y);", k.ty),
        "literal" => format!("let wl = Wrap{s}(f: {e}); return sink{s}(wl.f);"),
        "capture" => format!("return applyinc(|v| v +% sink{s}({e}), 1);"),
        "send" => format!("ch{s}.send({e}); return 9;"),
        "start" => {
            if matches!(s, "own" | "list" | "plain") {
                format!("let t = work{s}.start({e}) else {{ let _ = sink{s}({e}); return 9; }} return t.wait();")
            } else {
                format!("let t = work{s}.start({e}) else return 9; return t.wait();")
            }
        }
        "defer" => format!("defer {{ let _ = sink{s}({e}); }} return 9;"),
        "replace" => {
            if k.make {
                if matches!(s, "own" | "list") {
                    format!("let nw = make{s}() else return 9; return sink{s}({e}.replace(nw));")
                } else {
                    format!("return sink{s}({e}.replace(make{s}()));")
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };
    Some(format!("{pre}{b}"))
}

fn expected(k: &Kind, p: &Place, use_: &str) -> bool {
    if use_ == "replace" && k.plain {
        return p.mut_ok;
    }
    if use_ == "capture" {
        if matches!(p.name, "static" | "static-field" | "static-elem") {
            return false;
        }
        if k.plain {
            return true;
        }
        return p.temp && p.name == "call" && k.s != "locked";
    }
    if k.plain {
        return true;
    }
    // (capture is decided above)
    if use_ == "replace" {
        // Putting a value back may take the old one out, but only out of a place that can be written:
        // behind a &mut. A static or an immutable parameter's field is not written, plain or not.
        return p.mut_ok;
    }
    if p.shared {
        return false;
    }
    if p.elem {
        return false;
    }
    if p.temp && p.name == "call-field" {
        return false;
    }
    true
}

fn probes_for(k: &Kind, not_built: &mut Vec<String>) -> Vec<Probe> {
    let s = k.s;
    let mut out = vec![];
    let uses = ["tofn", "ret", "let", "assign", "literal", "capture", "send", "start", "defer"];
    for p in places(k) {
        for u in uses {
            if u == "capture" && p.temp && matches!(s, "own" | "list") {
                not_built.push(format!("{s} {} capture: a failing maker inside a closure whose type cannot fail", p.name));
                continue;
            }
            if u == "send" && s != "plain" {
                not_built.push(format!("{s} {} send: a channel carries wire values only", p.name));
                continue;
            }
            if u == "start" && matches!(s, "started" | "lent" | "borrow" | "borrowmut") {
                not_built.push(format!("{s} {} start: no entry for this kind here", p.name));
                continue;
            }
            if u == "ret" && p.temp {
                continue;
            }
            let Some(body) = body_for(k, &p, u) else { continue };
            let ret = if u == "ret" { k.ty.to_string() } else { "u64".to_string() };
            let ret_head = if u == "ret" && matches!(s, "own" | "list") && p.name == "local" {
                format!("{ret} else OutOfMemory")
            } else if u == "ret" && matches!(s, "borrow" | "borrowmut") {
                format!("{ret} from x")
            } else {
                ret.clone()
            };
            let text = format!("fn probe_N({}) -> {} {{ {} }}", p.params, ret_head, body);
            out.push(Probe { cell: format!("{} {} {}", s, p.name, u), text, allow: expected(k, &p, u), main_setup: p.main_setup.clone(), probe_ret: ret, main_args: p.main_args.clone() });
        }
        if (p.name == "static-field" || p.name == "behind-&" || p.name == "behind-&mut" || p.name == "param-field") && k.make {
            if let Some(body) = body_for(k, &p, "replace") {
                out.push(Probe { cell: format!("{} {} replace", s, p.name), text: format!("fn probe_N({}) -> u64 {{ {} }}", p.params, body), allow: expected(k, &p, "replace"), main_setup: p.main_setup.clone(), probe_ret: "u64".into(), main_args: p.main_args.clone() });
            }
        }
    }
    // Match bindings: an owned optional or union moves its payload into the binding;
    // the same optional as a static, or behind a &, does not.
    let arm = format!("match SCR {{ .some(v) => {{ return sink{s}(v); }} .none => {{ return 9; }} }}");
    let specials: Vec<(&str, String, String, String, String, bool, String)> = vec![
        ("match-param", format!("o: optional[{}]", k.ty), String::new(), arm.replace("SCR", "o"), format!("x: {}", k.ty), false, ".some(x)".into()),
        ("match-param-union", format!("o: U{s}"), String::new(), arm.replace("SCR", "o").replace(".none", ".none"), "x".into(), false, format!("U{s}.some(x)")),
        ("match-behind-&", format!("r: &UW{s}"), String::new(), arm.replace("SCR", "r.u"), "&r".into(), true, String::new()),
    ];
    for (name, params, _setup, body, _margs, shared, _x) in specials {
        let main_args = match name {
            "match-param" => ".some(x)".to_string(),
            "match-param-union" => format!("U{s}.some(x)"),
            "match-behind-&" => "&r".to_string(),
            _ => String::new(),
        };
        let main_setup = if name == "match-behind-&" { format!("let r = UW{s}(u: U{s}.none);") } else { String::new() };
        out.push(Probe { cell: format!("{s} {name} match"), text: format!("fn probe_N({params}) -> u64 {{ {body} }}"), allow: k.plain || !shared, main_setup, probe_ret: "u64".into(), main_args });
    }
    if let Some(i) = k.init {
        if s != "plain" {
            out.push(Probe { cell: format!("{s} match-static match"), text: format!("fn probe_N() -> u64 {{ {} }}", arm.replace("SCR", &format!("so{s}"))), allow: false, main_setup: String::new(), probe_ret: "u64".into(), main_args: String::new() });
            let _ = i;
        }
    }
    if !k.make && !k.plain {
        for w in ["local", "call"] {
            not_built.push(format!("{s} {w}: {}", if s == "started" { "only as a parameter or a start result" } else { "only as a parameter" }));
        }
    }
    for w in k.skip {
        not_built.push(format!("{s}: {w}"));
    }
    out
}

fn accepted(d: &Doc, reader: &Arc<Reader>, probes: &[Probe]) -> Vec<Vec<(String, String)>> {
    let (out, syntax) = accepted_once(d, reader, probes);
    if syntax && probes.len() > 1 {
        let mid = probes.len() / 2;
        let mut both = accepted(d, reader, &probes[..mid]);
        both.extend(accepted(d, reader, &probes[mid..]));
        return both;
    }
    out
}

fn accepted_once(d: &Doc, reader: &Arc<Reader>, probes: &[Probe]) -> (Vec<Vec<(String, String)>>, bool) {
    let mut text = PREAMBLE.to_string();
    for k in KINDS {
        text.push_str(&decls(k));
    }
    let mut ranges = vec![];
    for (i, p) in probes.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&p.text.replace("probe_N", &format!("probe_{i}")));
        text.push('\n');
        ranges.push((start, text.matches('\n').count()));
    }
    if let Ok(path) = std::env::var("MOVE_MATRIX_DUMP") {
        let _ = std::fs::write(&path, &text);
    }
    let files = vec![("movematrix.gab".to_string(), text)];
    let mut s = crate::sem::top::check(crate::sem::source::sources(d, &files), reader);
    let mut out: Vec<Vec<(String, String)>> = vec![vec![]; probes.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, out: &mut Vec<Vec<(String, String)>>| {
        if file == "movematrix.gab" {
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    out[i].push((name.to_string(), text.to_string()));
                }
            }
        }
    };
    let mut syntax = false;
    for r in s.refusals() {
        syntax |= r.file == "movematrix.gab" && r.name == "syntax";
        mark(r.line, &r.file, &r.name, &r.text, &mut out);
    }
    let rep = bor::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut out);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut out);
    }
    (out, syntax)
}

/// Run one accepted-where-refused probe under `--check` (and plain) with a harness main
/// that calls it once, where the harness can be built from makers alone.
fn check_run(d: &Doc, reader: &Arc<Reader>, p: &Probe, idx: usize) -> String {
    let stem = format!("mm{idx}");
    let dir = std::path::PathBuf::from("prototype/emit-out");
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join(format!("{stem}.gab"));
    let mut text = PREAMBLE.to_string();
    for k in KINDS {
        text.push_str(&decls(k));
    }
    text.push_str(&p.text.replace("probe_N", "probe_0"));
    text.push_str(&format!("\nfn main() -> u8 on start {{ {} let r = probe_0({}); {} return 0; }}\n", p.main_setup, p.main_args, if p.probe_ret == "u64" { "let _ = r;" } else { "let _ = r;" }));
    if std::fs::write(&path, &text).is_err() {
        return "not run: file".into();
    }
    let path_s = path.to_string_lossy().into_owned();
    let run = |check: bool, stem: &str| -> String {
        let cli = crate::emit::driver::Cli { simulated_machine: false, files: vec![path_s.clone()], target: crate::emit::cx::Target::X86, out: None, check, unchecked: true, refused_too: true, gpu: false, opt: true, sanitize: None, after: vec![] };
        let Some((s, pp, _proved_checks, _facts)) = crate::emit::driver::load_checked_pub(d, reader, &cli) else { return "load failed".into() };
        let (mut cx, _) = crate::emit::driver::build_for_fuzz(s, pp, &cli);
        cx.finish();
        if !cx.errors.is_empty() {
            return format!("compiler: {}", cx.errors[0]);
        }
        let ll = crate::emit::driver::assemble_pub(&mut cx);
        match crate::emit::driver::compile_exe_pub(&ll, stem) {
            Ok(exe) => {
                let (c, o) = crate::emit::driver::run_process_pub(&exe, 10);
                format!("exit {c} {}", o.trim())
            }
            Err(e) => format!("compile: {e}"),
        }
    };
    format!("plain [{}], --check [{}]", run(false, &format!("{stem}p")), run(true, &format!("{stem}c")))
}

pub fn run(d: &Doc, reader: &Arc<Reader>) -> bool {
    let mut probes: Vec<Probe> = vec![];
    let mut not_built: Vec<String> = vec![];
    for k in KINDS {
        probes.extend(probes_for(k, &mut not_built));
    }
    println!("move-matrix: {} probes, {} not built", probes.len(), not_built.len());
    for n in &not_built {
        println!("move-matrix not-built {n}");
    }
    if let Ok(n) = std::env::var("MOVE_MATRIX_LIMIT") {
        probes.truncate(n.parse().unwrap_or(usize::MAX));
    }
    let chunk: usize = std::env::var("MOVE_MATRIX_CHUNK").ok().and_then(|v| v.parse().ok()).unwrap_or(300);
    let jobs: Vec<Vec<Probe>> = probes.chunks(chunk).map(|c| c.to_vec()).collect();
    eprintln!("move-matrix: {} jobs", jobs.len());
    let verdicts = work::each_of(8, jobs, |job| {
        let t0 = std::time::Instant::now();
        let r = accepted(d, reader, &job);
        eprintln!("move-matrix job done in {:.1}s", t0.elapsed().as_secs_f32());
        r
    });
    let refusals: Vec<Vec<(String, String)>> = verdicts.into_iter().flatten().collect();
    let (mut agreed_refuse, mut agreed_allow, mut holes, mut false_refusals) = (0usize, 0usize, 0usize, 0usize);
    let mut hole_idx: Vec<usize> = vec![];
    for (i, p) in probes.iter().enumerate() {
        let r = refusals.get(i).cloned().unwrap_or_default();
        match (p.allow, r.is_empty()) {
            (true, true) => agreed_allow += 1,
            (false, false) => agreed_refuse += 1,
            (false, true) => {
                holes += 1;
                hole_idx.push(i);
                println!("FINDING hole {} (accepted, the document refuses it)\n{}", p.cell, p.text);
            }
            (true, false) => {
                false_refusals += 1;
                println!("QUESTION false-refusal {} refused {:?}\n{}", p.cell, r.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>(), p.text);
            }
        }
    }
    for &i in &hole_idx {
        let p = &probes[i];
        let can = !p.main_args.is_empty() || p.text.contains("()");
        let note = if can || p.main_setup.is_empty() { check_run(d, reader, p, i) } else { "not run: no harness arguments".into() };
        println!("move-matrix hole-check {}: {}", p.cell, note);
    }
    println!("move-matrix: {agreed_allow} allowed as the document says, {agreed_refuse} refused as the document says, {holes} holes, {false_refusals} false refusals (questions), {} not built", not_built.len());
    holes == 0 && false_refusals == 0
}
