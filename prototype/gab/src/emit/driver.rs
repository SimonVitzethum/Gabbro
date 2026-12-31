//! Commands: emit, run, run-tests, run-fuzz. Processes are started here and nowhere else.
use super::types::Bind;
use super::cx::*;
use super::types::*;
use crate::base::doc::{read, Doc};
use crate::base::tree::Reader;
use crate::sem::{self, Sem};
use crate::vc::prog::*;
use std::collections::{HashMap, HashSet};
use std::io::Write;
use super::val::deref_ty_pub;
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

pub struct Cli {
    pub simulated_machine: bool,
    pub files: Vec<String>,
    pub target: Target,
    pub out: Option<String>,
    pub check: bool,
    pub unchecked: bool,
    /// Run and tested modules the checker refused anyway (compiler work);
    /// without it a refused module is named, counted and fails the run.
    pub refused_too: bool,
    pub gpu: bool,
    pub opt: bool,
    pub sanitize: Option<String>,
    pub after: Vec<String>,
}

fn parse(args: &[String], commands: &[&str]) -> Cli {
    let mut c = Cli {
        simulated_machine: std::env::var("GAB_SIMULATED").map(|v| !v.is_empty() && v != "0").unwrap_or(false),
        files: vec![],
        target: Target::X86,
        out: None,
        check: false,
        unchecked: false,
        refused_too: std::env::var("GAB_REFUSED_TOO").map(|v| !v.is_empty() && v != "0").unwrap_or(false),
        gpu: false,
        opt: true,
        sanitize: std::env::var("GAB_SANITIZE").ok().filter(|s| !s.is_empty()),
        after: vec![],
    };
    let mut i = 0usize; // the command word was consumed by the caller
    let mut stopped = false;
    while i < args.len() {
        let a = &args[i];
        if stopped {
            c.after.push(a.clone());
        } else if a == "--" {
            stopped = true;
        } else if a == "--check" {
            c.check = true;
        } else if a == "--unchecked" {
            c.unchecked = true;
        } else if a == "--refused-too" {
            c.refused_too = true;
            c.unchecked = true;
        } else if a == "--simulated-machine" {
            c.simulated_machine = true;
        } else if a == "--gpu" {
            c.gpu = true;
            c.target = Target::Ptx;
        } else if a == "--no-opt" {
            c.opt = false;
        } else if a == "--release" {
            c.opt = true;
        } else if a == "--asan" {
            c.sanitize = Some("address".into());
        } else if a == "--tsan" {
            c.sanitize = Some("thread".into());
        } else if let Some(san) = a.strip_prefix("--sanitize=") {
            c.sanitize = Some(san.to_string());
        } else if a == "--target" {
            i += 1;
            c.target = match args.get(i).map(String::as_str) {
                Some("nvptx64") => Target::Ptx,
                _ => Target::X86,
            };
        } else if a.starts_with("--target=") {
            c.target = if a.contains("nvptx64") { Target::Ptx } else { Target::X86 };
        } else if a == "-o" {
            i += 1;
            c.out = args.get(i).cloned();
        } else if a.starts_with("-o") && a.len() > 2 {
            c.out = Some(a[2..].to_string());
        } else if commands.contains(&a.as_str()) && c.files.is_empty() {
            // A stray command word (the caller already consumed it).
        } else {
            c.files.push(a.clone());
        }
        i += 1;
    }
    c
}

fn base(p: &str) -> String {
    p.rsplit('/').next().unwrap_or(p).to_string()
}

fn read_files(files: &[String]) -> Vec<(String, String)> {
    files.iter().map(|f| (f.clone(), crate::crates::read(f).unwrap_or_else(|_| read(f)))).collect()
}

/// Load a program and, unless unchecked, refuse what the checker refuses in
/// any module the program reaches: the one check of `check::check_program`
/// (all passes, the vc over every reached module), never only the given
/// files and never only the passes that happen to run first.
fn load_checked(d: &Doc, reader: &Arc<Reader>, cli: &Cli) -> Option<(Sem, Prog, std::collections::HashSet<(String, i64)>, super::cx::LoadedFacts)> {
    let timing = std::env::var_os("GAB_TIMING").is_some();
    let mut mark = |what: &str, t: &std::time::Instant| {
        if timing {
            eprintln!("timing {what} {:.3} s", t.elapsed().as_secs_f32());
        }
    };
    let t0 = std::time::Instant::now();
    let files = read_files(&cli.files);
    let mut proved: HashSet<(String, i64)> = HashSet::new();
    let mut facts = super::cx::LoadedFacts::default();
    let s = if cli.unchecked {
        eprintln!("unchecked: the checker did not run (--unchecked)");
        sem::top::check(sem::source::sources_emit(d, &files), reader)
    } else {
        let flags = crate::vc::Flags { files_only: false, threads: 4, ..Default::default() };
        let checked = crate::check::check_program(d, reader, &files, &flags);
        mark("check_program", &t0);
        for r in &checked.reports {
            if r.pass == "bor" || r.pass == "vc" {
                facts.facts.extend(r.facts.clone());
            }
            if r.pass == "vc" {
                proved = r.notes.iter().filter_map(|n| {
                    let head = n.split(": needless check:").next()?;
                    let (file, l) = head.rsplit_once(':')?;
                    Some((file.to_string(), l.parse().ok()?))
                }).collect();
            }
        }
        let bad = crate::check::reached_refusals(&checked);
        if !bad.is_empty() {
            let take = if std::env::var_os("GAB_ALL_REFUSALS").is_some() { usize::MAX } else { 20 };
            for b in bad.iter().take(take) {
                eprintln!("refused: {b}");
            }
            eprintln!("the checker refuses this program ({} findings in reached modules)", bad.len());
            return None;
        }
        checked.sem
    };
    mark("sem", &t0);
    let t = std::time::Instant::now();
    let p = crate::vc::convert::program(&mut s.clone());
    mark("convert+clone", &t);
    Some((s, p, proved, facts))
}

fn parse_platform(cx: &mut Cx) {
    let text = std::fs::read_to_string("examples/language/platform/linux_x86_64.gab").unwrap_or_default();
    for cap in crate::base::rx::rx(r#"call\(name: "(\w+)", number: (-?\d+),"#).all(&text) {
        let _ = cap;
    }
    // Walk every `call(` and read its name, number and argument kinds.
    let bytes = text.as_bytes();
    let mut at = 0usize;
    while let Some(pos) = text[at..].find("call(name: \"").map(|i| i + at) {
        let rest = &text[pos..];
        let Some(rel_end) = rest[12..].find('"') else { break };
        let name_end = rel_end + 12;
        let after_name = &rest[name_end + 1..];
        let Some(num_cap) = crate::base::rx::rx(r", number: (-?\d+)").cap(after_name) else {
            at = pos + 4;
            continue;
        };
        let number: i64 = num_cap.g(1).parse().unwrap_or(0);
        let name = &rest[12..name_end];
        let mut kinds: Vec<String> = vec![];
        if let Some(arg_at) = after_name.find("arguments: [") {
            let start = arg_at + "arguments: [".len();
            let seg = &after_name[start..];
            let mut depth = 0i32;
            let mut end = seg.len();
            for (i, ch) in seg.char_indices() {
                match ch {
                    '[' | '(' => depth += 1,
                    ']' if depth == 0 => {
                        end = i;
                        break;
                    }
                    ']' | ')' => depth -= 1,
                    _ => {}
                }
            }
            kinds = split_kinds(&seg[..end]);
        }
        cx.syscalls.insert(name.to_string(), (number, kinds));
        at = pos + 4;
        let _ = bytes;
    }
    for cap in crate::base::rx::rx(r#"value\(name: "(\w+)", is: ([^)]+)\)"#).all(&text) {
        let v = cap.g(2).replace('_', "");
        let parsed = if let Some(hex) = v.strip_prefix("0x") {
            i128::from_str_radix(hex, 16).unwrap_or(0)
        } else {
            v.parse::<i128>().unwrap_or(0)
        };
        cx.platform_values.insert(cap.g(1).to_string(), parsed);
    }
}

fn split_kinds(seg: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in seg.chars() {
        match ch {
            '[' | '(' => {
                depth += 1;
                cur.push(ch);
            }
            ']' | ')' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if depth == 0 => {
                push_kind(&mut out, cur.trim());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    push_kind(&mut out, cur.trim());
    out
}

fn push_kind(out: &mut Vec<String>, k: &str) {
    if k.is_empty() {
        return;
    }
    if let Some(inner) = k.strip_prefix(".words(").and_then(|s| s.strip_suffix(')')) {
        let inner = inner.trim().trim_start_matches('[').trim_end_matches(']');
        for part in split_kinds(inner) {
            out.push(part);
        }
        return;
    }
    out.push(k.split_whitespace().collect::<Vec<_>>().join(" "));
}

fn on_name(p: &Prog, di: usize) -> Option<String> {
    let on = p.d(di).on.as_ref()?;
    match &on.k {
        K::Call(c) => {
            if let K::Id(n) = &c.f.k {
                return Some(n.to_string());
            }
            None
        }
        K::Id(n) => Some(n.to_string()),
        _ => None,
    }
}

fn in_files(p: &Prog, di: usize, bases: &HashSet<String>) -> bool {
    bases.is_empty() || bases.contains(&p.d(di).at.0.to_string())
}

fn concrete_sig(cx: &Cx, di: usize) -> bool {
    let Some(sig) = &cx.p.d(di).sig else { return false };
    sig.0.iter().all(|x| concrete(&x.1)) && concrete(&sig.1) && sig.2.as_ref().map_or(true, |t| concrete(t))
}

#[derive(Clone, PartialEq)]
enum Mode {
    Main,
    Tests(Vec<usize>),
    CpuKernels,
    Ptx,
}

/// The domains a host program declares, in declaration order, with the
/// `memory:` of each (its pool reservation) and whether its level is
/// secret (its blocks are erased on free). Domain 0 is the first declared
/// domain and the current domain of the entry thread; spawned threads
/// inherit it. A program that declares none gets one range of 1 GiB, as
/// the old per-block mmap had no stated bound. More than the pool table
/// holds (16) are dropped: their allocations would charge domain 0 --
/// prototypes declare one domain, and a program that needs the split
/// says so by declaring its domains.
fn gather_domains(cx: &mut Cx) {
    let mut doms: Vec<(u64, bool, u64)> = vec![];
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    'outer: for mi in cx.sem.all_mods() {
        for di in cx.sem.m(mi).all() {
            let d = cx.sem.d(di).clone();
            if &*d.kind != "declare" {
                continue;
            }
            let text = d.text();
            if !(text.contains(": domain(") || text.contains(":domain(")) {
                continue;
            }
            if !seen.insert(format!("{}|{}", cx.sem.m(d.m).name, d.name)) {
                continue;
            }
            let secret = text.contains(".secret");
            let mut cap: u64 = 1 << 30;
            let mut ready: u64 = 0;
            if let Some(node) = d.node.one("arguments") {
                for (an, ae) in crate::base::ast::args(&node) {
                    let v = cx.sem.const_value(&ae, d.m, 0).and_then(|v| u64::try_from(v).ok());
                    if an == Some(crate::base::name::name("memory")) {
                        if let Some(u) = v.filter(|u| *u > 0) {
                            cap = u.min(1 << 46);
                        }
                    } else if an == Some(crate::base::name::name("ready")) {
                        ready = v.unwrap_or(0).min(cap);
                    }
                }
            }
            doms.push((cap, secret, ready));
            if doms.len() >= 16 {
                break 'outer;
            }
        }
    }
    if doms.is_empty() {
        doms.push((1 << 30, false, 0));
    }
    cx.domains = doms.clone();
    if !cx.is_ptx() {
        let n = doms.len();
        let caps: Vec<String> = doms.iter().map(|(c, _, _)| format!("i64 {c}")).collect();
        let secs: Vec<String> = doms.iter().map(|(_, s, _)| format!("i64 {}", if *s { 1 } else { 0 })).collect();
        cx.globals.push(format!("@gab_dom_caps = global [{n} x i64] [{}]", caps.join(", ")));
        cx.globals.push(format!("@gab_dom_secrets = global [{n} x i64] [{}]", secs.join(", ")));
        // An internal constant: with one domain the loads of it in the
        // allocator fold away and the clamp of the current domain is
        // constant 0 (speed8 point 1c).
        cx.globals.push(format!("@gab_ndomains = internal constant i64 {n}"));
        cx.globals.push(format!("@gab_any_secret = internal constant i64 {}", if doms.iter().any(|d| d.1) { 1 } else { 0 }));
        // `ready` bytes of each domain stand in the image in `.bss`
        // (point 0b): a zeroinitializer there takes no room in the file,
        // the loader maps it with the program, and the start code
        // populates its pages before the entry begins. The tables are
        // padded to the pool table's sixteen domains so the runtime can
        // index them by domain without a bound check of its own.
        let mut sizes: Vec<String> = vec!["i64 0".to_string(); 16];
        let mut ptrs: Vec<String> = vec!["ptr null".to_string(); 16];
        for (i, (_, _, r)) in doms.iter().enumerate() {
            sizes[i] = format!("i64 {r}");
            // Above 1 GiB of `ready:` the image must not carry the array:
            // the kernel's exec can die on a huge `.bss` with no word
            // (speed8 point 2). There the start code reserves the pages
            // by mmap instead (`@gab_ready_reserve_all` in the runtime)
            // and refuses with a word where they cannot be had.
            if *r > 0 && *r <= (1 << 30) {
                let align: u64 = if *r >= (2 << 20) { 2 << 20 } else { 4096 };
                cx.globals.push(format!("@gab_ready_{i} = global [{r} x i8] zeroinitializer, section \".bss\", align {align}"));
                ptrs[i] = format!("ptr @gab_ready_{i}");
            }
        }
        cx.globals.push(format!("@gab_ready_sizes = global [16 x i64] [{}]", sizes.join(", ")));
        cx.globals.push(format!("@gab_ready_ptrs = global [16 x ptr] [{}]", ptrs.join(", ")));
    }
}

fn build_cx(s: Sem, p: Prog, proved_checks: std::collections::HashSet<(String, i64)>, facts: super::cx::LoadedFacts, cli: &Cli, mode: &Mode, files: &[String]) -> (Cx, Vec<String>) {
    let bases: HashSet<String> = files.iter().map(|f| f.clone()).collect();
    let mut cx = Cx::new(p, s, Opts {
        no_facts: std::env::var("GAB_NO_FACTS").is_ok(),
        no_memory: std::env::var("GAB_NO_MEMORY").is_ok(),
        no_noundef: std::env::var("GAB_NO_NOUNDEF").is_ok(),
        no_range: std::env::var("GAB_NO_RANGE").is_ok(),
        no_invariant: std::env::var("GAB_NO_INVARIANT").is_ok(),
        no_alias_scope: std::env::var("GAB_NO_ALIAS_SCOPE").is_ok(),
        no_loop_meta: std::env::var("GAB_NO_LOOP_META").is_ok(),
        check: cli.check,
        unchecked: cli.unchecked,
        simulated_machine: cli.simulated_machine,
        target: cli.target,
        optimize: cli.opt,
        dump_buffers: false,
        lane_order: super::cx::LaneOrder::Forward,
        case_kernel: None,
        case_params: None,
    });
    cx.proved_checks = proved_checks;
    for pf in &facts.facts {
        cx.facts_at.entry((pf.file.clone(), pf.line)).or_default().push(pf.clone());
        cx.facts_decl.entry(pf.decl).or_default().push(pf.clone());
    }
    if std::env::var_os("GAB_FACTS_DUMP").is_some() {
        for pf in &facts.facts {
            eprintln!("fact {}:{} d{} {} {:?}", pf.file, pf.line, pf.decl, pf.kind, pf.fact);
        }
    }
    parse_platform(&mut cx);
    gather_domains(&mut cx);
    let mut notes: Vec<String> = vec![];
    let root = |cx: &mut Cx, di: usize, notes: &mut Vec<String>, what: &str| {
        if cx.p.d(di).body.is_none() {
            notes.push(format!("{what} {} has no body", cx.p.full(di)));
            return;
        }
        if !concrete_sig(cx, di) {
            notes.push(format!("{what} {} is generic here; it is emitted where it is called", cx.p.full(di)));
            return;
        }
        let ii = cx.instance(di, &Default::default());
        if ii == usize::MAX {
            notes.push(format!("{what} {} could not be instantiated", cx.p.full(di)));
        }
    };
    match mode {
        Mode::Ptx => {
            for di in 0..cx.p.decls_len() {
                if &*&*cx.p.d(di).kind == "fn" && on_name(&cx.p, di).as_deref() == Some("grid") && in_files(&cx.p, di, &bases) {
                    if cx.p.d(di).gens.is_empty() {
                        root(&mut cx, di, &mut notes, "kernel");
                    } else {
                        let widths = dispatch_widths(&cx.p, di);
                        if widths.is_empty() {
                            notes.push(format!("kernel {} is generic here; no dispatch names a width", cx.p.full(di)));
                        }
                        for w in widths {
                            let mut bind: Bind = Bind::new();
                            for (g, _) in &cx.p.d(di).gens {
                                bind.insert(g.to_string(), Arc::new(Tk::C(w.clone())));
                            }
                            let ii = cx.instance(di, &bind);
                            if ii == usize::MAX {
                                notes.push(format!("kernel {} at {w} could not be instantiated", cx.p.full(di)));
                            }
                        }
                    }
                }
            }
        }
        Mode::Tests(list) => {
            for &di in list {
                root(&mut cx, di, &mut notes, "test");
            }
        }
        Mode::Main | Mode::CpuKernels => {
            let mut starts: Vec<usize> = vec![];
            let mut kernels: Vec<usize> = vec![];
            for di in 0..cx.p.decls_len() {
                if &*cx.p.d(di).kind != "fn" || !in_files(&cx.p, di, &bases) {
                    continue;
                }
                match on_name(&cx.p, di).as_deref() {
                    Some("start") => starts.push(di),
                    Some("grid") => kernels.push(di),
                    _ => {}
                }
            }
            if *mode == Mode::Main && !starts.is_empty() {
                for di in &starts {
                    root(&mut cx, *di, &mut notes, "entry");
                }
            } else if *mode == Mode::CpuKernels && !kernels.is_empty() {
                for di in &kernels {
                    if cx.p.d(*di).gens.is_empty() {
                        root(&mut cx, *di, &mut notes, "kernel");
                    } else {
                        for w in dispatch_widths(&cx.p, *di) {
                            let mut bind: Bind = Bind::new();
                            for (g, _) in &cx.p.d(*di).gens {
                                bind.insert(g.to_string(), Arc::new(Tk::C(w.clone())));
                            }
                            let _ = cx.instance(*di, &bind);
                        }
                    }
                }
            } else if starts.is_empty() && kernels.is_empty() {
                // A library: emit what the given files define. A generic
                // template stands only through its instances at call sites.
                for di in 0..cx.p.decls_len() {
                    if &*&*cx.p.d(di).kind == "fn" && cx.p.d(di).body.is_some() && cx.p.d(di).gens.is_empty() && in_files(&cx.p, di, &bases) {
                        root(&mut cx, di, &mut notes, "function");
                    }
                }
            } else {
                for di in &starts {
                    root(&mut cx, *di, &mut notes, "entry");
                }
                for di in &kernels {
                    if cx.p.d(*di).gens.is_empty() {
                        root(&mut cx, *di, &mut notes, "kernel");
                    } else {
                        for w in dispatch_widths(&cx.p, *di) {
                            let mut bind: Bind = Bind::new();
                            for (g, _) in &cx.p.d(*di).gens {
                                bind.insert(g.to_string(), Arc::new(Tk::C(w.clone())));
                            }
                            let _ = cx.instance(*di, &bind);
                        }
                    }
                }
            }
            let _ = cx.p.order_all().to_vec();
        }
    }
    (cx, notes)
}

fn statics_init(cx: &mut Cx) -> Option<(String, usize)> {
    let used = cx.statics_used.clone();
    let n_used = used.len();
    let mut lines: Vec<String> = vec!["define void @gab_init_statics() {".into(), "entry:".into()];
    // One initialization function holds every static: value counters continue across them.
    let mut base_n = 0usize;
    let mut base_bb = 0usize;
    for di in used {
        let Some(val) = cx.p.d(di).val.clone() else { continue };
        let Some(t) = cx.p.d(di).ty.clone() else { continue };
        let info = FnInfo {
            decl: di,
            bind: Default::default(),
            name: "__init".into(),
            params: vec![],
            result: Arc::new(Tk::N("unit".into(), vec![], None, None)),
            error: None,
            body: None,
            kernel: false,
            env_ty: None,
        frame_bytes: 0,
        };
        let sname = cx.p.d(di).name.to_string();
        let sline = cx.p.d(di).line;
        let mut f = FnCtx::new_ctx(cx, info);
        f.n = base_n;
        f.bb = base_bb;
        let err: Option<String> = match super::val::value(&mut f, &val) {
            Ok(v) => {
                let gname = format!("@gab_static_{di}");
                match super::bin::convert_val(&mut f, v, &t, 0) {
                    Ok(cv) => {
                        f.finish();
                        lines.extend(f.lines.iter().cloned());
                        let from = f.lines.len();
                        // store_value appends to f; collect its tail.
                        super::expr::store_value(&mut f, &t, &gname, &cv.v);
                        lines.extend(f.lines.iter().skip(from).cloned());
                        None
                    }
                    Err(e) => Some(format!("not translated: static at {sline} ({e})")),
                }
            }
            Err(e) => Some(format!("not translated: static {sname} at {sline} ({e})")),
        };
        base_n = f.n;
        base_bb = f.bb;
        drop(f);
        if let Some(msg) = err {
            cx.errors.push(msg);
        }
    }
    lines.push("  ret void".into());
    lines.push("}".into());
    Some((lines.join("\n"), n_used))
}

fn escape_bytes(s: &[u8]) -> String {
    let mut out = String::new();
    for &b in s {
        match b {
            b'"' => out.push_str("\\22"),
            b'\\' => out.push_str("\\5C"),
            0x20..=0x7e => out.push(b as char),
            _ => out.push_str(&format!("\\{b:02X}")),
        }
    }
    out.push_str("\\00");
    out
}

/// The computed stack need of one declaration, by the key the rules pass records.
fn need_of(needs: &std::collections::BTreeMap<String, u64>, cx: &Cx, di: usize) -> Option<u64> {
    let d = cx.p.d(di);
    let key = format!("{}|{}|{}", cx.p.m(d.m).name, d.owner, d.name);
    needs.get(&key).copied()
}

/// The table of thread start routines and their computed stack needs, for
/// `@gab_spawn` in the runtime. Entries without a recorded need stay out and
/// keep the system's default stack.
/// The deepest sum of emitted frame sizes along direct call edges from `entry`. Declarations that call each other count
/// once each, all of them: no way without a repetition is deeper. Each declaration is visited once (Tarjan).
fn computed_deepest(cx: &Cx, entry: usize, frames: &std::collections::HashMap<usize, u64>) -> u64 {
    struct Walk<'a> {
        cx: &'a Cx,
        frames: &'a std::collections::HashMap<usize, u64>,
        /// When each was found.
        found: std::collections::HashMap<usize, usize>,
        waiting: Vec<usize>,
        /// The need of those whose group is known.
        need: std::collections::HashMap<usize, u64>,
    }
    fn visit(w: &mut Walk, d: usize) -> usize {
        let at = w.found.len();
        w.found.insert(d, at);
        w.waiting.push(d);
        let mut low = at;
        let cx = w.cx;
        for c in cx.edges.get(&d).into_iter().flatten() {
            if w.need.contains_key(c) {
                continue;
            }
            let back = match w.found.get(c) {
                Some(found) => *found,
                None => visit(w, *c),
            };
            low = low.min(back);
        }
        if low == at {
            let from = w.waiting.iter().rposition(|x| *x == d).unwrap();
            let group = w.waiting.split_off(from);
            let mut below = 0;
            let mut own = 0u64;
            for g in &group {
                own += w.frames.get(g).copied().unwrap_or(0);
                for c in cx.edges.get(g).into_iter().flatten() {
                    below = below.max(w.need.get(c).copied().unwrap_or(0));
                }
            }
            for g in group {
                w.need.insert(g, own + below);
            }
        }
        low
    }
    let mut w = Walk { cx, frames, found: Default::default(), waiting: vec![], need: Default::default() };
    visit(&mut w, entry);
    w.need.get(&entry).copied().unwrap_or(0)
}

/// The stack a thread entry is given, beside the runtime's own share: the deeper of the
/// checker's computed need and the deepest path of emitted frames. The runtime adds its own counted share (see runtime.rs).
fn used_need(cx: &Cx, decl: usize, checker: u64) -> u64 {
    let mut frames: std::collections::HashMap<usize, u64> = std::collections::HashMap::new();
    for fi in &cx.fns {
        let e = frames.entry(fi.decl).or_insert(0);
        *e = (*e).max(fi.frame_bytes);
    }
    let computed = computed_deepest(cx, decl, &frames);
    if computed == 0 {
        return checker;
    }
    // No padding guess: the counted frame sizes hold the allocas alone,
    // so this first bake can stand under the true frames. The build
    // then reads the frames of the linked binary, replaces the baked
    // need by the measured way over the real call graph and links
    // again until the two agree (see build()).
    let mut used = computed.max(checker);
    // Test hook for the exact-stack check: bake half the need so the
    // half-size stack must fault (see the speed12 point 3 test).
    if std::env::var_os("GAB_STACK_TEST_HALVE").is_some() {
        used /= 2;
    }
    if std::env::var("GAB_DEBUG").is_ok() {
        eprintln!("computed need decl={} computed={} checker={} used={}", decl, computed, checker, used);
    }
    used
}

fn stack_table(cx: &mut Cx, needs: &std::collections::BTreeMap<String, u64>) -> Vec<String> {
    let mut rows: Vec<String> = vec![];
    let mut seen: HashSet<usize> = HashSet::new();
    for t in cx.trampolines.clone() {
        let Some(at) = t.find("@gab_tramp_") else { continue };
        let rest = &t[at + 11..];
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        let Ok(ii) = digits.parse::<usize>() else { continue };
        if !seen.insert(ii) || ii >= cx.fns.len() {
            continue;
        }
        let info = cx.fns[ii].clone();
        let Some(checker_need) = need_of(needs, cx, info.decl) else { continue };
        let need = used_need(cx, info.decl, checker_need);
        let gname = format!("@.gab.ename{ii}");
        if cx.global_seen.insert(format!("ename{ii}")) {
            cx.strings.push((gname.clone(), cx.p.full(info.decl)));
        }
        rows.push(format!("%gab.stackent {{ ptr @gab_tramp_{ii}, i64 {need}, ptr {gname} }}"));
    }
    let n = rows.len();
    if n == 0 {
        return vec![
            "@gab_stack_table_n = global i64 0".into(),
            "@gab_stack_table = global [1 x %gab.stackent] [%gab.stackent { ptr null, i64 0, ptr null }]".into(),
        ];
    }
    vec![
        format!("@gab_stack_table_n = global i64 {n}"),
        format!("@gab_stack_table = global [{n} x %gab.stackent] [{}]", rows.join(", ")),
    ]
}

/// Errors discovered while assembling (in static initializers, say) are reported like the rest.
fn report_new_errors(cx: &Cx, before: usize) -> bool {
    if cx.errors.len() > before {
        for e in cx.errors[before..].iter().take(50) {
            eprintln!("{e}");
        }
        eprintln!("build: {} not translated", cx.errors.len() - before);
        return false;
    }
    true
}

fn assemble(cx: &mut Cx, mode: Mode, test_list: &[usize], stacked: bool) -> String {
    // Statics are initialized after every function stands, so each used static is known;
    // an initializer may itself use a static or call a function, so this runs to a fixed point.
    let mut init_text: Option<String> = None;
    let needs = if cx.is_ptx() { std::collections::BTreeMap::new() } else { crate::pass::rules::limits::take_needs() };
    // Test-name globals are registered before the wrappers so the harness can use them.
    if let Mode::Tests(_) = mode {
        for (k, &di) in test_list.iter().enumerate() {
            let name = cx.p.full(di);
            cx.strings.push((format!("@.gab.tname{k}"), format!("gabtest {name} ")));
        }
        cx.strings.push(("@.gab.tpass".into(), "pass\n".into()));
        cx.strings.push(("@.gab.tfail".into(), "fail\n".into()));
    }
    // Wrappers first: they may register the types and globals they mention.
    let main_text = if cx.is_ptx() { String::new() } else { main_wrapper(cx, &mode, test_list, stacked, &needs) };
    let mut kernel_wraps: Vec<String> = vec![];
    let mut metas: Vec<(usize, String)> = vec![];
    if cx.is_ptx() {
        let mut id = 0usize;
        for info in cx.fns.clone() {
            if info.kernel {
                let (wrap, meta) = kernel_wrapper(cx, &info, id);
                kernel_wraps.push(wrap);
                metas.push((id, meta));
                id += 1;
            }
        }
    }
    if !cx.is_ptx() {
        cx.finish();
        let mut snap = statics_init(cx);
        loop {
            cx.finish();
            match &snap {
                Some((_, n)) if cx.statics_used.len() > *n => {
                    snap = statics_init(cx);
                }
                _ => break,
            }
        }
        init_text = snap.map(|(t, _)| t);
    }
    let mut out: Vec<String> = vec![];
    if cx.is_ptx() {
        out.push("target datalayout = \"e-i64:64-v16:16-v32:32-n16:32:64\"".into());
        out.push("target triple = \"nvptx64-nvidia-cuda\"".into());
    } else {
        out.push("target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"".into());
        out.push("target triple = \"x86_64-pc-linux-gnu\"".into());
    }
    if !cx.is_ptx() {
        out.push("%gab.stackent = type { ptr, i64, ptr }".into());
    }
    out.extend(cx.typedefs.iter().cloned());
    out.extend(cx.globals.iter().cloned());
    if let Mode::Tests(_) = mode {
        if cx.global_seen.insert("testfailures".into()) {
            out.push("@gab_test_failures = global i32 0".into());
        }
    }
    if !cx.is_ptx() {
        out.extend(stack_table(cx, &needs));
    }
    for (name, msg) in cx.strings.clone() {
        let n = msg.len() + 1;
        out.push(format!("{name} = private unnamed_addr constant [{n} x i8] c\"{}\"", escape_bytes(msg.as_bytes())));
    }
    for (name, bytes) in cx.binaries.clone() {
        let n = bytes.len() + 1;
        out.push(format!("{name} = private unnamed_addr constant [{n} x i8] c\"{}\"", escape_bytes(&bytes)));
    }
    out.push(super::runtime::declarations().to_string());
    if cx.is_ptx() {
        out.push(super::runtime::device_text().to_string());
    } else {
        let host = super::runtime::host_text_checked(cx.opts.check);
        out.push(if cx.opts.optimize && !cx.opts.check { super::runtime::without_injection(host) } else { host });
    }
    out.extend(cx.helpers.iter().cloned());
    out.extend(cx.vtables.iter().cloned());
    out.extend(cx.trampolines.iter().cloned());
    for info in cx.fns.clone() {
        if let Some(body) = &info.body {
            out.push(body.clone());
        }
    }
    if let Some(init) = init_text {
        out.push(init);
    }
    if cx.is_ptx() {
        out.extend(kernel_wraps);
        if !metas.is_empty() {
            out.push(format!("!nvvm.kernel = !{{{}}}", metas.iter().map(|m| format!("!{}", m.0)).collect::<Vec<_>>().join(", ")));
            for (_, meta) in &metas {
                out.push(meta.clone());
            }
        }
    } else {
        out.push(main_text);
    }
    let text = out.join("\n");
    // Host text gets the bounded alwaysinline marking (see
    // mark_alwaysinline_bounded): small hot helpers inline and specialize
    // under clang -O3 where the inlinehint threshold leaves them out of
    // line. The measured-stack check reads frames from the binary: an
    // inlined function contributes no frame of its own and its caller's
    // frame carries its locals, which is the stack it actually uses.
    // Functions whose declaration states a `costs` clause (the checker
    // proved termination against it): `willreturn mustprogress` in
    // mark_facts. Checked builds only - an unchecked build states the
    // clause without the proof behind it.
    let willret: std::collections::HashSet<String> = if cx.opts.unchecked || cx.opts.no_facts || std::env::var_os("GAB_NO_WILLRETURN").is_some() {
        std::collections::HashSet::new()
    } else {
        cx.fns.iter().filter(|i| cx.has_costs(i.decl)).map(|i| i.name.clone()).collect()
    };
    // `memory(argmem: ...)` per program function from its proven uses
    // (speed10 point 2): the transitive use set names reads and writes
    // by place ("" stands for self), so a function whose set touches
    // no argument pointee for writing may be marked read-only over
    // argmem, and one touching none at all none. Only the argmem
    // component is stated; other locations keep the default, so
    // allocation and globals stay unrestricted. PTX gets none (its
    // text is not host IR). GAB_MUTATE_MEMORY flips the first
    // argmem:read to argmem:none (the mutation must show in bench
    // outputs; the attr itself carries no trap).
    let memmap: std::collections::HashMap<String, String> = if cx.opts.unchecked || cx.opts.no_facts || cx.opts.no_memory || cx.is_ptx() {
        std::collections::HashMap::new()
    } else {
        let mutate = std::env::var_os("GAB_MUTATE_MEMORY").is_some();
        let mut done = false;
        let mut m: std::collections::HashMap<String, String> = std::collections::HashMap::new();
        let infos: Vec<super::cx::FnInfo> = cx.fns.clone();
        for info in infos.iter() {
            // Out-pointer functions store through %out.result/%out.failed
            // (argmem) by construction, and those places are not in the
            // parameter names the use sets are matched against; stating
            // any argmem restriction for them would be a wrong fact.
            if super::func::reg_result_lt(cx, info).is_none() {
                continue;
            }
            let uses = cx.effects_of(info.decl);
            let pnames: Vec<&str> = info.params.iter().map(|(n, _)| n.as_str()).collect();
            let on_arg = |p: &str| -> bool {
                p.is_empty() || p == "self" || p.starts_with("self.") || p.starts_with("self[") || pnames.iter().any(|n| *n == p || p.starts_with(&format!("{n}.")) || p.starts_with(&format!("{n}[")))
            };
            // A function that also touches a place behind no parameter
            // (a static, a global) may not be stated over argmem at all:
            // the attr would license loads of that state to move across
            // writes that reach it through other routes (sched tick_total).
            if uses.iter().any(|(_w, p)| !p.is_empty() && !on_arg(p)) {
                continue;
            }
            let read_arg = uses.iter().any(|(w, p)| &**w == "read" && on_arg(p));
            let write_arg = uses.iter().any(|(w, p)| matches!(&**w, "write" | "lock" | "shared") && on_arg(p));
            let attr = if write_arg {
                None
            } else if read_arg {
                if mutate && !done {
                    done = true;
                    Some("memory(argmem: none)".to_string())
                } else {
                    Some("memory(argmem: read)".to_string())
                }
            } else if info.params.iter().all(|(_, t)| { let abi = super::func::abi_param_type(cx, t).unwrap_or_default(); abi.starts_with('i') || abi.starts_with("double") || abi.starts_with("float") }) {
                // No pointer parameters: argmem is vacuous for the
                // scalars, so none is exact whatever else the body does.
                Some("memory(argmem: none)".to_string())
            } else {
                None
            };
            if let Some(a) = attr {
                m.insert(info.name.clone(), a);
            }
        }
        m
    };
    if cx.is_ptx() { mark_facts(&words_of_zero(&text), &willret, &memmap, &[]) } else { aligned(&mark_facts(&own_symbols(&mark_alwaysinline_bounded(&text)), &willret, &memmap, &cx.loop_trips)) }
}

/// Point-0 facts (speed9 note): attributes the checker/emitter knows hold,
/// given to LLVM at the one place host and device text are finished.
/// `nounwind` on every define: the module contains no invoke, landingpad
/// or resume (Gabbro has no unwinding; failures travel as values), so no
/// frame in the module ever unwinds. Perf-only for the optimizer's
/// legality of speculation/inlining; it asserts nothing about values.
/// `willreturn mustprogress` on the defines named in `willret`: their
/// declarations state a `costs` clause the checker proved termination
/// against (Cx::has_costs, lead-r53 facts harvest).
/// `memory(argmem: ...)` on the defines named in `memmap` (speed10
/// point 2): their proven use sets (Cx::effects_of) touch no argument
/// pointee for writing, or for reading either.
fn mark_facts(text: &str, willret: &std::collections::HashSet<String>, memmap: &std::collections::HashMap<String, String>, trips: &[(u32, i128)]) -> String {
    if std::env::var("GAB_NO_FACTS").is_ok() {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len() + 4096);
    for line in text.lines() {
        if line.starts_with("define ") {
            let mut l = line.to_string();
            let mut add = String::new();
            if !l.contains("nounwind") {
                add.push_str(" nounwind");
            }
            if !willret.is_empty() && !l.contains("willreturn") {
                if let Some(at) = l.find('@') {
                    let name: String = l[at + 1..].chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.').collect();
                    if willret.contains(&name) {
                        add.push_str(" willreturn mustprogress");
                    }
                }
            }
            if !memmap.is_empty() && !l.contains("memory(") {
                if let Some(at) = l.find('@') {
                    let name: String = l[at + 1..].chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.').collect();
                    if let Some(a) = memmap.get(&name) {
                        add.push_str(" ");
                        add.push_str(a);
                    }
                }
            }
            if !add.is_empty() {
                add.push(' ');
                if let Some(pos) = l.rfind('{') {
                    l.insert_str(pos, &add);
                }
            }
            out.push_str(&l);
            out.push('\n');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    // Resolve the cold-branch tokens of FnCtx::cbr to branch_weights nodes
    // with fresh numbers (above every metadata id already in the text).
    let mut out = if out.contains("!gabcold") {
        let mut max_id = 0u32;
        for line in out.lines() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix('!') {
                let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if let Ok(v) = num.parse::<u32>() {
                    if rest[num.len()..].starts_with(" =") {
                        max_id = max_id.max(v);
                    }
                }
            }
        }
        let (c1, c2) = (max_id + 1, max_id + 2);
        let mut o = out.replace("!gabcold1", &format!("!{c1}")).replace("!gabcold2", &format!("!{c2}"));
        o.push_str(&format!("!{c1} = !{{!\"branch_weights\", i32 1, i32 999}}\n"));
        o.push_str(&format!("!{c2} = !{{!\"branch_weights\", i32 999, i32 1}}\n"));
        o
    } else {
        out
    };
    // Resolve loop trip tokens (speed10 point 2), descending index so
    // `!gabloop1` cannot prefix-match `!gabloop10`.
    if !trips.is_empty() && out.contains("!gabloop") {
        let mut max_id = 0u32;
        for line in out.lines() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix('!') {
                let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if let Ok(v) = num.parse::<u32>() {
                    if rest[num.len()..].starts_with(" =") {
                        max_id = max_id.max(v);
                    }
                }
            }
        }
        let mut sorted: Vec<(u32, i128)> = trips.to_vec();
        sorted.sort_by(|a, b| b.0.cmp(&a.0));
        let mut defs = String::new();
        for (idx, trip) in sorted {
            max_id += 1;
            let lid = max_id;
            max_id += 1;
            let tid = max_id;
            out = out.replace(&format!("!gabloop{idx}\n"), &format!("!{lid}\n"));
            defs.push_str(&format!("!{lid} = !{{!{tid}}}\n!{tid} = !{{!\"llvm.loop.trip.count\", i64 {trip}}}\n"));
        }
        out.push_str(&defs);
    }
    // Resolve alias scope tokens (speed10 point 2).
    // Forms verified against opt -passes=verify (llvm-19):
    //   !alias.scope !{!S}        with !S = !{!S, !D}, !D = !{!"domain"}
    //   !noalias !{!S, ...}
    if out.contains("!gabsc") {
        let mut max_id = 0u32;
        for line in out.lines() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix('!') {
                let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if let Ok(v) = num.parse::<u32>() {
                    if rest[num.len()..].starts_with(" =") {
                        max_id = max_id.max(v);
                    }
                }
            }
        }
        let mut defs = String::new();
        if out.contains("!gabsc") {
            // Collect every (scope, domain) token in the text.
            let mut pairs: Vec<(u32, u32)> = vec![];
            let bytes = out.as_bytes();
            let mut i = 0;
            while i + 6 < bytes.len() {
                if &bytes[i..i + 6] == b"!gabsc" {
                    let mut j = i + 6;
                    let mut sc = String::new();
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        sc.push(bytes[j] as char);
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'_' {
                        j += 1;
                        let mut dom = String::new();
                        while j < bytes.len() && bytes[j].is_ascii_digit() {
                            dom.push(bytes[j] as char);
                            j += 1;
                        }
                        if let (Ok(a), Ok(b)) = (sc.parse::<u32>(), dom.parse::<u32>()) {
                            if !pairs.contains(&(a, b)) {
                                pairs.push((a, b));
                            }
                        }
                        i = j;
                        continue;
                    }
                }
                i += 1;
            }
            pairs.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
            let mut dom_ids: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
            for &(sc, dom) in &pairs {
                let dom_id = *dom_ids.entry(dom).or_insert_with(|| {
                    max_id += 1;
                    let d = max_id;
                    defs.push_str(&format!("!{d} = !{{!\"domain\"}}\n"));
                    d
                });
                max_id += 1;
                let sid = max_id;
                out = out.replace(&format!("!gabsc{sc}_{dom}"), &format!("!{sid}"));
                defs.push_str(&format!("!{sid} = !{{!{sid}, !{dom_id}}}\n"));
            }
        }
        out.push_str(&defs);
    }
    out
}
fn kernel_wrapper(cx: &mut Cx, info: &FnInfo, meta_id: usize) -> (String, String) {
    let wname = format!("gab_kernel_{}", info.name);
    let mut params: Vec<String> = vec![];
    let mut build: Vec<String> = vec![];
    let mut callargs: Vec<String> = vec![];
    let mut n = 0usize;
    // What a kernel gets through a borrow. Nobody writes what is lent for reading while it runs. What
    // is lent `&mut` has no other name in the lane, and without a barrier no lane may touch an element
    // that another one writes; with one, an element may go from lane to lane, which `noalias` denies.
    let waits = cx.fns.iter().any(|f| f.body.as_ref().is_some_and(|b| b.contains("nvvm.barrier") || b.contains("bar.") || b.contains("fence ")));
    let facts = |cx: &Cx, pt: &Ty| -> &'static str {
        let (mode, inner) = match &**pt {
            Tk::R(mode, inner) => (mode.to_string(), inner.clone()),
            _ => return "",
        };
        let element = match &*plain(&inner) {
            Tk::S(x) => x.clone(),
            _ => inner.clone(),
        };
        let quiet = !mode.contains("shared") && super::types::still(&cx.p, &element, 0);
        match (quiet, mode.contains("mut") || mode.contains("out")) {
            (true, false) => " noalias readonly",
            (true, true) if !waits => " noalias",
            _ => "",
        }
    };
    for (pname, pty) in &info.params {
        let pt = plain(pty);
        let slice_like = matches!(&*pt, Tk::S(_))
            || (matches!(&*pt, Tk::R(_, x) if matches!(&*plain(x), Tk::S(_))))
            || held(&pt).map_or(false, |(_, fat)| fat);
        let fact = facts(cx, &pt);
        if slice_like {
            let p = format!("%k{n}p");
            let l = format!("%k{n}l");
            params.push(format!("ptr addrspace(1){fact} {p}"));
            params.push(format!("i64 {l}"));
            let pc = format!("%k{n}c");
            let s1 = format!("%k{n}s");
            let s2 = format!("%k{n}v");
            build.push(format!("  {pc} = addrspacecast ptr addrspace(1) {p} to ptr"));
            build.push(format!("  {s1} = insertvalue %gab.slice undef, ptr {pc}, 0"));
            build.push(format!("  {s2} = insertvalue %gab.slice {s1}, i64 {l}, 1"));
            callargs.push(format!("%gab.slice {s2}"));
        } else if matches!(&*pt, Tk::R(..)) || super::func::param_by_ptr(&pt) {
            let p = format!("%k{n}p");
            params.push(format!("ptr addrspace(1){fact} {p}"));
            let pc = format!("%k{n}c");
            build.push(format!("  {pc} = addrspacecast ptr addrspace(1) {p} to ptr"));
            callargs.push(format!("ptr {pc}"));
        } else {
            let lt = cx.llty(&pt).unwrap_or_else(|_| "i64".into());
            let p = format!("%k{n}p");
            params.push(format!("{lt} {p}"));
            callargs.push(format!("{lt} {p}"));
        }
        let _ = pname;
        n += 1;
    }
    let res_lt = cx.llty(&plain(&info.result)).unwrap_or_else(|_| "i8".into());
    let mut lines: Vec<String> = vec![];
    lines.push(format!("define ptx_kernel void @{wname}({}) #0 {{", params.join(", ")));
    lines.push("entry:".into());
    lines.push(format!("  %out.res = alloca {res_lt}"));
    if info.error.is_some() {
        let elt = cx.llty(&plain(info.error.as_ref().unwrap())).unwrap_or_else(|_| "i8".into());
        lines.push(format!("  %out.err = alloca {elt}"));
    }
    lines.push("  %out.fail = alloca i8".into());
    lines.push("  store i8 0, ptr %out.fail".into());
    lines.extend(build);
    let mut all: Vec<String> = vec!["ptr %out.res".into(), "ptr %out.fail".into()];
    if info.error.is_some() {
        all.push("ptr %out.err".into());
    }
    all.extend(callargs);
    lines.push(format!("  call void @{}({})", info.name, all.join(", ")));
    lines.push("  ret void".into());
    lines.push("}".into());
    let meta = format!("!{meta_id} = !{{ptr @{wname}, !\"grid\", !\"block\", !\"shared\", i32 0}}");
    (lines.join("\n"), meta)
}

fn entry_instances(cx: &Cx, mode: &Mode) -> Vec<usize> {
    match mode {
        Mode::Main | Mode::CpuKernels => cx
            .fns
            .iter()
            .enumerate()
            .filter(|(_, i)| i.body.is_some() && (on_name(&cx.p, i.decl).as_deref() == Some("start") || i.kernel))
            .map(|(i, _)| i)
            .collect(),
        Mode::Tests(_) => vec![],
        Mode::Ptx => vec![],
    }
}

/// The record layout of a started entry: the same offsets the thread
/// trampolines of `ops` use (tid and header in the first 32 bytes, then the
/// arguments, then result, error and failed). The first context of a built
/// binary runs its entry through a record of this layout on its own stack.
fn first_layout(cx: &Cx, info: &FnInfo) -> (Vec<u64>, u64, u64, u64, u64) {
    let align8 = |x: u64| x.div_ceil(8) * 8;
    let mut off = 32u64;
    let mut arg_offsets = vec![];
    for (_, pt) in &info.params {
        off = align8(off);
        arg_offsets.push(off);
        let (s, _) = size_align(&cx.p, &plain(pt), 0).unwrap_or((8, 8));
        off += align8(s.max(1));
    }
    let res_off = align8(off.max(128));
    let (rs, _) = size_align(&cx.p, &plain(&info.result), 0).unwrap_or((1, 1));
    let err_off = res_off + align8(rs.max(1));
    let (es, _) = info.error.as_ref().and_then(|t| size_align(&cx.p, &plain(t), 0)).unwrap_or((0, 1));
    let fail_off = err_off + align8(es.max(1));
    (arg_offsets, res_off, err_off, fail_off, align8(fail_off + 8))
}

/// The thunk that calls the entry of the first context from its record.
fn first_thunk(cx: &mut Cx, info: &FnInfo, ii: usize) -> String {
    let name = format!("gab_first_{ii}");
    if !cx.global_seen.insert(format!("first{ii}")) {
        return name;
    }
    let (arg_offsets, res_off, err_off, fail_off, _) = first_layout(cx, info);
    let mut lines: Vec<String> = vec![format!("define ptr @{name}(ptr %rec) {{")];
    lines.push("entry:".into());
    lines.push(format!("  %res = getelementptr i8, ptr %rec, i64 {res_off}"));
    lines.push(format!("  %fail = getelementptr i8, ptr %rec, i64 {fail_off}"));
    let reg_lt = super::func::reg_result_lt(cx, info);
    let mut parts: Vec<String> = vec![];
    if reg_lt.is_none() {
        lines.push("  store i8 0, ptr %fail".into());
        parts.push("ptr %res".into());
        parts.push("ptr %fail".into());
        if info.error.is_some() {
            lines.push(format!("  %err = getelementptr i8, ptr %rec, i64 {err_off}"));
            parts.push("ptr %err".into());
        }
    }
    for (k, ((_, pt), aoff)) in info.params.iter().zip(arg_offsets.iter()).enumerate() {
        let slot = format!("%arg{k}");
        lines.push(format!("  {slot} = getelementptr i8, ptr %rec, i64 {aoff}"));
        if super::func::abi_by_ptr(cx, pt) && is_agg(&plain(pt)) {
            parts.push(format!("ptr {slot}"));
        } else {
            let lt = super::func::abi_param_type(cx, pt).unwrap_or_else(|_| "ptr".into());
            let v = format!("%v{k}");
            lines.push(format!("  {v} = load {lt}, ptr {slot}"));
            parts.push(format!("{lt} {v}"));
        }
    }
    if info.env_ty.is_some() {
        parts.push("ptr null".into());
    }
    match &reg_lt {
        Some(lt) => {
            lines.push(format!("  %callr = call {{ {lt}, i1 }} @{}({})", info.name, parts.join(", ")));
            lines.push(format!("  %callv = extractvalue {{ {lt}, i1 }} %callr, 0"));
            lines.push(format!("  %callf = extractvalue {{ {lt}, i1 }} %callr, 1"));
            lines.push(format!("  store {lt} %callv, ptr %res"));
            lines.push("  %callfb = zext i1 %callf to i8".into());
            lines.push("  store i8 %callfb, ptr %fail".into());
        }
        None => lines.push(format!("  call void @{}({})", info.name, parts.join(", "))),
    }
    lines.push("  ret ptr null".into());
    lines.push("}".into());
    cx.trampolines.push(lines.join("\n"));
    name
}

fn main_wrapper(cx: &mut Cx, mode: &Mode, test_list: &[usize], stacked: bool, needs: &std::collections::BTreeMap<String, u64>) -> String {
    let mut lines: Vec<String> = vec![];
    match mode {
        Mode::Ptx => return String::new(),
        Mode::Tests(_) => {
            lines.push("define i32 @main(i32 %argc, ptr %argv) {".into());
            lines.push("entry:".into());
            lines.push("  store i32 %argc, ptr @gab_argc".into());
            lines.push("  store ptr %argv, ptr @gab_argv".into());
            lines.push("  call void @gab_pool_populate_all()".into());
            lines.push("  call void @gab_init_statics()".into());
            for (k, &di) in test_list.iter().enumerate() {
                let Some(info) = cx.fns.iter().find(|x| x.decl == di).cloned() else { continue };
                let rt = plain(&info.result);
                let res_lt = cx.llty(&rt).unwrap_or_else(|_| "i8".into());
                let name = cx.p.full(di);
                lines.push(format!("  %tres{k} = alloca {res_lt}"));
                lines.push(format!("  %tfail{k} = alloca i8"));
                if info.error.is_some() {
                    let elt = cx.llty(&plain(info.error.as_ref().unwrap())).unwrap_or_else(|_| "i8".into());
                    lines.push(format!("  %terr{k} = alloca {elt}"));
                }
                // A test starts with every simulated device register at 0 (SYNTAX 17.1).
                for dev in cx.devices.clone() {
                    lines.push(format!("  call void @llvm.memset.p0.i64(ptr @{dev}, i8 0, i64 2048, i1 false)"));
                }
                let reg_lt = super::func::reg_result_lt(cx, &info);
                let mut cargs: Vec<String> = vec![];
                if reg_lt.is_none() {
                    lines.push(format!("  store i8 0, ptr %tfail{k}"));
                    cargs.push(format!("ptr %tres{k}"));
                    cargs.push(format!("ptr %tfail{k}"));
                    if info.error.is_some() {
                        cargs.push(format!("ptr %terr{k}"));
                    }
                }
                match &reg_lt {
                    Some(lt) => {
                        lines.push(format!("  %tcall{k} = call {{ {lt}, i1 }} @{}()", info.name));
                        lines.push(format!("  %tcallv{k} = extractvalue {{ {lt}, i1 }} %tcall{k}, 0"));
                        lines.push(format!("  %tcallf{k} = extractvalue {{ {lt}, i1 }} %tcall{k}, 1"));
                        lines.push(format!("  store {lt} %tcallv{k}, ptr %tres{k}"));
                        lines.push(format!("  %tcallfb{k} = zext i1 %tcallf{k} to i8"));
                        lines.push(format!("  store i8 %tcallfb{k}, ptr %tfail{k}"));
                    }
                    None => lines.push(format!("  call void @{}({})", info.name, cargs.join(", "))),
                }
                lines.push(format!("  %tf{k} = load i8, ptr %tfail{k}"));
                lines.push(format!("  %tbad{k} = icmp ne i8 %tf{k}, 0"));
                let good = if ntype(&rt) == "bool" {
                    lines.push(format!("  %tv{k} = load i1, ptr %tres{k}"));
                    lines.push(format!("  %tng{k} = xor i1 %tbad{k}, true"));
                    lines.push(format!("  %tg{k} = and i1 %tv{k}, %tng{k}"));
                    format!("%tg{k}")
                } else if ntype(&rt) == "unit" {
                    lines.push(format!("  %tg{k} = xor i1 %tbad{k}, true"));
                    format!("%tg{k}")
                } else {
                    lines.push(format!("  %tv{k} = load {res_lt}, ptr %tres{k}"));
                    lines.push(format!("  %tnz{k} = icmp ne {res_lt} %tv{k}, 0"));
                    lines.push(format!("  %tng{k} = xor i1 %tbad{k}, true"));
                    lines.push(format!("  %tg{k} = and i1 %tnz{k}, %tng{k}"));
                    format!("%tg{k}")
                };
                let msg_len = format!("gabtest {name} ").len();
                lines.push(format!("  call void @gab_write_all(i32 1, ptr @.gab.tname{k}, i64 {msg_len})"));
                lines.push(format!("  br i1 {good}, label %bbt{k}p, label %bbt{k}f"));
                lines.push(format!("bbt{k}p:"));
                lines.push("  call void @gab_write_all(i32 1, ptr @.gab.tpass, i64 5)".into());
                lines.push(format!("  br label %bbt{k}d"));
                lines.push(format!("bbt{k}f:"));
                lines.push("  call void @gab_write_all(i32 1, ptr @.gab.tfail, i64 5)".into());
                lines.push("  store i32 1, ptr @gab_test_failures".into());
                lines.push(format!("  br label %bbt{k}d"));
                lines.push(format!("bbt{k}d:"));
            }
            lines.push("  %code = load i32, ptr @gab_test_failures".into());
            lines.push("  ret i32 %code".into());
            lines.push("}".into());
            lines.join("\n")
        }
        Mode::Main => {
            lines.push("define i32 @main(i32 %argc, ptr %argv) {".into());
            lines.push("entry:".into());
            lines.push("  store i32 %argc, ptr @gab_argc".into());
            lines.push("  store ptr %argv, ptr @gab_argv".into());
            lines.push("  call void @gab_pool_populate_all()".into());
            if stacked {
                lines.push("  call void @gab_stack_report_init(i32 %argc, ptr %argv)".into());
            }
            lines.push("  call void @gab_init_statics()".into());
            let starts = entry_instances(cx, mode);
            let start = starts.iter().find(|&&i| on_name(&cx.p, cx.fns[i].decl).as_deref() == Some("start")).copied();
            match start {
                Some(ii) => {
                    let info = cx.fns[ii].clone();
                    let rt = plain(&info.result);
                    let res_lt = cx.llty(&rt).unwrap_or_else(|_| "i8".into());
                    // The places the result and the failed byte are read from.
                    let (res_place, failed_place) = if stacked {
                        // The first context: the entry runs on a stack of its
                        // computed need (`@gab_run_first`), never on the stack
                        // the system handed `main`. Its arguments are zeroes
                        // in a record, as they were in `main` before.
                        let need = used_need(cx, info.decl, need_of(needs, cx, info.decl).unwrap_or(1 << 20));
                        let thunk = first_thunk(cx, &info, ii);
                        let gname = format!("@.gab.firstname{ii}");
                        if cx.global_seen.insert(format!("firstname{ii}")) {
                            cx.strings.push((gname.clone(), cx.p.full(info.decl)));
                        }
                        let (_, res_off, _, fail_off, total) = first_layout(cx, &info);
                        lines.push(format!("  %rec = call ptr @gab_alloc_must(i64 {total})"));
                        lines.push(format!("  call void @llvm.memset.p0.i64(ptr %rec, i8 0, i64 {total}, i1 false)"));
                        lines.push(format!("  %resp = getelementptr i8, ptr %rec, i64 {res_off}"));
                        lines.push(format!("  %failp = getelementptr i8, ptr %rec, i64 {fail_off}"));
                        lines.push(format!("  %rc = call i32 @gab_run_first(ptr @{thunk}, ptr %rec, i64 {need}, ptr {gname})"));
                        lines.push("  %badstart = icmp ne i32 %rc, 0".into());
                        lines.push("  br i1 %badstart, label %exitfail, label %startdone".into());
                        lines.push("startdone:".into());
                        ("%resp".to_string(), "%failp".to_string())
                    } else {
                        lines.push(format!("  %res = alloca {res_lt}"));
                        lines.push("  %failed = alloca i8".into());
                        if info.error.is_some() {
                            let elt = cx.llty(&plain(info.error.as_ref().unwrap())).unwrap_or_else(|_| "i8".into());
                            lines.push(format!("  %err = alloca {elt}"));
                        }
                        let reg_lt = super::func::reg_result_lt(cx, &info);
                        let mut cargs: Vec<String> = vec![];
                        if reg_lt.is_none() {
                            lines.push("  store i8 0, ptr %failed".into());
                            cargs.push("ptr %res".into());
                            cargs.push("ptr %failed".into());
                            if info.error.is_some() {
                                cargs.push("ptr %err".into());
                            }
                        }
                        for (_, pt) in &info.params {
                            let ptt = plain(pt);
                            if ntype(&ptt) == "Handoff" {
                                let lt = cx.llty(&ptt).unwrap_or_else(|_| "i8".into());
                                lines.push(format!("  %hand = alloca {lt}"));
                                lines.push(format!("  %hv = load {lt}, ptr %hand"));
                                cargs.push(format!("{lt} %hv"));
                            } else {
                                cargs.push(zero_arg_text(cx, &ptt));
                            }
                        }
                        match &reg_lt {
                            Some(lt) => {
                                lines.push(format!("  %callr = call {{ {lt}, i1 }} @{}({})", info.name, cargs.join(", ")));
                                lines.push(format!("  %callv = extractvalue {{ {lt}, i1 }} %callr, 0"));
                                lines.push(format!("  %callf = extractvalue {{ {lt}, i1 }} %callr, 1"));
                                lines.push(format!("  store {lt} %callv, ptr %res"));
                                lines.push("  %callfb = zext i1 %callf to i8".into());
                                lines.push("  store i8 %callfb, ptr %failed".into());
                            }
                            None => lines.push(format!("  call void @{}({})", info.name, cargs.join(", "))),
                        }
                        ("%res".to_string(), "%failed".to_string())
                    };
                    let fb = f_load(&mut lines, &failed_place);
                    lines.push("  %f1 = icmp ne i8 %failedv, 0".replace("%failedv", &fb));
                    lines.push("  br i1 %f1, label %exitfail, label %exitcode".into());
                    lines.push("exitfail:".into());
                    lines.push("  ret i32 1".into());
                    lines.push("exitcode:".into());
                    if is_int(&ntype(&rt)) {
                        lines.push(format!("  %v = load {res_lt}, ptr {res_place}"));
                        let wdt: u32 = res_lt[1..].parse().unwrap_or(64);
                        if wdt == 32 {
                            lines.push(format!("  ret {res_lt} %v"));
                        } else if wdt < 32 {
                            lines.push(format!("  %c = zext {res_lt} %v to i32"));
                            lines.push("  ret i32 %c".into());
                        } else {
                            lines.push(format!("  %c = trunc {res_lt} %v to i32"));
                            lines.push("  ret i32 %c".into());
                        }
                    } else if ntype(&rt) == "bool" {
                        lines.push(format!("  %v = load i1, ptr {res_place}"));
                        lines.push("  %c32 = zext i1 %v to i32".into());
                        lines.push("  ret i32 %c32".into());
                    } else {
                        lines.push("  ret i32 0".into());
                    }
                }
                None => {
                    // CPU-way kernels, or no entry at all.
                    if let Some(s) = cpu_kernel_main(cx) {
                        lines.extend(s.lines);
                        lines.push("  ret i32 0".into());
                    } else {
                        lines.push("  ret i32 0".into());
                    }
                }
            }
            lines.push("}".into());
            lines.join("\n")
        }
        Mode::CpuKernels => {
            lines.push("define i32 @main(i32 %argc, ptr %argv) {".into());
            lines.push("entry:".into());
            lines.push("  store i32 %argc, ptr @gab_argc".into());
            lines.push("  store ptr %argv, ptr @gab_argv".into());
            lines.push("  call void @gab_pool_populate_all()".into());
            lines.push("  call void @gab_init_statics()".into());
            if let Some(s) = cpu_kernel_main(cx) {
                lines.extend(s.lines);
            }
            lines.push("  ret i32 0".into());
            lines.push("}".into());
            lines.join("\n")
        }
    }
}

trait TapPc {
    fn tap_pc(self) -> String;
}
impl TapPc for String {
    fn tap_pc(self) -> String {
        self
    }
}

fn f_load(lines: &mut Vec<String>, place: &str) -> String {
    lines.push(format!("  %failedv = load i8, ptr {place}"));
    "%failedv".into()
}

fn zero_arg_text(cx: &mut Cx, t: &Ty) -> String {
    let t = plain(t);
    if super::func::abi_by_ptr(cx, &t) {
        return "ptr null".into();
    }
    if is_agg(&t) {
        let lt = cx.llty(&t).unwrap_or_else(|_| "i64".into());
        return format!("{lt} zeroinitializer");
    }
    match &*t {
        Tk::S(_) => {
            let s = cx.llty(&t).unwrap_or_else(|_| "%gab.slice".into());
            format!("{s} zeroinitializer")
        }
        _ => {
            let lt = cx.llty(&t).unwrap_or_else(|_| "i64".into());
            match lt.as_str() {
                "float" | "double" | "half" | "bfloat" => format!("{lt} 0x0000000000000000"),
                "i1" => "i1 false".into(),
                _ => format!("{lt} 0"),
            }
        }
    }
}

struct Harness {
    lines: Vec<String>,
}

fn cpu_kernel_main(cx: &mut Cx) -> Option<Harness> {
    if let (Some(name), Some(params)) = (cx.opts.case_kernel.clone(), cx.opts.case_params.clone()) {
        return cpu_kernel_case_main(cx, &name, &params);
    }
    super::func::ensure_kernel_globals(cx);
    let kernels: Vec<usize> = cx
        .fns
        .iter()
        .enumerate()
        .filter(|(_, i)| i.kernel)
        .map(|(i, _)| i)
        .collect();
    if kernels.is_empty() {
        return None;
    }
    let mut all_lines: Vec<String> = vec![];
    let dummy = FnInfo {
            decl: kernels[0],
            bind: Bind::new(),
            name: "__harness".into(),
            params: vec![],
            result: Arc::new(Tk::N("unit".into(), vec![], None, None)),
            error: None,
            body: None,
            kernel: false,
            env_ty: None,
        frame_bytes: 0,
        };
    let mut infos: Vec<FnInfo> = kernels.iter().map(|&ii| cx.fns[ii].clone()).collect();
    if cx.opts.dump_buffers {
        infos.sort_by(|a, b| a.name.cmp(&b.name));
    }
    let mut f = FnCtx::new_ctx(cx, dummy);
    for info in &infos {
        let info = info.clone();
        let mut slots: Vec<(String, Ty, String)> = vec![];
        let mut arg_vals: Vec<String> = vec![];
        let mut dump_plan: Vec<(String, String, bool)> = vec![];
        for (pname, pty) in &info.params {
            let pt = plain(pty);
            // A slice-like parameter gets a 128-element buffer.
            let slice_elem: Option<Ty> = match &*pt {
                Tk::S(x) => Some(x.clone()),
                Tk::R(_, x) => match &*plain(x) {
                    Tk::S(y) => Some(y.clone()),
                    _ => held(&pt).and_then(|(h, fat)| {
                        if fat {
                            match &*plain(&h) {
                                Tk::S(y) => Some(y.clone()),
                                _ if ntype(&plain(&h)) == "pages" => Some(Arc::new(Tk::N("u8".into(), vec![], None, None))),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    }),
                },
                _ => held(&pt).and_then(|(h, fat)| {
                    if fat {
                        match &*plain(&h) {
                            Tk::S(y) => Some(y.clone()),
                            _ if ntype(&plain(&h)) == "pages" => Some(Arc::new(Tk::N("u8".into(), vec![], None, None))),
                            _ => None,
                        }
                    } else {
                        None
                    }
                }),
            };
            let slot = super::expr::temp(&mut f, &pt).ok()?;
            slots.push((pname.clone(), pt.clone(), slot.clone()));
            if let Some(et) = &slice_elem {
                let esize = size_align(&f.cx.p, &plain(et), 0).map(|x| x.0).unwrap_or(4).max(1);
                let p = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", 65536 * esize));
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {p}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 65536, 1"));
                super::expr::store_value(&mut f, &pt, &slot, &s2);
                dump_plan.push((s2.clone(), esize.to_string(), true));
                arg_vals.push(s2);
            } else if matches!(&*pt, Tk::R(..)) {
                let inner = match &*pt {
                    Tk::R(_, x) => plain(x),
                    _ => unreachable!(),
                };
                let inner_slot = super::expr::temp(&mut f, &inner).ok()?;
                if ntype(&inner) == "offsets" {
                    let buf = f.ins("call ptr @gab_alloc_must(i64 262144)");
                    let bp = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {inner_slot}, i64 0, i32 0"));
                    f.emit(format!("store ptr {buf}, ptr {bp}"));
                    let kp = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {inner_slot}, i64 0, i32 1"));
                    f.emit(format!("store i64 65536, ptr {kp}"));
                    f.emit(format!("store ptr {inner_slot}, ptr {slot}"));
                    dump_plan.push((inner_slot.clone(), size_align(&f.cx.p, &inner, 0).map(|x| x.0).unwrap_or(8).to_string(), false));
                    arg_vals.push(inner_slot);
                } else if ntype(&inner) == "appender" {
                    let sp = super::expr::temp(&mut f, &inner).ok()?;
                    f.emit(format!("store ptr {sp}, ptr {slot}"));
                    dump_plan.push((sp.clone(), size_align(&f.cx.p, &inner, 0).map(|x| x.0).unwrap_or(32).to_string(), false));
                    arg_vals.push(sp);
                } else {
                    f.emit(format!("store ptr {inner_slot}, ptr {slot}"));
                    dump_plan.push((inner_slot.clone(), size_align(&f.cx.p, &inner, 0).map(|x| x.0).unwrap_or(8).to_string(), false));
                    arg_vals.push(inner_slot);
                }
            } else if ntype(&pt) == "appender" {
                dump_plan.push((slot.clone(), "32".to_string(), false));
                arg_vals.push(slot.clone());
            } else if super::func::abi_by_ptr(f.cx, &pt) {
                dump_plan.push((slot.clone(), size_align(&f.cx.p, &pt, 0).map(|x| x.0).unwrap_or(8).to_string(), false));
                arg_vals.push(slot.clone());
            } else if is_agg(&pt) {
                let lt = f.cx.llty(&pt).unwrap_or_else(|_| "i64".into());
                arg_vals.push(f.ins(&format!("load {lt}, ptr {slot}")));
            } else {
                let lt = f.cx.llty(&pt).unwrap_or_else(|_| "i64".into());
                arg_vals.push(match lt.as_str() {
                    "float" | "double" => "0.000000e+00".into(),
                    "i1" => "false".into(),
                    "half" => "bitcast (i16 0 to half)".into(),
                    "bfloat" => "bitcast (i16 0 to bfloat)".into(),
                    _ => "0".into(),
                });
            }
        }
        // The total number of places from the kernel's `on grid(...)`.
        let on = f.cx.p.d(info.decl).on.clone()?;
        let K::Call(oc) = &on.k else { return None };
        let mut total: Option<String> = None;
        f.push_scope();
        for (pname, pty, slot) in &slots {
            f.bind_var(pname, Binding { ty: pty.clone(), place: slot.clone() });
        }
        for (n, ge) in &oc.a {
            if n.is_none() {
                let v = super::val::value(&mut f, ge).ok()?;
                let vv = super::expr::as_i64(&mut f, &v).ok()?;
                total = Some(match total {
                    None => vv,
                    Some(prev) => { let prod = super::ops::alloc_product(&mut f, &prev, &vv); super::ops::alloc_size(&mut f, &prod, 1) },
                });
            }
        }
        f.pop_scope();
        let total = total.unwrap_or_else(|| "0".into());
        let group = kernel_group(&f.cx.p, info.decl);
        super::ops::lane_loop(&mut f, &info, &slots, &arg_vals, &total, group).ok()?;
        if f.cx.opts.dump_buffers {
            for (reg, sz, is_slice) in &dump_plan {
                if *is_slice {
                    let ptr = f.ins(&format!("extractvalue %gab.slice {reg}, 0"));
                    let len = f.ins(&format!("extractvalue %gab.slice {reg}, 1"));
                    let bytes = f.ins(&format!("mul i64 {len}, {sz}"));
                    f.emit(format!("  call void @gab_write_all(i32 1, ptr {ptr}, i64 {bytes})"));
                } else {
                    f.emit(format!("  call void @gab_write_all(i32 1, ptr {reg}, i64 {sz})"));
                }
            }
        }
        f.finish();
        all_lines.extend(f.lines.iter().cloned());
        f.lines.clear();
    }
    Some(Harness { lines: all_lines })
}

fn kernel_group(p: &Prog, di: usize) -> i64 {
    let Some(on) = &p.d(di).on else { return 32 };
    if let K::Call(c) = &on.k {
        for (n, ge) in &c.a {
            if n.as_ref().map(|x| &**x) == Some("group") {
                if let K::Arr(items) = &ge.k {
                    let mut prod: i64 = 1;
                    let mut ok = true;
                    for it in items {
                        let mut seen = vec![];
                        match const_int(p, it, &mut seen) {
                            Some(v) => prod *= v as i64,
                            None => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        return prod;
                    }
                }
                let mut seen = vec![];
                if let Some(v) = const_int(p, ge, &mut seen) {
                    return v as i64;
                }
            }
        }
    }
    32
}

pub fn emit(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let cli = parse(args, &["emit"]);
    if cli.files.is_empty() {
        eprintln!("emit needs a file");
        return false;
    }
    let mode = if cli.target == Target::Ptx { Mode::Ptx } else { Mode::Main };
    let timing = std::env::var_os("GAB_TIMING").is_some();
    let Some((s, p, proved_checks, facts)) = load_checked(d, reader, &cli) else { return false };
    let tb = std::time::Instant::now();
    let (mut cx, notes) = build_cx(s, p, proved_checks, facts, &cli, &mode, &cli.files);
    if timing {
        eprintln!("timing build_cx {:.3} s", tb.elapsed().as_secs_f32());
    }
    for n in &notes {
        eprintln!("note: {n}");
    }
    let tf = std::time::Instant::now();
    cx.finish();
    if timing {
        eprintln!("timing finish {:.3} s", tf.elapsed().as_secs_f32());
    }
    if !cx.errors.is_empty() {
        for e in cx.errors.iter().take(10) {
            eprintln!("{e}");
        }
        if cx.errors.iter().any(|e| e.starts_with("not translated")) {
            return false;
        }
    }
    let errs_before = cx.errors.len();
    let ta = std::time::Instant::now();
    let text = assemble(&mut cx, mode.clone(), &[], false);
    if timing {
        eprintln!("timing assemble {:.3} s", ta.elapsed().as_secs_f32());
    }
    if !report_new_errors(&cx, errs_before) {
        return false;
    }
    let out_path = cli.out.clone().unwrap_or_else(|| {
        let stem = base(&cli.files[0]).trim_end_matches(".gab").to_string();
        format!("{stem}.ll")
    });
    if out_path == "-" {
        // The text still goes through the verifier (via a scratch file)
        // before it is handed out; a refusal prints nothing.
        let scratch = out_dir().join(format!("emit-stdout-{}.ll", std::process::id()));
        if std::fs::write(&scratch, &text).is_ok() {
            if let Err(e) = verify_ll(scratch.to_str().unwrap_or("")) {
                eprintln!("{e}");
                return false;
            }
        }
        println!("{text}");
        return cx.errors.is_empty();
    }
    if let Err(e) = std::fs::write(&out_path, &text) {
        eprintln!("{out_path}: {e}");
        return false;
    }
    if cli.target != Target::Ptx {
        if let Err(e) = verify_ll(&out_path) {
            eprintln!("{e}");
            return false;
        }
    }
    eprintln!("wrote {out_path} ({} functions)", cx.fns.len());
    if cli.target == Target::Ptx {
        let ptx_path = out_path.trim_end_matches(".ll").to_string() + ".ptx";
        match run_llc(&out_path, &ptx_path) {
            Ok(()) => eprintln!("wrote {ptx_path}"),
            Err(e) => {
                eprintln!("llc refused: {e}");
                return false;
            }
        }
    }
    cx.errors.is_empty()
}

fn tool_path(env: &str, candidates: &[&str]) -> String {
    if let Ok(v) = std::env::var(env) {
        return v;
    }
    for c in candidates {
        if std::path::Path::new(c).exists() {
            return c.to_string();
        }
    }
    candidates[candidates.len() - 1].to_string()
}

fn clang() -> String {
    tool_path("GAB_CLANG", &["/usr/lib/llvm-19/bin/clang-19", "/usr/bin/clang-19", "clang-19", "clang"])
}
fn llc() -> String {
    tool_path("GAB_LLC", &["/usr/lib/llvm-19/bin/llc", "/usr/lib/llvm-19/bin/llc-19", "/usr/bin/llc-19", "llc-19", "llc"])
}
fn opt_tool() -> String {
    tool_path("GAB_OPT", &["/usr/lib/llvm-19/bin/opt", "/usr/lib/llvm-19/bin/opt-19", "/usr/bin/opt-19", "opt-19", "opt"])
}

/// Every LLVM text gab writes goes through LLVM's verifier before it is
/// compiled (host and device alike): a malformed module -- a phi whose
/// labels do not match its predecessors, say -- stops the build here with
/// the verifier's own words, instead of reaching a compiler that may or
/// may not notice. The opt binary must be the same LLVM series as the
/// clang/llc that compiles the text.
fn verify_ll(ll: &str) -> Result<(), String> {
    let out = Command::new(opt_tool())
        .args(["-passes=verify", "-disable-output", ll])
        .output()
        .map_err(|e| format!("verifier {} not run: {e}", opt_tool()))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "LLVM verifier refused {ll}:\n{}",
            String::from_utf8_lossy(&out.stderr).chars().take(3000).collect::<String>()
        ))
    }
}

fn run_llc(ll: &str, ptx: &str) -> Result<(), String> {
    verify_ll(ll)?;
    // The device pipeline: every user function that is not recursive is marked
    // `alwaysinline` in the text (the kernel wrappers and the runtime helpers
    // keep their shape), then opt runs always-inline, infer-address-spaces and
    // SROA, an O3 pipeline, and infer-address-spaces and SROA again, and drops
    // what is then unreferenced. Inlining the device functions puts their
    // parameters in registers instead of memory and lets the generic pointers
    // they took become the address space they came from; convergent calls
    // (barriers, ballots) stay calls, as the PTX shows.
    let text = std::fs::read_to_string(ll).map_err(|e| format!("cannot read {ll}: {e}"))?;
    let marked = mark_alwaysinline(&text);
    let marked_path = format!("{}.ai.ll", ll.trim_end_matches(".ll"));
    std::fs::write(&marked_path, &marked).map_err(|e| format!("cannot write {marked_path}: {e}"))?;
    let opt_path = format!("{}.opt.ll", ll.trim_end_matches(".ll"));
    let out = Command::new(opt_tool())
        .args([
            "-passes=always-inline,infer-address-spaces,sroa,default<O3>,infer-address-spaces,sroa,globaldce",
            "-S",
            &marked_path,
            "-o",
            &opt_path,
        ])
        .output()
        .map_err(|e| format!("device opt {} not run: {e}", opt_tool()))?;
    if !out.status.success() {
        return Err(format!(
            "device opt refused {marked_path}:\n{}",
            String::from_utf8_lossy(&out.stderr).chars().take(3000).collect::<String>()
        ));
    }
    let out = Command::new(llc())
        .args(["-march=nvptx64", "-mcpu=sm_90", &opt_path, "-o", ptx])
        .output()
        .map_err(|e| e.to_string())?;
    if out.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).chars().take(2000).collect())
    }
}

/// Mark every non-recursive user function `alwaysinline` in the emitted text:
/// a user function is a `gab_f<decl>...` name (kernel wrappers are
/// `gab_kernel_...`, runtime helpers carry their own names). Recursion is
/// reachability in the text's own call graph, indirect callers included, so a
/// self-calling shape through a function value never forces inlining.
fn mark_alwaysinline(text: &str) -> String {
    let (graph, indirect, _taken) = call_graph(text);
    let reaches_self = |name: &str| -> bool {
        let mut seen: Vec<String> = vec![];
        let mut stack: Vec<String> = graph.get(name).cloned().unwrap_or_default();
        while let Some(n) = stack.pop() {
            if n == name {
                return true;
            }
            if seen.contains(&n) {
                continue;
            }
            seen.push(n.clone());
            if let Some(next) = graph.get(&n) {
                stack.extend(next.iter().cloned());
            }
        }
        false
    };
    let text = &text.replace(" inlinehint always {", " inlinehint {");
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        if line.starts_with("define internal ") && line.contains(" inlinehint") {
            let name = line
                .split('@')
                .nth(1)
                .and_then(|r| r.split(|c: char| c == '(' || c == ' ').next())
                .unwrap_or("");
            let is_user = name.strip_prefix("gab_f").map_or(false, |r| r.starts_with(|c: char| c.is_ascii_digit()));
            if is_user && !indirect.contains(name) && !reaches_self(name) {
                out.push_str(&line.replace(" inlinehint", " alwaysinline"));
                out.push('\n');
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// On the device LLVM makes a loop of single bytes out of a `memset`; the zeroes of a variable made
/// of words are stored as words. The type at the `alloca` gives the alignment.
fn words_of_zero(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 4096);
    let mut words: std::collections::HashSet<&str> = Default::default();
    for line in text.lines() {
        if line.starts_with("define ") {
            words.clear();
        }
        if let Some((name, ty)) = line.trim_start().split_once(" = alloca ") {
            let plain = !ty.contains(['%', '{', '<']) && !ty.contains("i8") && !ty.contains("i1,") && !ty.contains("i16") && !ty.contains("half");
            if plain && ty.contains(" x ") && ["i32", "i64", "float", "double"].iter().any(|w| ty.contains(w)) {
                words.insert(name);
            }
        }
        let zeroed = line.trim_start().strip_prefix("call void @llvm.memset.p0.i64(ptr ").and_then(|r| {
            let (name, rest) = r.split_once(", i8 0, i64 ")?;
            let bytes: u64 = rest.strip_suffix(", i1 false)")?.parse().ok()?;
            (words.contains(name) && bytes % 4 == 0 && (4..=512).contains(&bytes)).then_some((name, bytes / 4))
        });
        match zeroed {
            Some((name, n)) => out.push_str(&format!("  store <{n} x i32> zeroinitializer, ptr {name}, align 4")),
            None => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// Each function of the program begins on 32 bytes: where a short loop stands in the windows of the
/// decoder changes its time by a fifth, and so it does not depend on the code before it.
fn aligned(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 4096);
    for line in text.lines() {
        match line.strip_suffix(" {") {
            Some(head) if line.starts_with("define internal ") && line.contains(" @gab_f") && !line.contains(" align 32 {") && !head.contains(" cold") => {
                out.push_str(head);
                out.push_str(" align 32 {");
            }
            _ => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// The program is one module: the names of the runtime are seen by nobody outside it, so LLVM may
/// change their calling convention, drop what is not used and know every writer of a global.
fn own_symbols(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 4096);
    let taken = |rest: &str| ["internal ", "private ", "weak", "linkonce", "dso_local ", "external "].iter().any(|k| rest.starts_with(k));
    for line in text.lines() {
        match (line.strip_prefix("define "), line.split_once(" = ")) {
            (Some(rest), _) if line.contains(" @gab_") && !taken(rest) => {
                out.push_str("define internal ");
                out.push_str(rest);
            }
            (_, Some((name, rest))) if name.starts_with("@gab_") && !taken(rest) => {
                out.push_str(&format!("{name} = internal {rest}"));
            }
            _ => out.push_str(line),
        }
        out.push('\n');
    }
    out
}

/// Bounded form of the marking above for the host pipeline: only small
/// bodies (at most 80 lines of IR) and only until the module's estimated
/// inlined mass (body lines times call sites) reaches 4096 lines, cheapest
/// first. Unbounded marking on a large module makes the host optimizer's
/// inliner explode (a 1.4 MB test module took minutes where the hinted
/// text takes seconds); the bound keeps the win on the small hot helpers
/// (a List push, a bit reader) without the blow-up.
fn mark_alwaysinline_bounded(text: &str) -> String {
    const MAX_BODY: usize = 80;
    const MAX_MASS: usize = 4096;
    let (graph, indirect, _taken) = call_graph(text);
    let reaches_self = |name: &str| -> bool {
        let mut seen: Vec<String> = vec![];
        let mut stack: Vec<String> = graph.get(name).cloned().unwrap_or_default();
        while let Some(n) = stack.pop() {
            if n == name {
                return true;
            }
            if seen.contains(&n) {
                continue;
            }
            seen.push(n.clone());
            if let Some(next) = graph.get(&n) {
                stack.extend(next.iter().cloned());
            }
        }
        false
    };
    let name_of = |line: &str| -> String {
        line.split('@')
            .nth(1)
            .and_then(|r| r.split(|c: char| c == '(' || c == ' ').next())
            .unwrap_or("")
            .to_string()
    };
    let mut sizes: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    let mut cur: Option<String> = None;
    let mut n = 0usize;
    for line in text.lines() {
        if line.starts_with("define ") {
            if let Some(c) = cur.take() {
                sizes.insert(c, n);
            }
            cur = Some(name_of(line));
            n = 0;
        } else if line == "}" {
            if let Some(c) = cur.take() {
                sizes.insert(c, n);
            }
            n = 0;
        } else if cur.is_some() {
            n += 1;
        }
    }
    if let Some(c) = cur {
        sizes.insert(c, n);
    }
    let mut cand: Vec<(usize, String)> = vec![];
    for line in text.lines() {
        if line.starts_with("define internal ") && line.contains(" inlinehint") {
            let name = name_of(line);
            let is_user = name.strip_prefix("gab_f").map_or(false, |r| r.starts_with(|c: char| c.is_ascii_digit()));
            let size = sizes.get(&name).copied().unwrap_or(usize::MAX);
            if is_user && size <= MAX_BODY && !indirect.contains(&name) && !reaches_self(&name) {
                let sites = text.matches(&format!("@{name}(")).count().saturating_sub(1);
                cand.push((size.saturating_mul(sites.max(1)), name));
            }
        }
    }
    cand.sort();
    cand.dedup();
    let mut marked: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut mass = 0usize;
    for (m, name) in cand {
        if mass + m > MAX_MASS {
            break;
        }
        mass += m;
        marked.insert(name);
    }
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        if line.starts_with("define internal ") && line.ends_with(" inlinehint always {") {
            // The program says so (`@inline(.always)`); a function that calls itself keeps the hint.
            let how = if reaches_self(&name_of(line)) { " inlinehint {" } else { " alwaysinline {" };
            out.push_str(&line.replace(" inlinehint always {", how));
        } else if line.starts_with("define internal ") && line.contains(" inlinehint") && marked.contains(&name_of(line)) {
            out.push_str(&line.replace(" inlinehint", " alwaysinline"));
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

fn out_dir() -> std::path::PathBuf {
    let p = std::path::PathBuf::from(std::env::var("GAB_EMIT_OUT").unwrap_or_else(|_| "prototype/emit-out".into()));
    let _ = std::fs::create_dir_all(&p);
    p
}

/// What the start of a thread itself takes on its stack (the runtime's
/// entry frames and its reading of the environment), measured on a trivial program: deepest 10808 at
/// need 128. The runtime gives 16384 for it (see runtime.rs). The recorded need of an entry must cover the
/// deepest measured way minus this constant, and no more is allowed.
pub const THREAD_START_BYTES: u64 = 10680;

/// Per-function stack sizes from the final machine code (`-fstack-size-section`).
fn stack_sizes(exe: &std::path::Path) -> std::collections::HashMap<String, u64> {
    let mut out = std::collections::HashMap::new();
    for tool in ["llvm-readelf-19", "llvm-readelf"] {
        let Ok(o) = std::process::Command::new(tool).arg("--stack-sizes").arg(exe).output() else { continue };
        if !o.status.success() {
            continue;
        }
        for line in String::from_utf8_lossy(&o.stdout).lines() {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() >= 2 {
                if let Ok(sz) = parts[0].parse::<u64>() {
                    out.insert(parts[1].trim_matches('"').to_string(), sz);
                }
            }
        }
        if !out.is_empty() {
            break;
        }
    }
    out
}

/// The real call graph of the emitted text: direct calls by name, the
/// functions that make an indirect call, and the functions whose address
/// is taken anywhere in the text (stored, returned, put in a table or
/// passed as an argument: every `@name` occurrence that is not a
/// definition, a declaration or a call target). An indirect call's
/// targets are the taken functions: a function value can only reach a
/// call through a place its address was materialized into.
fn call_graph(text: &str) -> (std::collections::HashMap<String, Vec<String>>, std::collections::HashSet<String>, std::collections::HashSet<String>) {
    let mut graph: std::collections::HashMap<String, Vec<String>> = std::collections::HashMap::new();
    let mut indirect: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut taken: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut cur = String::new();
    let name_of = |line: &str, at: usize| -> Option<String> {
        let rest = &line[at..];
        let rest = rest.strip_prefix('"').unwrap_or(rest);
        let end = rest.find(|c: char| c == '(' || c == '"' || c.is_whitespace())?;
        Some(rest[..end].to_string())
    };
    for line in text.lines() {
        // Address-taken names, over the code part of the line.
        {
            let code = line.split(" ;").next().unwrap_or(line);
            let header = code.starts_with("define ") || code.starts_with("declare ");
            let call_target = code.find("call ").and_then(|ci| code[ci + 5..].find('@').map(|o| ci + 5 + o));
            let mut first_at = true;
            for (i, c) in code.char_indices() {
                if c != '@' {
                    continue;
                }
                let skip = (header && first_at) || call_target == Some(i);
                first_at = false;
                if skip {
                    continue;
                }
                if let Some(n) = name_of(code, i + 1) {
                    if !n.is_empty() {
                        taken.insert(n);
                    }
                }
            }
        }
        if line.starts_with("define ") {
            if let Some(at) = line.find('@') {
                if let Some(n) = name_of(line, at + 1) {
                    cur = n;
                    graph.entry(cur.clone()).or_default();
                }
            }
            continue;
        }
        if cur.is_empty() {
            continue;
        }
        let Some(ci) = line.find("call ") else { continue };
        match line[ci + 5..].find('@') {
            Some(off) => {
                if let Some(n) = name_of(line, ci + 5 + off + 1) {
                    let v = graph.entry(cur.clone()).or_default();
                    if !v.contains(&n) {
                        v.push(n);
                    }
                }
            }
            None => {
                indirect.insert(cur.clone());
            }
        }
    }
    (graph, indirect, taken)
}

/// Frames of the C library functions the runtime calls, measured per
/// function (deepest use in a release build minus the thread-start
/// constant and the frames above it; unlisted functions refuse the build):
/// the lock, clock, allocation and spawn paths measure 0 beyond the start
/// constant (their release deepest is the trivial program's 8824), and
/// `getrandom` measures 12368 (deepest 21112 at need 264 in a loop calling
/// it: 21112 - 8696 thread-start - 48 graph frames). `mprotect` and
/// `madvise` (the pool's touch and page-giving) and `sysinfo` (the ready
/// refusal's machine-memory question; a bare syscall stub in glibc,
/// no frame of its own) are syscall stubs like `mmap` and measure 0
/// the same way. `strtol` (the missing-memory injection's parse in
/// `@gab_fail_init`) measures 2048: the trivial program's deepest rose
/// from 8824 to 10744 when the parse landed, and the entry rounds that
/// rise up, erring on the safe side.
const LIBC_FRAMES: &[(&str, u64)] = &[
    ("getrandom", 12368),
    ("clock_gettime", 0),
    ("syscall", 0),
    ("mmap", 0),
    ("munmap", 0),
    ("mprotect", 0),
    ("madvise", 0),
    ("sysinfo", 0),
    ("write", 0),
    ("strlen", 0),
    ("strcmp", 0),
    ("memcmp", 0),
    ("memcpy", 0),
    ("memmove", 0),
    ("memset", 0),
    ("exit", 0),
    ("getenv", 0),
    ("strtol", 2048),
    ("sched_yield", 0),
    ("nanosleep", 0),
    ("pthread_create", 0),
    ("pthread_join", 0),
    ("pthread_detach", 0),
    ("pthread_tryjoin_np", 0),
    ("__errno_location", 0),
    ("pthread_attr_init", 0),
    ("pthread_attr_setstacksize", 0),
    ("pthread_attr_destroy", 0),
    ("pthread_attr_getstack", 0),
    ("pthread_getattr_np", 0),
    ("pthread_self", 0),
    ("pthread_once", 0),
    ("pthread_key_create", 0),
    ("pthread_setspecific", 0),
    ("pthread_mutex_lock", 0),
    ("pthread_mutex_unlock", 0),
    ("pthread_cond_broadcast", 0),
    ("pthread_cond_timedwait", 0),
];

fn libc_frame(name: &str) -> Option<u64> {
    let base = name.strip_prefix("llvm.").unwrap_or(name);
    let base = base.split('.').next().unwrap_or(base);
    if let Some((_, v)) = LIBC_FRAMES.iter().find(|(n, _)| *n == base) {
        return Some(*v);
    }
    // Untabled `llvm.*` names are intrinsics: the backend lowers them to
    // instructions in the calling frame (signed min/max, bit operations,
    // shuffles, the aes and pclmul instructions, the PTX register reads),
    // so they take no frame of their own. The memory intrinsics stay
    // counted above, because a backend may turn them into libcalls. A
    // runtime helper under a C name (or a compiler-rt call under its own
    // name) is no intrinsic: untabled, it still refuses the build.
    name.starts_with("llvm.").then_some(0)
}

/// The deepest way over measured frames from `start`, and whether a cycle is on one whose rounds are not all known. The functions of a cycle count
/// with every time that one may stand on a way (`rounds`, 1 where it is not said), all of them together, over the
/// deepest way that leaves the cycle: no way through it takes more, whatever was inlined into which frame. An external
/// callee with no measured constant is unknown.
fn measured_deepest(
    graph: &std::collections::HashMap<String, Vec<String>>,
    indirect: &std::collections::HashSet<String>,
    taken: &std::collections::HashSet<String>,
    sizes: &std::collections::HashMap<String, u64>,
    rounds: &std::collections::HashMap<String, (usize, u64)>,
    start: &str,
) -> (u64, bool, Option<String>) {
    use std::collections::HashMap;
    let mut unknown: Option<String> = None;
    let mut frame_of = |node: &str| -> u64 {
        if let Some(s) = sizes.get(node) {
            return *s;
        }
        if graph.contains_key(node) {
            return 0;
        }
        libc_frame(node).unwrap_or_else(|| {
            unknown.get_or_insert_with(|| node.to_string());
            0
        })
    };
    // Indirect targets: the defined functions whose address is taken.
    let all: Vec<&str> = taken.iter().filter(|s| graph.contains_key(s.as_str())).map(|s| s.as_str()).collect();
    let next = |node: &str| -> Vec<&str> {
        let mut v: Vec<&str> = graph.get(node).map(|v| v.iter().map(|s| s.as_str()).collect()).unwrap_or_default();
        if indirect.contains(node) {
            v.extend(all.iter().copied());
        }
        v
    };
    // The components of what is reachable, each closed before the ones that lead to it.
    let (mut order, mut low, mut value): (HashMap<&str, usize>, HashMap<&str, usize>, HashMap<&str, u64>) = Default::default();
    let mut cyclic = false;
    let mut stack: Vec<&str> = vec![];
    let mut open: Vec<(&str, Vec<&str>, usize)> = vec![(start, next(start), 0)];
    order.insert(start, 0);
    low.insert(start, 0);
    stack.push(start);
    while let Some((v, to, k)) = open.last_mut() {
        let v = *v;
        if let Some(&w) = to.get(*k) {
            *k += 1;
            if let Some(&o) = order.get(w) {
                if !value.contains_key(w) {
                    let l = low[v].min(o);
                    low.insert(v, l);
                }
            } else {
                let n = order.len();
                order.insert(w, n);
                low.insert(w, n);
                stack.push(w);
                open.push((w, next(w), 0));
            }
            continue;
        }
        let own: Vec<&str> = to.clone();
        open.pop();
        if let Some((u, _, _)) = open.last() {
            let l = low[u].min(low[v]);
            low.insert(*u, l);
        }
        if low[v] != order[v] {
            continue;
        }
        let at = stack.iter().rposition(|w| *w == v).expect("a component stands");
        let part = stack.split_off(at);
        let circle = part.len() > 1 || own.contains(&v);
        // Where the rounds of each of its functions are known, the frames of the binary say what the circle takes.
        cyclic |= circle && !part.iter().all(|w| rounds.contains_key(*w));
        let mut below = 0u64;
        // Of the instances of one function the largest frame counts: they share its rounds.
        let mut frames: HashMap<usize, (u64, u64)> = HashMap::new();
        let mut mine = 0u64;
        for w in &part {
            for t in next(w) {
                if let Some(x) = value.get(t) {
                    below = below.max(*x);
                }
            }
            match rounds.get(*w) {
                Some((f, r)) if circle && *r > 1 => {
                    let e = frames.entry(*f).or_insert((0, *r));
                    e.0 = e.0.max(frame_of(w));
                }
                _ => mine = mine.saturating_add(frame_of(w)),
            }
        }
        let mine = frames.values().fold(mine, |a, (f, r)| a.saturating_add(f.saturating_mul(*r)));
        for w in part {
            value.insert(w, mine.saturating_add(below));
        }
    }
    (value[start], cyclic, unknown)
}

/// A frame whose size is not a compile-time constant (an alloca with a
/// register count) has no measured size to walk the call graph with:
/// the build fails naming the function, never a guessed frame.
fn dynamic_alloca(text: &str) -> Option<String> {
    let mut cur = String::new();
    for line in text.lines() {
        if line.starts_with("define ") {
            if let Some(at) = line.find('@') {
                cur = line[at + 1..]
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.')
                    .collect();
            }
            continue;
        }
        if line.contains(" alloca ") && (line.contains(", i64 %") || line.contains(", i32 %")) {
            return Some(format!("stack-too-small: dynamic alloca in {cur}: {}", line.trim()));
        }
    }
    None
}

/// Clang instruments only functions carrying the sanitizer attribute, and
/// IR written by hand has none: without this pass a sanitized build links
/// the runtime but checks nothing. Add the attribute group the requested
/// sanitizer needs to every definition header.
fn sanitize_attrs(ll_text: &str, san: &str) -> String {
    let mut groups: Vec<&str> = Vec::new();
    if san.contains("thread") {
        groups.push("sanitize_thread");
    }
    if san.contains("address") {
        groups.push("sanitize_address");
    }
    if groups.is_empty() {
        return ll_text.to_string();
    }
    let mut max_group = 0u32;
    for part in ll_text.split("attributes #") {
        let n: String = part.chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(v) = n.parse::<u32>() {
            max_group = max_group.max(v);
        }
    }
    let refs: Vec<String> = groups.iter().enumerate().map(|(i, _)| format!("#{}", max_group + 1 + i as u32)).collect();
    let suffix = format!(" {} ", refs.join(" "));
    let mut out = String::with_capacity(ll_text.len() + 4096);
    for line in ll_text.lines() {
        if line.starts_with("define ") {
            if let Some(pos) = line.rfind('{') {
                out.push_str(&line[..pos]);
                out.push_str(&suffix);
                out.push_str(&line[pos..]);
                out.push('\n');
                continue;
            }
        }
        out.push_str(line);
        out.push('\n');
    }
    for (i, g) in groups.iter().enumerate() {
        out.push_str(&format!("attributes #{} = {{ {} }}\n", max_group + 1 + i as u32, g));
    }
    out
}

fn compile_to(ll_text: &str, llp: &std::path::Path, exe: &std::path::Path, opt: bool, sanitize: Option<&str>, debug: bool) -> Result<(), String> {
    let with_attrs;
    let ll_text = match sanitize {
        Some(san) if !san.is_empty() => {
            with_attrs = sanitize_attrs(ll_text, san);
            &with_attrs
        }
        _ => ll_text,
    };
    std::fs::write(llp, ll_text).map_err(|e| e.to_string())?;
    verify_ll(llp.to_str().unwrap_or(""))?;
    if let Some(parent) = exe.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
    }
    let mut cmd = Command::new(clang());
    cmd.arg(llp.as_os_str()).arg("-o").arg(exe.as_os_str()).arg("-lpthread").arg("-lm").arg("-fstack-size-section");
    if let Some(san) = sanitize {
        if !san.is_empty() {
            cmd.arg(format!("-fsanitize={san}"));
        }
    }
    if opt {
        // The language has no FP contraction (SYNTAX.md), so it stays off
        // whatever the host features allow; -march=native is the host this
        // build targets by construction.
        cmd.arg("-O3").arg("-march=native").arg("-ffp-contract=off");
    }
    if debug {
        cmd.arg("-g");
    }
    let out = cmd.output().map_err(|e| e.to_string())?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "clang refused:\n{}",
            String::from_utf8_lossy(&out.stderr).chars().take(3000).collect::<String>()
        ))
    }
}

fn compile_exe(ll_text: &str, stem: &str, opt: bool) -> Result<std::path::PathBuf, String> {
    let dir = out_dir();
    let llp = dir.join(format!("{stem}.ll"));
    let exe = dir.join(stem);
    let san = std::env::var("GAB_SANITIZE").ok().filter(|s| !s.is_empty());
    compile_to(ll_text, &llp, &exe, opt, san.as_deref(), false)?;
    Ok(exe)
}

fn run_process(exe: &std::path::Path, args: &[String], timeout_secs: u64) -> (i32, String) {
    let (code, bytes) = run_process_bytes(exe, args, timeout_secs);
    (code, String::from_utf8_lossy(&bytes).into_owned())
}

fn run_process_bytes(exe: &std::path::Path, args: &[String], timeout_secs: u64) -> (i32, Vec<u8>) {
    let mut child: Child = match Command::new(exe)
        .args(args)
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => return (127, e.to_string().into_bytes()),
    };
    // Drain both pipes on threads so a program printing more than a pipe buffer
    // cannot block while we poll for exit.
    let mut out_pipe = child.stdout.take();
    let mut err_pipe = child.stderr.take();
    let out_thread = std::thread::spawn(move || {
        use std::io::Read;
        let mut buf = Vec::new();
        if let Some(p) = &mut out_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let err_thread = std::thread::spawn(move || {
        use std::io::Read;
        let mut buf = Vec::new();
        if let Some(p) = &mut err_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let t0 = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let mut text = out_thread.join().unwrap_or_default();
                text.extend_from_slice(&err_thread.join().unwrap_or_default());
                let code = {
                    #[cfg(unix)]
                    {
                        use std::os::unix::process::ExitStatusExt;
                        status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(1))
                    }
                    #[cfg(not(unix))]
                    {
                        status.code().unwrap_or(1)
                    }
                };
                return (code, text);
            }
            Ok(None) => {
                if t0.elapsed() > Duration::from_secs(timeout_secs) {
                    let _ = child.kill();
                    let _ = child.wait();
                    return (124, b"timeout".to_vec());
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => return (127, e.to_string().into_bytes()),
        }
    }
}

pub fn run_prog(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let cli = parse(args, &["run"]);
    if cli.files.is_empty() {
        eprintln!("run needs a file");
        return false;
    }
    if cli.gpu || cli.target == Target::Ptx {
        return gpu_run(d, reader, &cli);
    }
    let Some((s, p, proved_checks, facts)) = load_checked(d, reader, &cli) else { return false };
    // Decide the mode by whether a start entry exists in the given files.
    let bases: HashSet<String> = cli.files.iter().map(|f| f.clone()).collect();
    let has_start = p.decls_all().iter().enumerate().any(|(i, x)| &*&*x.kind == "fn" && in_files(&p, i, &bases) && on_name(&p, i).as_deref() == Some("start"));
    let mode = if has_start { Mode::Main } else { Mode::CpuKernels };
    let (mut cx, notes) = build_cx(s, p, proved_checks, facts, &cli, &mode, &cli.files);
    for n in &notes {
        eprintln!("note: {n}");
    }
    cx.finish();
    if !cx.errors.is_empty() {
        for e in cx.errors.iter().take(10) {
            eprintln!("{e}");
        }
        return false;
    }
    let errs_before = cx.errors.len();
    let text = assemble(&mut cx, mode, &[], true);
    if !report_new_errors(&cx, errs_before) {
        return false;
    }
    let stem = format!("prog-{}", std::process::id());
    match compile_exe(&text, &stem, cli.opt) {
        Ok(exe) => {
            let (code, out) = run_process(&exe, &cli.after, 30);
            print!("{out}");
            let _ = std::io::stdout().flush();
            code == 0
        }
        Err(e) => {
            eprintln!("{e}");
            false
        }
    }
}

/// `gab build CRATE [-o OUT] [--program NAME] [--flag NAME]... [--release] [--check] [--asan|--tsan]`: the
/// programs of a crate, or the one of a program file, each as one binary; with several, OUT is their folder. The entry runs on a first context
/// of its computed stack need; a started thread gets the need of its entry.
/// `--stack-report` at the front of the built binary's arguments prints,
/// for each entry that ends, its need, its stack and its deepest use.
pub fn build_prog(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let mut krate: Option<String> = None;
    let mut out: Option<String> = None;
    let mut flags: Vec<String> = vec![];
    let mut only: Option<String> = None;
    let mut release = false;
    let mut check = false;
    let mut unchecked = false;
    let mut simulated = std::env::var("GAB_SIMULATED").map(|v| !v.is_empty() && v != "0").unwrap_or(false);
    let mut sanitize: Option<String> = std::env::var("GAB_SANITIZE").ok().filter(|s| !s.is_empty());
    let mut i = 0usize;
    while i < args.len() {
        let a = &args[i];
        match a.as_str() {
            "-o" => {
                i += 1;
                out = args.get(i).cloned();
            }
            "--flag" => {
                i += 1;
                flags.extend(args.get(i).cloned());
            }
            "--program" => {
                i += 1;
                only = args.get(i).cloned();
            }
            "--release" => release = true,
            "--check" => check = true,
            "--simulated-machine" => simulated = true,
            "--unchecked" | "--refused-too" => unchecked = true,
            "--asan" => sanitize = Some("address".into()),
            "--tsan" => sanitize = Some("thread".into()),
            _ if a.starts_with("-o") && a.len() > 2 => out = Some(a[2..].to_string()),
            _ if a.starts_with("--sanitize=") => sanitize = Some(a["--sanitize=".len()..].to_string()),
            _ if a.starts_with("--") => {
                eprintln!("build: unknown argument {a}");
                eprintln!("usage: gab build CRATE [-o OUT] [--program NAME] [--flag NAME]... [--release] [--check] [--asan|--tsan] [--refused-too]");
                return false;
            }
            _ => {
                if krate.is_some() {
                    eprintln!("build: one crate, not two");
                    return false;
                }
                krate = Some(a.clone());
            }
        }
        i += 1;
    }
    let Some(krate) = krate else {
        eprintln!("usage: gab build CRATE [-o OUT] [--program NAME] [--flag NAME]... [--release] [--check] [--asan|--tsan] [--refused-too]");
        return false;
    };
    let krate = crate::crates::file_of(&krate);
    let mut all: Vec<(Vec<String>, String)> = vec![];
    if crate::crates::is_crate(&std::fs::read_to_string(&krate).unwrap_or_default()) {
        let p = match opened(&krate, &flags) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("{e}");
                return false;
            }
        };
        if p.programs.is_empty() {
            eprintln!("{krate}: a crate without programs has nothing to build; `gab check {krate}` checks it");
            return false;
        }
        let asked = |q: &&crate::crates::Program| only.as_ref().is_none_or(|n| *n == q.file || q.file.rsplit('.').next() == Some(n));
        let list: Vec<_> = p.programs.iter().filter(asked).collect();
        for q in &list {
            for on in q.on.iter().filter(|o| *o != HOSTED) {
                eprintln!("note: {} for {on} is not built: this prototype translates {HOSTED} alone", q.file);
            }
        }
        let list: Vec<_> = list.into_iter().filter(|q| q.on.iter().any(|o| o == HOSTED)).collect();
        let last = |n: &str| n.rsplit('.').next().unwrap_or(n).to_string();
        for q in &list {
            let name = if list.iter().filter(|o| last(&o.file) == last(&q.file)).count() > 1 { q.file.clone() } else { last(&q.file) };
            let to = match &out {
                Some(o) if list.len() > 1 => format!("{o}/{name}"),
                Some(o) => o.clone(),
                None => name,
            };
            all.push((p.module_file(&q.file), to));
        }
        if all.is_empty() {
            eprintln!("build: {krate} has no program for this command");
            return false;
        }
        if let Some(o) = out.as_ref().filter(|_| all.len() > 1) {
            if let Err(e) = std::fs::create_dir_all(o) {
                eprintln!("{o}: {e}");
                return false;
            }
        }
    } else if krate.ends_with(".gab") {
        if let Some(what) = flags.first().map(|f| format!("--flag {f}")).or(only.map(|p| format!("--program {p}"))) {
            eprintln!("build: {what} needs a crate file");
            return false;
        }
        let to = out.unwrap_or_else(|| base(&krate).trim_end_matches(".gab").to_string());
        all.push((vec![krate], to));
    } else {
        eprintln!("build: {krate}: no crate file and no .gab program");
        return false;
    }
    let how = How { simulated, check, unchecked, release, sanitize };
    all.into_iter().fold(true, |good, (files, out)| build_one(d, reader, files, out, &how) && good)
}

/// The one description of a hosted system that is translated.
const HOSTED: &str = "platform.linux_x86_64";

/// Reads a crate and those it needs.
fn opened(file: &str, flags: &[String]) -> Result<&'static crate::crates::Crates, String> {
    let p = crate::crates::load(file, flags)?;
    p.notes.iter().for_each(|n| eprintln!("note: {n}"));
    Ok(p)
}

/// `gab check CRATE`: every module below the source root, each program with what it reaches, then what no program
/// reaches; a library whole.
pub fn check_crate(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let [file] = args else {
        eprintln!("usage: gab check CRATE");
        return false;
    };
    let file = crate::crates::file_of(file);
    let p = match opened(&file, &[]) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{e}");
            return false;
        }
    };
    let mut left = p.all_files();
    let (mut good, mut n) = (true, 0);
    let mut groups: Vec<(String, Vec<String>)> = p.programs.iter().map(|q| (q.file.clone(), p.module_file(&q.file))).collect();
    groups.push((String::new(), vec![]));
    for (name, mut files) in groups {
        let what = if name.is_empty() { p.library.clone().map_or("the modules of no program".into(), |l| format!("the library {l} and the modules of no program")) } else { format!("program {name}") };
        if name.is_empty() {
            files = std::mem::take(&mut left);
            if files.is_empty() {
                continue;
            }
        }
        let checked = crate::check::check_program(d, reader, &read_files(&files), &crate::vc::Flags { threads: 4, ..Default::default() });
        let bad = crate::check::reached_refusals(&checked);
        let kept: HashSet<String> = checked.kept.iter().map(|s| s.file.to_string()).collect();
        left.retain(|f| !kept.contains(f));
        n += bad.len();
        good &= bad.is_empty();
        bad.iter().for_each(|b| println!("{b}"));
        println!("{what}: {}", if bad.is_empty() { "accepted".to_string() } else { format!("{} refusals", bad.len()) });
    }
    if !good {
        println!("{n} refusals");
    }
    good
}

struct How {
    simulated: bool,
    check: bool,
    unchecked: bool,
    release: bool,
    sanitize: Option<String>,
}

fn build_one(d: &Doc, reader: &Arc<Reader>, files: Vec<String>, out: String, how: &How) -> bool {
    let How { simulated, check, unchecked, release, sanitize } = how;
    let (simulated, check, unchecked, release) = (*simulated, *check, *unchecked, *release);
    let cli = Cli {
        simulated_machine: simulated,
        files,
        target: Target::X86,
        out: Some(out.clone()),
        check,
        unchecked,
        refused_too: unchecked,
        gpu: false,
        opt: release,
        sanitize: sanitize.clone(),
        after: vec![],
    };
    let Some((s, p, proved_checks, facts)) = load_checked(d, reader, &cli) else { return false };
    let bases: HashSet<String> = cli.files.iter().map(|f| f.clone()).collect();
    let has_start = p.decls_all().iter().enumerate().any(|(i, x)| &*&*x.kind == "fn" && in_files(&p, i, &bases) && on_name(&p, i).as_deref() == Some("start"));
    if !has_start {
        eprintln!("build: {} has no entry `on start` in its files", files_join(&cli.files));
        return false;
    }
    let (mut cx, notes) = build_cx(s, p, proved_checks, facts, &cli, &Mode::Main, &cli.files);
    for n in &notes {
        eprintln!("note: {n}");
    }
    cx.finish();
    if !cx.errors.is_empty() {
        for e in cx.errors.iter().take(50) {
            eprintln!("{e}");
        }
        eprintln!("build: {} not translated", cx.errors.len());
        return false;
    }
    let checker_needs = crate::pass::rules::limits::peek_needs();
    {
        let mut shown: HashSet<usize> = HashSet::new();
        for info in &cx.fns {
            let on = on_name(&cx.p, info.decl);
            if matches!(on.as_deref(), Some("start") | Some("worker") | Some("task")) && shown.insert(info.decl) {
                if let Some(need) = need_of(&checker_needs, &cx, info.decl) {
                    eprintln!("stack {}: need {need} bytes", cx.p.full(info.decl));
                }
            }
        }
    }
    let errs_before = cx.errors.len();
    let text = assemble(&mut cx, Mode::Main, &[], true);
    if !report_new_errors(&cx, errs_before) {
        return false;
    }
    let exe = std::path::PathBuf::from(&out);
    let stem = exe.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "build".into());
    let llp = out_dir().join(format!("build-{stem}-{}.ll", std::process::id()));
    match compile_to(&text, &llp, &exe, release, sanitize.as_deref(), release) {
        Ok(()) => {
            // The last word is the measured one: frames from the final
            // machine code, the deepest way over the real call graph.
            // A build whose measured way passes its declared stack (or,
            // with none declared, whose recorded need it raises) is
            // refused or rebuilt with the larger need, never launched
            // on a stack the measurement shows too small.
            // Link, measure the true frames of the linked binary, bake
            // the measured need into the thread-start table and link
            // again, until the baked need and the measured way agree.
            let mut text_cur = text.clone();
            let mut needs_now = checker_needs.clone();
            let mut refused: Option<String> = None;
            for round in 0..4 {
                let sizes = stack_sizes(&exe);
                if sizes.is_empty() {
                    refused = Some("stack-too-small: the frame sizes of the binary cannot be read (llvm-readelf)".into());
                    break;
                }
                if let Some(msg) = dynamic_alloca(&text_cur) {
                    refused = Some(msg);
                    break;
                }
                let (graph, indirect, taken) = call_graph(&text_cur);
                // A copy that the backend made of a function stands under its name with something behind it.
                let mut sizes = sizes;
                sizes.extend(super::own::stacks());
                let copies: Vec<(String, u64)> = sizes.iter().filter(|(n, _)| !graph.contains_key(*n)).map(|(n, s)| (n.clone(), *s)).collect();
                for (name, size) in copies {
                    let of = name.rmatch_indices('.').map(|(k, _)| &name[..k]).find(|n| graph.contains_key(*n));
                    if let Some(of) = of { let e = sizes.entry(of.to_string()).or_insert(0); *e = (*e).max(size); }
                }
                let known_rounds = crate::pass::rules::limits::peek_rounds();
                let rounds = cx.fns.iter().filter_map(|f| Some((f.name.clone(), (f.decl, need_of(&known_rounds, &cx, f.decl)?)))).collect();
                let mut changed = false;
                let mut shown: HashSet<usize> = HashSet::new();
                for info in cx.fns.clone() {
                    let on = on_name(&cx.p, info.decl);
                    if !matches!(on.as_deref(), Some("start") | Some("worker") | Some("task")) || !shown.insert(info.decl) {
                        continue;
                    }
                    let (deep, cyclic, unknown) = {
                        // The entry runs through its wrapper (a trampoline
                        // for a worker, the first-context runner for start):
                        // measure from every defined caller of its symbol.
                        let mut starts: Vec<String> = vec![info.name.clone()];
                        for (node, tos) in &graph {
                            if tos.iter().any(|x| x == &info.name) {
                                starts.push(node.clone());
                            }
                        }
                        let mut best = (0u64, false, None::<String>);
                        for st in &starts {
                            let (d0, c0, u0) = measured_deepest(&graph, &indirect, &taken, &sizes, &rounds, st);
                            if d0 > best.0 {
                                best = (d0, c0, u0.clone());
                            }
                            if c0 {
                                best.1 = true;
                            }
                            if best.2.is_none() {
                                best.2 = u0;
                            }
                        }
                        best
                    };
                    let counted = need_of(&checker_needs, &cx, info.decl).unwrap_or(0);
                    if let Some(name) = &unknown {
                        refused = Some(format!("stack-too-small: {} calls {name}, whose frame is not measured", cx.p.full(info.decl)));
                        break;
                    }
                    let effective = if cyclic { deep.max(counted) } else { deep };
                    if std::env::var("GAB_DEBUG").is_ok() { eprintln!("measured {} deep={deep} open cycle={cyclic} counted={counted}", info.name); }
                    fn lit_val(e: &crate::vc::prog::Ex) -> Option<u64> {
                        match &e.k {
                            crate::vc::prog::K::Lit(_, t, _) => t.parse::<u64>().ok(),
                            crate::vc::prog::K::Bin(op, a, b) => {
                                let (x, y) = (lit_val(a)?, lit_val(b)?);
                                match &**op {
                                    "+" => x.checked_add(y),
                                    "-" => x.checked_sub(y),
                                    "*" => x.checked_mul(y),
                                    "<<" => x.checked_shl(y as u32),
                                    ">>" => x.checked_shr(y as u32),
                                    _ => None,
                                }
                            }
                            _ => None,
                        }
                    }
                    let declared = cx.p.d(info.decl).on.as_ref().and_then(|on| match &on.k {
                        crate::vc::prog::K::Call(c) => c.a.iter().find(|(n, _)| n.as_deref() == Some("stack")).and_then(|(_, e)| lit_val(e)),
                        _ => None,
                    });
                    if declared.is_some_and(|decl_stack| effective > decl_stack) {
                        refused = Some(format!("stack-too-small: {} measured deepest way {deep} bytes over its stack {declared:?}", cx.p.full(info.decl)));
                        break;
                    }
                    let d = cx.p.d(info.decl);
                    let key = format!("{}|{}|{}", cx.p.m(d.m).name, d.owner, d.name);
                    // The measured way is the need (for a cyclic entry
                    // `effective` already carries the checker's figure,
                    // whose limits bound the recursion): not the older
                    // of the two, so the table holds the measured need.
                    let want = effective;
                    // The baked value of this binary against the value
                    // the measurement dictates: equal means the table
                    // already holds the measured need; different means
                    // one more link with the measured need baked in.
                    let baked_now = used_need(&cx, info.decl, needs_now.get(&key).copied().unwrap_or(counted));
                    let target = used_need(&cx, info.decl, want);
                    // Settle at the granularity the runtime allocates:
                    // it rounds need + its share up to a page (64 KiB
                    // minimum), and the measured frames can move by a
                    // few bytes between links as constants change.
                    let page_stack = |x: u64| -> u64 {
                        let s = x.saturating_add(16384).saturating_add(4095) / 4096 * 4096;
                        s.max(65536)
                    };
                    if target != baked_now && page_stack(target) != page_stack(baked_now) {
                        if std::env::var_os("GAB_DEBUG").is_some() {
                            eprintln!("stack round {round} {} baked={baked_now} target={target} want={want} deep={deep} cyclic={cyclic}", cx.p.full(info.decl));
                        }
                        needs_now.insert(key, want);
                        changed = true;
                    }
                }
                if refused.is_some() {
                    break;
                }
                if !changed {
                    break;
                }
                if round == 3 {
                    refused = Some("stack-too-small: measured stack need does not settle after 4 links".into());
                    break;
                }
                for (k, v) in &needs_now {
                    crate::pass::rules::limits::set_need(k.clone(), *v);
                }
                text_cur = assemble(&mut cx, Mode::Main, &[], true);
                if let Err(e) = compile_to(&text_cur, &llp, &exe, release, sanitize.as_deref(), release) {
                    eprintln!("{e}");
                    return false;
                }
            }
            if let Some(msg) = refused {
                eprintln!("{msg}");
                let _ = std::fs::remove_file(&exe);
                return false;
            }
            eprintln!("wrote {out} ({} functions, IR {})", cx.fns.len(), llp.display());
            true
        }
        Err(e) => {
            eprintln!("{e}");
            false
        }
    }
}

fn files_join(files: &[String]) -> String {
    files.first().cloned().unwrap_or_default()
}

/// Emit PTX for the given files into the emit-out dir; on llc refusal the .ptx (and .ll)
/// are removed so no broken artifact stays behind. Returns the PTX path when it exists
/// and passed the PTX checker (emit::ptxcheck), the typed program, and the kernel
/// instances in it. A refused module still yields its program and kernels so the
/// caller can count them as failed rather than lose them.
pub(crate) fn build_ptx_full(d: &Doc, reader: &Arc<Reader>, files: &[String], unchecked: bool) -> Option<(Option<std::path::PathBuf>, Prog, Vec<FnInfo>)> {
    let cli2 = Cli {
        simulated_machine: false, files: files.to_vec(), target: Target::Ptx, out: None, check: false, unchecked, refused_too: unchecked, gpu: true, opt: true, sanitize: None, after: vec![], };
    let (s, p, proved_checks, facts) = load_checked(d, reader, &cli2)?;
    let prog_out = crate::vc::convert::program(&mut s.clone());
    let (mut cx, notes) = build_cx(s, p, proved_checks, facts, &cli2, &Mode::Ptx, files);
    for n in &notes {
        eprintln!("note: {n}");
    }
    cx.finish();
    let infos: Vec<FnInfo> = cx.fns.iter().filter(|i| i.kernel).cloned().collect();
    if !cx.errors.is_empty() {
        for e in cx.errors.iter().take(10) {
            eprintln!("{e}");
        }
        return Some((None, prog_out, infos));
    }
    let text = assemble(&mut cx, Mode::Ptx, &[], false);
    // The device has no allocator: text that calls one is a fault on the
    // card (the PTX `@gab_alloc` is `unreachable`), so it is refused here
    // instead of reaching llc, whose optimizer would hide the call behind
    // an assumption and leave a trap where the card takes the branch.
    {
        let mut cur = String::new();
        let mut bad: Vec<String> = vec![];
        for line in text.lines() {
            let t = line.trim_start();
            if let Some(rest) = t.strip_prefix("define ") {
                cur = rest.chars().skip_while(|c| *c != '@').skip(1).take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.').collect();
            } else if line.contains("call") && !cur.is_empty() && cur != "gab_alloc" && cur != "gab_free" {
                for callee in ["gab_alloc", "gab_free"] {
                    if line.contains(&format!("@{callee}(")) && !bad.iter().any(|b| b == &format!("{cur} calls @{callee}")) {
                        bad.push(format!("{cur} calls @{callee}"));
                    }
                }
            }
        }
        if !bad.is_empty() {
            for b in &bad {
                eprintln!("ptxcheck: device text allocates: {b} (allocation on the device is refused)");
            }
            return Some((None, prog_out, infos));
        }
    }
    let stem = format!("gpu-{}", std::process::id());
    let dir = out_dir();
    let llp = dir.join(format!("{stem}.ll"));
    let ptxp = dir.join(format!("{stem}.ptx"));
    if let Err(e) = std::fs::write(&llp, &text) {
        eprintln!("{e}");
        return Some((None, prog_out, infos));
    }
    if let Err(e) = run_llc(llp.to_str().unwrap(), ptxp.to_str().unwrap()) {
        eprintln!("llc refused: {e}");
        let _ = std::fs::remove_file(&ptxp);
        let _ = std::fs::remove_file(&llp);
        return Some((None, prog_out, infos));
    }
    // Launch facts a host cannot read out of the module text (the matrix
    // tile sizes above all) go to the head of the PTX as comments, one
    // line per kernel entry; the bench harness reads them back to launch.
    {
        let mut head = String::new();
        for info in &infos {
            let (ds, group_expr, _) = super::func::kernel_grid_parts(&cx.p, info.decl);
            let block = launch_block(&cx.p, &group_expr);
            head.push_str(&format!(
                "// gab-launch entry=gab_kernel_{} block={},{},{} grid_dims={}",
                info.name, block.0, block.1, block.2, ds.len()
            ));
            for (r, c, d) in &cx.tile_shapes {
                head.push_str(&format!(" tiles={r}x{c}x{d}"));
            }
            if cx.grid_barrier_fns.contains(&info.name) {
                head.push_str(" grid_barrier=1");
            }
            head.push('\n');
        }
        for (name, size, init) in &cx.chain_sites {
            let hex: String = init.iter().map(|b| format!("{b:02x}")).collect();
            head.push_str(&format!("// gab-chain name={name} size={size} init={hex}\n"));
        }
        if !head.is_empty() {
            if let Ok(mut text) = std::fs::read_to_string(&ptxp) {
                text = head + &text;
                let _ = std::fs::write(&ptxp, text);
            }
        }
    }
    // The PTX text itself is checked: no shared access through the local depot, and
    // every bar.sync where all lanes arrive (see emit::ptxcheck).
    let ptx_text = std::fs::read_to_string(&ptxp).unwrap_or_default();
    let violations = super::ptxcheck::check_ptx(&ptx_text);
    if !violations.is_empty() {
        for v in &violations {
            eprintln!("ptxcheck: {v}");
        }
        eprintln!("ptxcheck: {} violations, PTX refused", violations.len());
        return Some((None, prog_out, infos));
    }
    eprintln!("PTX written to {}", ptxp.display());
    Some((Some(ptxp), prog_out, infos))
}

/// The block of a kernel launch, as the case builder derives it: the
/// group shape, or 32 lanes in x when the kernel names no group.
fn launch_block(p: &crate::vc::prog::Prog, group_expr: &Option<Ex>) -> (u64, u64, u64) {
    match group_expr.as_ref().map(|e| &e.k) {
        Some(K::Arr(items)) => {
            let vals: Vec<u64> = items.iter().map(|it| const_int(p, it, &mut vec![]).unwrap_or(32) as u64).collect();
            match vals.len() {
                2 => (vals[1], vals[0], 1),
                3 => (vals[2], vals[1], vals[0]),
                _ => (vals.first().copied().unwrap_or(32), 1, 1),
            }
        }
        Some(_) => {
            let g = group_expr.as_ref().and_then(|e| const_int(p, e, &mut vec![])).unwrap_or(32);
            (g.max(1) as u64, 1, 1)
        }
        None => (32, 1, 1),
    }
}

fn ceil_div(a: u64, b: u64) -> u64 {
    if b == 0 {
        1
    } else {
        a.div_ceil(b).max(1)
    }
}

/// The launcher descriptor of one seeded case: grid and block from the case's grid
/// extents and group shape, parameters from its resolved buffers.
pub(crate) fn desc_from_case(info: &FnInfo, case: &super::case::KernelCase) -> super::gpu::KernelDesc {
    use super::case::ParamShape;
    use super::gpu::ParamKind;
    let (bx, by, bz) = case.block;
    let grid = if case.group_arr {
        match case.grid_dims.len() {
            2 => (ceil_div(case.grid_dims[1], bx), ceil_div(case.grid_dims[0], by), 1),
            3 => (ceil_div(case.grid_dims[2], bx), ceil_div(case.grid_dims[1], by), ceil_div(case.grid_dims[0], bz)),
            _ => (ceil_div(case.total, bx), 1, 1),
        }
    } else {
        (ceil_div(case.total, bx), 1, 1)
    };
    let mut params = vec![];
    for rp in &case.params {
        params.push(match &rp.shape {
            ParamShape::Scalar(_) => ParamKind::Scalar { bytes: rp.scalar.clone() },
            ParamShape::Slice { .. } => ParamKind::Slice { elem_bytes: rp.elem_bytes, len: rp.len, float: rp.float_elem, init: rp.init.clone() },
            ParamShape::View { .. } => ParamKind::View { elem_bytes: rp.elem_bytes, extents: rp.extents.clone(), float: rp.float_elem, init: rp.init.clone() },
            ParamShape::Offsets => ParamKind::Offsets { blocks: rp.len, init: rp.init.clone() },
            ParamShape::Appender { .. } => ParamKind::Appender { elem_bytes: rp.elem_bytes, cap: rp.len, float: rp.float_elem, init: rp.init.clone() },
            ParamShape::Fixed { .. } => ParamKind::Fixed { init: rp.init.clone() },
        });
    }
    let _ = info;
    super::gpu::KernelDesc { name: format!("gab_kernel_{}", info.name), params, grid, block: case.block }
}

fn gpu_run(d: &Doc, reader: &Arc<Reader>, cli: &Cli) -> bool {
    eprintln!("gab run --gpu: emit PTX, load it with cuModuleLoadDataEx, launch each kernel over device buffers and copy the buffers back");
    let Some((ptx_opt, prog, infos)) = build_ptx_full(d, reader, &cli.files, cli.unchecked) else { return false };
    let Some(ptxp) = ptx_opt else { return false };
    if infos.is_empty() {
        eprintln!("no kernel in these files to launch");
        return false;
    }
    let mut ok = true;
    for info in &infos {
        let case = match super::case::make_case(&prog, info, 0, 0x5EED) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("{}: no test case: {e}", prog.full(info.decl));
                ok = false;
                continue;
            }
        };
        let desc = desc_from_case(info, &case);
        match super::gpu::launch_one(&ptxp, &desc) {
            Ok(bufs) => eprintln!("launched {} ({} lanes, group {}): {} buffer bytes back", desc.name, case.total, case.group_size, bufs.len()),
            Err(e) => {
                eprintln!("{e}");
                ok = false;
            }
        }
    }
    ok
}

fn default_compute_files() -> Vec<String> {
    let mut out: Vec<String> = vec![];
    if let Ok(rd) = std::fs::read_dir("examples/language/compute") {
        for e in rd.flatten() {
            let p = e.path();
            if p.extension().map_or(false, |x| x == "gab") {
                out.push(p.to_string_lossy().into_owned());
            }
        }
    }
    out.sort();
    out
}

/// The CPU way for one kernel instance with one seeded case: buffers filled with the
/// case bytes, lanes run in `order`, buffer bytes back in parameter order (scalars
/// excluded, appender contents as the raw capacity).
pub(crate) fn cpu_case_bytes(
    d: &Doc,
    reader: &Arc<Reader>,
    files: &[String],
    info_name: &str,
    case: &super::case::KernelCase,
    order: super::cx::LaneOrder,
) -> Result<Vec<u8>, String> {
    let cli = Cli {
        simulated_machine: false, files: files.to_vec(), target: Target::X86, out: None, check: false, unchecked: true, refused_too: true, gpu: false, opt: true, sanitize: None, after: vec![] };
    let (s, p, proved_checks, facts) = load_checked(d, reader, &cli).ok_or_else(|| "checker refused".to_string())?;
    let (mut cx, _notes) = build_cx(s, p, proved_checks, facts, &cli, &Mode::CpuKernels, files);
    cx.opts.case_kernel = Some(info_name.to_string());
    cx.opts.case_params = Some(case.params.clone());
    cx.opts.lane_order = order;
    cx.finish();
    if !cx.errors.is_empty() {
        return Err(format!("compiler refuses: {}", cx.errors[0]));
    }
    let text = assemble(&mut cx, Mode::CpuKernels, &[], false);
    let stem = format!("cpucase-{}", std::process::id());
    let exe = compile_exe(&text, &stem, true)?;
    let (code, bytes) = run_process_bytes(&exe, &[], 180);
    if code != 0 {
        let tail: String = String::from_utf8_lossy(&bytes).chars().rev().take(400).collect::<String>().chars().rev().collect();
        return Err(format!("CPU-way run exits {code}: {tail}"));
    }
    Ok(bytes)
}

/// The harness for one seeded case: like the legacy all-kernels harness but with the
/// case's lengths, fills and scalars, and dumps of the data buffers.
fn cpu_kernel_case_main(cx: &mut Cx, kernel_name: &str, params: &[super::case::ResolvedParam]) -> Option<Harness> {
    use super::case::ParamShape;
    super::func::ensure_kernel_globals(cx);
    let info = cx.fns.iter().find(|i| i.name == kernel_name)?.clone();
    if info.params.len() != params.len() {
        return None;
    }
    let dummy = FnInfo {
        decl: info.decl,
        bind: Bind::new(),
        name: "__harness".into(),
        params: vec![],
        result: Arc::new(Tk::N("unit".into(), vec![], None, None)),
        error: None,
        body: None,
        kernel: false,
        env_ty: None,
        frame_bytes: 0,
    };
    let mut f = FnCtx::new_ctx(cx, dummy);
    let mut slots: Vec<(String, Ty, String)> = vec![];
    // Binding slots for evaluating the grid total: a borrow parameter's binding
    // place holds a pointer to its storage (as in a kernel body), while the lane
    // loop wants the storage place itself for its by-pointer argument.
    let mut bind_slots: Vec<(String, Ty, String)> = vec![];
    let mut arg_vals: Vec<String> = vec![];
    let mut dump_plan: Vec<(String, usize)> = vec![];
    for ((pname, pty), rp) in info.params.iter().zip(params.iter()) {
        let pt = plain(pty);
        let (slot, arg) = match &rp.shape {
            ParamShape::Slice { .. } => {
                let slot = super::expr::temp(&mut f, &pt).ok()?;
                let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", ((rp.len as usize) * rp.elem_bytes.max(1)).max(rp.init.len()).max(1)));
                if !rp.init.is_empty() {
                    let g = f.cx.binary_global(&rp.init);
                    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {buf}, ptr {g}, i64 {}, i1 false)", rp.init.len()));
                }
                let s1 = f.ins(&format!("insertvalue %gab.slice undef, ptr {buf}, 0"));
                let s2 = f.ins(&format!("insertvalue %gab.slice {s1}, i64 {}, 1", rp.len));
                super::expr::store_value(&mut f, &pt, &slot, &s2);
                dump_plan.push((buf, rp.init.len()));
                (slot, s2)
            }
            ParamShape::View { .. } => {
                let inner = deref_ty_pub(&pt);
                let inner_slot = super::expr::temp(&mut f, &inner).ok()?;
                let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", rp.init.len().max(1)));
                if !rp.init.is_empty() {
                    let g = f.cx.binary_global(&rp.init);
                    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {buf}, ptr {g}, i64 {}, i1 false)", rp.init.len()));
                }
                let lt = f.cx.llty(&inner).ok()?;
                let f0 = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 0"));
                f.emit(format!("store ptr {buf}, ptr {f0}"));
                for (i, ext) in rp.extents.iter().enumerate() {
                    let fp = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 1, i64 {i}"));
                    f.emit(format!("store i64 {ext}, ptr {fp}"));
                }
                let mut stride = 1u64;
                for i in (0..rp.extents.len()).rev() {
                    let fp = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 2, i64 {i}"));
                    f.emit(format!("store i64 {stride}, ptr {fp}"));
                    stride *= rp.extents[i];
                }
                dump_plan.push((buf, rp.init.len()));
                (inner_slot.clone(), inner_slot)
            }
            ParamShape::Offsets => {
                let inner = deref_ty_pub(&pt);
                let inner_slot = super::expr::temp(&mut f, &inner).ok()?;
                let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", rp.init.len().max(1)));
                if !rp.init.is_empty() {
                    let g = f.cx.binary_global(&rp.init);
                    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {buf}, ptr {g}, i64 {}, i1 false)", rp.init.len()));
                }
                let f0 = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {inner_slot}, i64 0, i32 0"));
                f.emit(format!("store ptr {buf}, ptr {f0}"));
                let f1 = f.ins(&format!("getelementptr {{ ptr, i64 }}, ptr {inner_slot}, i64 0, i32 1"));
                f.emit(format!("store i64 {}, ptr {f1}", rp.len));
                dump_plan.push((buf, rp.init.len()));
                (inner_slot.clone(), inner_slot)
            }
            ParamShape::Appender { .. } => {
                let inner = deref_ty_pub(&pt);
                let inner_slot = super::expr::temp(&mut f, &inner).ok()?;
                let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {})", rp.init.len().max(1)));
                if !rp.init.is_empty() {
                    let g = f.cx.binary_global(&rp.init);
                    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {buf}, ptr {g}, i64 {}, i1 false)", rp.init.len()));
                }
                let lt = "{ ptr, ptr, i64, i64 }";
                let f0 = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 0"));
                f.emit(format!("store ptr {buf}, ptr {f0}"));
                let f2 = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 2"));
                f.emit(format!("store i64 0, ptr {f2}"));
                let f3 = f.ins(&format!("getelementptr {lt}, ptr {inner_slot}, i64 0, i32 3"));
                f.emit(format!("store i64 {}, ptr {f3}", rp.len));
                dump_plan.push((buf, rp.init.len()));
                (inner_slot.clone(), inner_slot)
            }
            ParamShape::Fixed { inner } => {
                let inner_slot = super::expr::temp(&mut f, &plain(inner)).ok()?;
                if !rp.init.is_empty() {
                    let g = f.cx.binary_global(&rp.init);
                    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {inner_slot}, ptr {g}, i64 {}, i1 false)", rp.init.len()));
                }
                dump_plan.push((inner_slot.clone(), rp.init.len()));
                let arg = match super::func::param_reg_lt(f.cx, &pt) {
                    Some(lt) => f.ins(&format!("load {lt}, ptr {inner_slot}")),
                    None => inner_slot.clone(),
                };
                (inner_slot.clone(), arg)
            }
            ParamShape::Scalar(_) => {
                let slot = super::expr::temp(&mut f, &pt).ok()?;
                let lt = f.cx.llty(&pt).ok()?;
                let av = super::case::scalar_arg_text(pty, &rp.scalar, &lt);
                (slot, av)
            }
        };
        let bind_slot = if matches!(&*pt, Tk::R(..)) && matches!(&rp.shape, ParamShape::View { .. } | ParamShape::Offsets | ParamShape::Appender { .. } | ParamShape::Fixed { .. }) {
            let bs = super::expr::temp(&mut f, &pt).ok()?;
            f.emit(format!("store ptr {slot}, ptr {bs}"));
            bs
        } else {
            slot.clone()
        };
        bind_slots.push((pname.clone(), pt.clone(), bind_slot));
        slots.push((pname.clone(), pt.clone(), slot));
        arg_vals.push(arg);
    }
    let on = f.cx.p.d(info.decl).on.clone()?;
    let K::Call(oc) = &on.k else { return None };
    let mut total: Option<String> = None;
    f.push_scope();
    for (pname, pty, slot) in &bind_slots {
        f.bind_var(pname, Binding { ty: pty.clone(), place: slot.clone() });
    }
    for (n, ge) in &oc.a {
        if n.is_none() {
            let v = super::val::value(&mut f, ge).ok()?;
            let vv = super::expr::as_i64(&mut f, &v).ok()?;
            total = Some(match total {
                None => vv,
                Some(prev) => f.ins(&format!("mul i64 {prev}, {vv}")),
            });
        }
    }
    f.pop_scope();
    let total = total.unwrap_or_else(|| "0".into());
    let group = kernel_group(&f.cx.p, info.decl);
    super::ops::lane_loop(&mut f, &info, &slots, &arg_vals, &total, group).ok()?;
    for (ptr, len) in &dump_plan {
        if *len > 0 {
            f.emit(format!("  call void @gab_write_all(i32 1, ptr {ptr}, i64 {len})"));
        }
    }
    f.finish();
    Some(Harness { lines: f.lines })
}

/// Ordered-integer key of a float's bits, so a key difference counts ulps.
fn ulp_key(bits: u64, elem: usize) -> u64 {
    match elem {
        2 => {
            let b = bits as u16;
            if b & 0x8000 != 0 { (!b) as u64 } else { (b | 0x8000) as u64 }
        }
        4 => {
            let b = bits as u32;
            if b & 0x8000_0000 != 0 { (!b) as u64 } else { (b | 0x8000_0000) as u64 }
        }
        _ => {
            if bits & (1u64 << 63) != 0 { !bits } else { bits | (1u64 << 63) }
        }
    }
}

fn is_nan_bits(bits: u64, elem: usize) -> bool {
    match elem {
        2 => {
            let b = bits as u16;
            (b & 0x7c00) == 0x7c00 && (b & 0x03ff) != 0
        }
        4 => {
            let b = bits as u32;
            (b & 0x7f80_0000) == 0x7f80_0000 && (b & 0x007f_ffff) != 0
        }
        _ => (bits & 0x7ff0_0000_0000_0000) == 0x7ff0_0000_0000_0000 && (bits & 0x000f_ffff_ffff_ffff) != 0,
    }
}

/// Largest float difference in ulps between two element streams (NaN against a
/// different bit pattern counts as unbounded).
pub(crate) fn max_ulp(a: &[u8], b: &[u8], elem: usize) -> u64 {
    let mut m = 0u64;
    for (x, y) in a.chunks_exact(elem).zip(b.chunks_exact(elem)) {
        let read = |c: &[u8]| -> u64 {
            let mut buf = [0u8; 8];
            buf[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(buf)
        };
        let (bx, by) = (read(x), read(y));
        if (is_nan_bits(bx, elem) || is_nan_bits(by, elem)) && bx != by {
            return u64::MAX / 4;
        }
        let d = ulp_key(bx, elem).abs_diff(ulp_key(by, elem));
        m = m.max(d);
    }
    m
}

/// Segment layout of a case's buffers in concatenated parameter order.
fn case_layout(case: &super::case::KernelCase) -> Vec<(usize, usize, usize, bool, bool)> {
    // (offset, length, elem_bytes, is_float, is_appender)
    let mut out = vec![];
    let mut off = 0usize;
    for rp in &case.params {
        let len = rp.segment_bytes();
        if len > 0 || !matches!(rp.shape, super::case::ParamShape::Scalar(_)) {
            out.push((off, len, rp.elem_bytes, rp.float_elem, matches!(rp.shape, super::case::ParamShape::Appender { .. })));
        }
        off += len;
    }
    out
}

/// Appender contents have no order (reserve takes places atomically in any order);
/// compare those segments as multisets of elements.
fn canonical_segment(seg: &[u8], elem: usize) -> Vec<u8> {
    if elem == 0 {
        return seg.to_vec();
    }
    let mut chunks: Vec<&[u8]> = seg.chunks(elem).collect();
    chunks.sort();
    chunks.concat()
}

const FLOAT_ULP_TOLERANCE: u64 = 8;

/// Compare GPU bytes with CPU bytes segment by segment. Float segments may differ
/// by a few ulps when one side contracts a multiply-add the other rounds twice
/// (x86 FMA vs separate roundings, or the approx matrix ops); more than the
/// tolerance is a real difference. Returns (equal, max ulp over float segments,
/// any float segment differed in bits).
pub(crate) fn compare_bytes(gpu: &[u8], cpu: &[u8], case: &super::case::KernelCase) -> (bool, u64, bool) {
    if gpu.len() != cpu.len() {
        return (false, 0, false);
    }
    let mut equal = true;
    let mut maxu = 0u64;
    let mut float_diff = false;
    for (off, len, elem, is_float, is_appender) in case_layout(case) {
        let g = &gpu[off..off + len];
        let c = &cpu[off..off + len];
        if g == c {
            continue;
        }
        if is_appender && canonical_segment(g, elem) == canonical_segment(c, elem) {
            continue;
        }
        if is_float {
            float_diff = true;
            let u = max_ulp(g, c, elem);
            maxu = maxu.max(u);
            if u > FLOAT_ULP_TOLERANCE {
                equal = false;
            }
            continue;
        }
        equal = false;
    }
    (equal, maxu, float_diff)
}

fn hex_bytes(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect::<Vec<_>>().join(" ")
}

fn bytes_differ(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b.iter()).filter(|(x, y)| x != y).count()
}

/// One kernel in its own process: read a spec, launch, write the buffers to stdout.
pub fn gpu_one(args: &[String]) -> bool {
    let Some(spec) = args.first() else {
        eprintln!("gpu-one needs a spec file");
        return false;
    };
    let run = super::gpu::load_spec(std::path::Path::new(spec)).and_then(|(ptx, desc)| super::gpu::launch_one(&ptx, &desc));
    match run {
        Ok(bytes) => {
            use std::io::Write;
            let mut so = std::io::stdout().lock();
            let _ = so.write_all(&bytes);
            let _ = so.flush();
            // the bytes are the whole output: the time line that `gab` prints at its end is no part of them
            std::process::exit(0);
            let _ = so.flush();
            true
        }
        Err(e) => {
            eprintln!("gpu-one: {e}");
            false
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Verdict {
    Equal,
    Differing,
    Failed,
    Untested,
}

pub(crate) fn perm_for_case(case: &super::case::KernelCase, seed: u64) -> Vec<i64> {
    let mut rng = super::case::Rng::new(seed ^ 0x5045_524D);
    let mut out: Vec<i64> = vec![];
    let mut g0 = 0u64;
    while g0 < case.total {
        let end = (g0 + case.group_size).min(case.total);
        let mut chunk: Vec<i64> = (g0..end).map(|v| v as i64).collect();
        for i in (1..chunk.len()).rev() {
            let j = rng.below(i as u64 + 1) as usize;
            chunk.swap(i, j);
        }
        out.extend(chunk);
        g0 = end;
    }
    let _ = &mut rng;
    out
}

fn test_kernel(
    d: &Doc,
    reader: &Arc<Reader>,
    file: &str,
    prog: &Prog,
    info: &FnInfo,
    ptxp: &std::path::Path,
) -> Verdict {
    let disp = prog.full(info.decl);
    let mut cases: Vec<super::case::KernelCase> = vec![];
    let mut last_err = String::new();
    for seed_idx in 0..8usize {
        if cases.len() >= 5 {
            break;
        }
        match super::case::make_case(prog, info, seed_idx, 0x5EED_0001 ^ (seed_idx as u64).wrapping_mul(7919)) {
            Ok(c) => cases.push(c),
            Err(e) => last_err = e,
        }
    }
    if cases.len() < 5 {
        println!("{file} {disp}: untested (only {} of 5 seeds give a case: {last_err})", cases.len());
        return Verdict::Untested;
    }
    let mut status = Verdict::Equal;
    let mut ref_missing = false;
    let (mut changed_total, mut bytes_total, mut max_ulp_all) = (0usize, 0usize, 0u64);
    for (si, case) in cases.iter().enumerate() {
        eprintln!("gpu-tests {file} {disp} seed{si}: CPU forward ({} lanes, group {})", case.total, case.group_size);
        let fwd = match cpu_case_bytes(d, reader, &[file.to_string()], &info.name, case, super::cx::LaneOrder::Forward) {
            Ok(b) => b,
            Err(e) => {
                println!("{file} {disp} seed{si}: CPU way failed: {e}");
                return Verdict::Failed;
            }
        };
        for (label, order) in [
            ("backward", super::cx::LaneOrder::Backward),
            ("random", super::cx::LaneOrder::Perm(perm_for_case(case, 0xBEE5 + si as u64))),
        ] {
            match cpu_case_bytes(d, reader, &[file.to_string()], &info.name, case, order) {
                Ok(other) => {
                    let (same, _, _) = compare_bytes(&other, &fwd, case);
                    if !same {
                        let first = other.iter().zip(fwd.iter()).position(|(a, b)| a != b).unwrap_or(usize::MAX);
                        let lo = first.saturating_sub(8);
                        let hi = (first + 16).min(fwd.len());
                        println!("{file} {disp} seed{si}: CPU result depends on lane order ({label} differs from forward at byte {first}, {} vs {} bytes; {} {} vs {} {})", other.len(), fwd.len(), hex_bytes(&fwd[lo..hi]), label, hex_bytes(&other[lo..hi]), label);
                        status = Verdict::Differing;
                    }
                }
                Err(e) => {
                    println!("{file} {disp} seed{si}: CPU way failed ({label}): {e}");
                    return Verdict::Failed;
                }
            }
        }
        // The independent reference (emit::reference, from SYNTAX.md chapter 19):
        // CPU == GPU is no evidence where both share a lowering.
        match super::reference::reference_bytes(prog, info, case) {
            Ok(rb) => {
                let (eq, ulp, _) = compare_bytes(&rb, &fwd, case);
                if !eq {
                    let first = rb.iter().zip(fwd.iter()).position(|(a, b)| a != b).unwrap_or(usize::MAX);
                    println!("{file} {disp} seed{si}: reference differs from the CPU way ({} bytes differ, max float diff {} ulp, first at {first}: ref {} vs cpu {})", bytes_differ(&rb, &fwd), ulp, hex_bytes(&rb[first.saturating_sub(4)..(first + 12).min(rb.len())]), hex_bytes(&fwd[first.saturating_sub(4)..(first + 12).min(fwd.len())]));
                    status = Verdict::Differing;
                }
            }
            Err(reason) => {
                ref_missing = true;
                println!("{file} {disp} seed{si}: no reference ({reason})");
            }
        }
        eprintln!("gpu-tests {file} {disp} seed{si}: GPU launch");
        let desc = desc_from_case(info, case);
        let spec = out_dir().join(format!("case-{}-{}-{si}.spec", std::process::id(), super::types::mangle(&info.name)));
        if let Err(e) = super::gpu::save_spec(&spec, ptxp, &desc) {
            println!("{file} {disp} seed{si}: writing the launch spec failed: {e}");
            return Verdict::Failed;
        }
        let exe = std::env::current_exe().unwrap_or_else(|_| std::path::PathBuf::from("gab"));
        let (code, gpu) = run_process_bytes(&exe, &["gpu-one".to_string(), spec.to_string_lossy().into_owned()], 15);
        let _ = std::fs::remove_file(&spec);
        if code != 0 {
            let tail: String = String::from_utf8_lossy(&gpu).chars().rev().take(400).collect::<String>().chars().rev().collect();
            println!("{file} {disp} seed{si}: GPU run failed (exit {code}): {tail}");
            return Verdict::Failed;
        }
        let init = desc.initial_bytes();
        let changed = bytes_differ(&gpu, &init);
        changed_total += changed;
        bytes_total += desc.total_bytes();
        let (equal, ulp, _fdiff) = compare_bytes(&gpu, &fwd, case);
        max_ulp_all = max_ulp_all.max(ulp);
        if !equal {
            println!(
                "{file} {disp} seed{si}: differing from the CPU way ({} of {} bytes differ, max float diff {} ulp)",
                bytes_differ(&gpu, &fwd),
                gpu.len(),
                ulp
            );
            let at = |b: &[u8], k: usize| b.get(k..k + 4).map_or(0, |w| u32::from_le_bytes(w.try_into().unwrap()));
            for k in (0..gpu.len().min(fwd.len()) / 4).map(|k| 4 * k).filter(|&k| at(&gpu, k) != at(&fwd, k)).take(4) {
                println!("  word {}: card {:#010x}, CPU {:#010x}", k / 4, at(&gpu, k), at(&fwd, k));
            }
            status = Verdict::Differing;
        }
    }
    // One large case for the chained kernels (grid scans, reserve_in_order:
    // their PTX carries gab-chain globals for this entry): 200000 groups,
    // more than a card holds at once, with a 20 s limit on the launch. The
    // point of the case is completion (no hang waiting for groups that never
    // start, no illegal address); the values are already compared against
    // the CPU way and the reference at the small sizes above, and the CPU
    // forward way does not finish at this size in reasonable time.
    if status == Verdict::Equal && !ref_missing {
        let mangled = super::types::mangle(&info.name);
        let chained = std::fs::read(ptxp).map_or(false, |b| {
            let head = String::from_utf8_lossy(&b[..b.len().min(1 << 20)]);
            head.lines().any(|l| l.starts_with("// gab-chain") && l.contains(&info.name))
        });
        if chained {
            if let Ok(case) = super::case::make_case(prog, info, super::case::LARGE_SEED, 0x1A26_E0001) {
                let groups = case.total / case.group_size.max(1);
                if groups >= 200_000 {
                    eprintln!("gpu-tests {file} {disp}: large case ({} lanes, {} groups)", case.total, groups);
                    let desc = desc_from_case(info, &case);
                    let spec = out_dir().join(format!("case-{}-{}-large.spec", std::process::id(), mangled));
                    match super::gpu::save_spec(&spec, ptxp, &desc) {
                        Ok(()) => {
                            let exe = std::env::current_exe().unwrap_or_else(|_| std::path::PathBuf::from("gab"));
                            let (code, gpu) = run_process_bytes(&exe, &["gpu-one".to_string(), spec.to_string_lossy().into_owned()], 20);
                            let _ = std::fs::remove_file(&spec);
                            if code != 0 {
                                let tail: String = String::from_utf8_lossy(&gpu).chars().rev().take(400).collect::<String>().chars().rev().collect();
                                println!("{file} {disp}: large case GPU run failed (exit {code}): {tail}");
                                status = Verdict::Failed;
                            } else {
                                println!("{file} {disp}: large case completed ({} lanes, {} groups, {} of {} output bytes changed)", case.total, groups, bytes_differ(&gpu, &desc.initial_bytes()), gpu.len());
                            }
                        }
                        Err(e) => {
                            println!("{file} {disp}: large case spec failed: {e}");
                            status = Verdict::Failed;
                        }
                    }
                }
            }
        }
    }
    if status == Verdict::Equal && ref_missing {
        println!("{file} {disp}: untested (no reference covers this kernel in {} seeds)", cases.len());
        return Verdict::Untested;
    }
    if status == Verdict::Equal && changed_total == 0 {
        println!("{file} {disp}: untested (output never changed in {} seeds)", cases.len());
        return Verdict::Untested;
    }
    match status {
        Verdict::Equal => println!(
            "{file} {disp}: equal ({} seeds, {changed_total} of {bytes_total} output bytes changed from the initial contents, max float diff {max_ulp_all} ulp)",
            cases.len()
        ),
        Verdict::Differing => println!("{file} {disp}: differing"),
        _ => {}
    }
    status
}

/// The functions of the files as definitions of Lean, with what they need.
pub fn lean(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let after = |w: &str| args.iter().position(|a| a == w).and_then(|i| args.get(i + 1)).cloned();
    let (out, only) = (after("--out"), after("--only"));
    let mut files: Vec<String> = args.iter().enumerate().filter(|(i, a)| !a.starts_with("--") && (*i == 0 || !matches!(args[i - 1].as_str(), "--out" | "--only"))).map(|a| a.1.clone()).collect();
    if files.is_empty() { eprintln!("usage: gab lean FILE... --out DIR [--only NAME,...] [--check]"); return false; }
    let krate = crate::crates::file_of(&files[0]);
    let mut named = None;
    if crate::crates::is_crate(&std::fs::read_to_string(&krate).unwrap_or_default()) {
        match opened(&krate, &[]) {
            Ok(p) => { named = Some(std::fs::canonicalize(&krate).ok().and_then(|k| Some(k.parent()?.file_name()?.to_string_lossy().into_owned())).unwrap_or_else(|| "crate".into())); files = p.every_file(); }
            Err(e) => { eprintln!("{e}"); return false; }
        }
    }
    let only: Option<Vec<String>> = only.map(|o| o.split(',').map(|s| s.to_string()).collect());
    let stem = |f: &str| std::path::Path::new(f).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let mut name: String = named.clone().unwrap_or_else(|| stem(&files[0])).replace(['-', '.'], "_");
    if let Some(c) = name.get_mut(0..1) { c.make_ascii_uppercase(); }
    // The bodies of the library are read where a function needs them.
    let mut all = files.clone();
    let (text, not, good, notes, asked) = loop {
        let cli = Cli { simulated_machine: false, files: all.clone(), target: Target::X86, out: None, check: false, unchecked: false, refused_too: false, gpu: false, opt: true, sanitize: None, after: vec![] };
        let Some((s, ..)) = load_checked(d, reader, &cli) else { return false };
        let prog = crate::vc::convert::program(&mut s.clone());
        let want: Vec<usize> = prog.decls_all().iter().enumerate().filter(|(_, x)| {
            let n = if x.owner.is_empty() { x.name.to_string() } else { format!("{}.{}", x.owner, x.name) };
            &*x.kind == "fn" && x.body.is_some() && files.iter().any(|f| f.ends_with(&*x.at.0) || x.at.0.ends_with(f.as_str())) && only.as_ref().is_none_or(|o| o.contains(&n))
        }).map(|x| x.0).collect();
        let r = crate::lean::export(&prog, &want, &named.as_ref().map(|n| format!("the crate {n}")).unwrap_or_else(|| files.iter().map(|f| f.rsplit('/').next().unwrap_or("")).collect::<Vec<_>>().join(", ")));
        let n = all.len();
        for (_, why) in &r.1 { if let Some(m) = why.split("the operation std.").nth(1) { let f = format!("std/{}.gab", m.split('.').next().unwrap_or("")); if std::path::Path::new(&f).exists() && !all.iter().any(|a| a.ends_with(&f)) { all.push(f); } } }
        if all.len() == n { break (r.0, r.1, r.2, r.3, want.len()); }
    };
    for (n, why) in &not { println!("not translated: {n}: {why}"); }
    for n in &notes { println!("note: {n}"); }
    println!("lean: {} of {} functions translated, {good} with those they call", asked - not.len(), asked);
    let Some(out) = out else { print!("{text}"); return true };
    if args.iter().any(|a| a == "--check") { return crate::lean::check::proofs(&out, &[("Gab.lean", crate::lean::PRELUDE), (&format!("{name}.lean"), &text)]); }
    let write = |f: &str, t: &str| { let p = format!("{out}/{f}"); if std::fs::read_to_string(&p).ok().as_deref() != Some(t) { std::fs::write(&p, t).map_err(|e| eprintln!("{p}: {e}")).is_ok() } else { true } };
    std::fs::create_dir_all(&out).is_ok() && write("Gab.lean", crate::lean::PRELUDE) && write(&format!("{name}.lean"), &text)
}

/// Every kernel of the files with what the front of the own pipeline makes of it. `--out DIR` writes each graph to a
/// file of its own, as `back::text` reads it.
pub fn gir(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let mut args = args.to_vec();
    let out = args.iter().position(|a| a == "--out").filter(|k| k + 1 < args.len()).map(|k| { args.remove(k); args.remove(k) });
    let quiet = out.is_some() || args.iter().any(|a| a == "--count");
    let (mut good, mut bad) = (0, 0);
    for file in args.iter().filter(|a| !a.starts_with("--")) {
        let Some((prog, infos)) = kernels_of(d, reader, std::slice::from_ref(file)) else { println!("{file}: no program"); bad += 1; continue };
        for i in &infos {
            match own_gir(&prog, i) {
                Ok(g) => {
                    good += 1;
                    if let Some(dir) = &out {
                        let to = format!("{dir}/{}-{}.gir", base(file).trim_end_matches(".gab"), i.name);
                        if let Err(e) = std::fs::write(&to, back::text::write(&g)) { println!("{to}: {e}"); return false; }
                    }
                    if quiet { println!("{file} {}: {} nodes, {} blocks", i.name, g.n.len(), g.b.len()); } else { println!("{}", g.show()); } }
                Err(e) => { bad += 1; println!("{file} {}: NOT: {e}", i.name); }
            }
        }
    }
    println!("gir: {good} kernels, {bad} not");
    bad == 0
}
pub(crate) fn kernels_of(d: &Doc, reader: &Arc<Reader>, files: &[String]) -> Option<(Prog, Vec<FnInfo>)> {
    let cli2 = Cli { simulated_machine: false, files: files.to_vec(), target: Target::Ptx, out: None, check: false, unchecked: false, refused_too: false, gpu: true, opt: true, sanitize: None, after: vec![] };
    let (s, p, proved_checks, facts) = load_checked(d, reader, &cli2)?;
    let prog = crate::vc::convert::program(&mut s.clone());
    let (mut cx, _) = build_cx(s, p, proved_checks, facts, &cli2, &Mode::Ptx, files);
    cx.finish();
    let infos = cx.fns.iter().filter(|i| i.kernel).cloned().collect();
    Some((prog, infos))
}
pub(crate) fn own_gir(p: &Prog, i: &FnInfo) -> Result<back::gir::Gir, String> {
    let (_, group, _) = super::func::kernel_grid_parts(p, i.decl);
    crate::low::kernel(p, i.decl, &i.bind, &format!("gab_kernel_{}", i.name), &i.params, launch_block(p, &group))
}

pub fn gpu_tests(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let fake = args.iter().any(|a| a == "--fake");
    let mut files: Vec<String> = args.iter().filter(|a| !a.starts_with("--")).cloned().collect();
    if files.is_empty() {
        files = default_compute_files();
    }
    if fake {
        return gpu_fake_test(d, reader, &files);
    }
    let (mut n, mut equal, mut differing, mut failed, mut untested) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for file in &files {
        eprintln!("gpu-tests {file}: emitting PTX");
        let Some((ptx_opt, prog, infos)) = build_ptx_full(d, reader, std::slice::from_ref(file), false) else {
            n += 1;
            failed += 1;
            println!("{file}: build failed (see above)");
            continue;
        };
        if infos.is_empty() {
            println!("{file}: no kernels (PTX validated by llc)");
            continue;
        }
        let Some(ptxp) = ptx_opt else {
            n += infos.len();
            failed += infos.len();
            println!("{file}: PTX refused for {} kernel(s)", infos.len());
            continue;
        };
        for info in &infos {
            n += 1;
            match test_kernel(d, reader, file, &prog, info, &ptxp) {
                Verdict::Equal => equal += 1,
                Verdict::Differing => differing += 1,
                Verdict::Failed => failed += 1,
                Verdict::Untested => untested += 1,
            }
        }
    }
    println!("gpu-tests: {n} kernels, {equal} equal, {differing} differing, {failed} failed, {untested} untested");
    differing == 0 && failed == 0 && untested == 0
}

fn gpu_fake_test(d: &Doc, reader: &Arc<Reader>, files: &[String]) -> bool {
    // Build the fake libcuda (in the test directory) and check the loader's calls against it.
    let dir = out_dir();
    let fake_so = dir.join("libcuda.so.1");
    let src = std::path::PathBuf::from("prototype/gab/fake/libcuda.c");
    let clang_bin = clang();
    let st = std::process::Command::new(&clang_bin)
        .args(["-shared", "-fPIC", "-O2", src.to_str().unwrap_or(""), "-o", fake_so.to_str().unwrap_or("")])
        .status();
    match st {
        Ok(s) if s.success() => {}
        _ => {
            eprintln!("gpu-tests --fake: building the fake libcuda with {clang_bin} failed");
            println!("gpu-tests: 0 kernels, 0 equal, 0 differing, 1 failed, 0 untested");
            return false;
        }
    }
    let logp = dir.join("fake-cuda.log");
    let _ = std::fs::remove_file(&logp);
    std::env::set_var("GAB_CUDA_LIB", fake_so.to_str().unwrap_or(""));
    std::env::set_var("FAKE_CUDA_LOG", logp.to_string_lossy().as_ref());
    let Some((ptx_opt, prog, infos)) = build_ptx_full(d, reader, files, false) else {
        println!("gpu-tests: 0 kernels, 0 equal, 0 differing, 1 failed, 0 untested");
        return false;
    };
    let n = infos.len();
    let mut failed = 0usize;
    let mut untested = 0usize;
    let mut launched: Vec<String> = vec![];
    let Some(ptxp) = ptx_opt else {
        println!("gpu-tests: {n} kernels, 0 equal, 0 differing, {} failed, 0 untested", infos.len());
        return false;
    };
    if infos.is_empty() {
        eprintln!("gpu-tests --fake: no kernels in {:?}", files);
        println!("gpu-tests: 0 kernels, 0 equal, 0 differing, 0 failed, 1 untested");
        return false;
    }
    for info in &infos {
        match super::case::make_case(&prog, info, 0, 0x5EED) {
            Ok(case) => {
                let desc = desc_from_case(info, &case);
                launched.push(desc.name.clone());
                let mut bad = false;
                if let Err(e) = super::gpu::launch_one(&ptxp, &desc) {
                    eprintln!("gpu-tests --fake: launch failed: {e}");
                    bad = true;
                }
                // The fake computes nothing, so the CPU way is compared against the
                // independent reference here; a kernel without a reference is untested.
                match cpu_case_bytes(d, reader, files, &info.name, &case, super::cx::LaneOrder::Forward) {
                    Ok(cpu) => match super::reference::reference_bytes(&prog, info, &case) {
                        Ok(rb) => {
                            let (eq, ulp, _) = compare_bytes(&rb, &cpu, &case);
                            if !eq {
                                {
                                    let first = rb.iter().zip(cpu.iter()).position(|(a, b)| a != b).unwrap_or(usize::MAX);
                                    eprintln!("gpu-tests --fake: {} reference differs from the CPU way ({} bytes, max {} ulp, first at {first}: ref {} vs cpu {})", prog.full(info.decl), bytes_differ(&rb, &cpu), ulp, hex_bytes(&rb[first.saturating_sub(4)..(first + 12).min(rb.len())]), hex_bytes(&cpu[first.saturating_sub(4)..(first + 12).min(cpu.len())]));
                                }
                                bad = true;
                            }
                        }
                        Err(reason) => {
                            eprintln!("gpu-tests --fake: {} no reference ({reason})", prog.full(info.decl));
                            untested += 1;
                        }
                    },
                    Err(e) => {
                        eprintln!("gpu-tests --fake: {} CPU way failed: {e}", prog.full(info.decl));
                        bad = true;
                    }
                }
                if bad {
                    failed += 1;
                }
            }
            Err(e) => {
                eprintln!("gpu-tests --fake: {} has no case: {e}", prog.full(info.decl));
                untested += 1;
            }
        }
    }
    let log = std::fs::read_to_string(&logp).unwrap_or_default();
    let lines: Vec<&str> = log.lines().collect();
    let pos = |name: &str| lines.iter().position(|l| l.starts_with(name));
    let order = ["cuInit", "cuDeviceGet", "cuDevicePrimaryCtxRetain", "cuCtxSetCurrent", "cuModuleLoadDataEx", "cuModuleGetFunction", "cuMemAlloc_v2", "cuMemcpyHtoD_v2", "cuLaunchKernel", "cuCtxSynchronize", "cuMemcpyDtoH_v2"];
    let mut ok = failed == 0 && untested == 0;
    let mut last: Option<usize> = None;
    for name in order {
        match pos(name) {
            Some(i) => {
                if let Some(prev) = last {
                    if i <= prev {
                        eprintln!("gpu-tests --fake: {name} out of order");
                        ok = false;
                    }
                }
                last = Some(i);
            }
            None => {
                eprintln!("gpu-tests --fake: {name} never called");
                ok = false;
            }
        }
    }
    for desc_name in &launched {
        let want = format!("cuLaunchKernel {desc_name} ");
        if !lines.iter().any(|l| l.starts_with(&want)) {
            eprintln!("gpu-tests --fake: kernel {desc_name} never launched by name");
            ok = false;
        }
    }
    if lines.iter().any(|l| l.starts_with("cuModuleLoadData ")) {
        eprintln!("gpu-tests --fake: the plain cuModuleLoadData was used");
        ok = false;
    }
    println!("gpu-tests --fake: {} ({} calls logged)", if ok { "PASS" } else { "FAIL" }, lines.len());
    let equal = launched.len().saturating_sub(failed + untested);
    println!("gpu-tests: {n} kernels, {equal} equal, 0 differing, {failed} failed, {untested} untested");
    ok
}


/// The semantics pass's refusals, grouped by the module they fall in.
/// Only this pass runs here: over a whole-tree program the borrow pass
/// recurses without bound and aborts the process (measured: stack
/// overflow even on a 2 GB thread stack, where a single program's load
/// is fine), and the vc pass would dominate the run. Build and run keep
/// the full chain per program through `load_checked`.
///
/// A refusal names only a file and a line. Over the whole tree every
/// program file stands in the document under the one file `SYNTAX`, cut
/// into pieces at its `// file.gab` lines, so the piece a line falls in
/// gives the module. With files given, only their own pieces count: the
/// document copies of the same programs are not the text asked about.
/// The document's own short examples (`block` modules) are announced
/// refusals and never count here. A refusal the text announces (a mark of
/// `expect`, in the document or in a given file) never counts either: a
/// module whose refusals are all announced counts as announced, not refused.
fn refusals_by_module(reports: &[crate::pass::Report], srcs: &[sem::source::Src], bases: &HashSet<String>, unannounced: &std::collections::BTreeSet<(crate::base::name::Name, usize, crate::base::name::Name, String)>) -> HashMap<String, Vec<String>> {
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    for r in reports.iter().flat_map(|r| r.refusals.iter()) {
        if !unannounced.contains(&(r.file, r.line, r.name, r.text.clone())) {
            continue;
        }
        let mut found: Option<&sem::source::Src> = None;
        for src in srcs {
            if src.file != r.file {
                continue;
            }
            let lo = src.line + 1;
            let hi = src.line + src.text.lines().count();
            if r.line >= lo && r.line <= hi {
                found = Some(src);
                break;
            }
            if src.line < r.line && found.is_none_or(|f| src.line > f.line) {
                found = Some(src);
            }
        }
        let Some(src) = found else { continue };
        let (module, _) = src.module();
        let mname = module.to_string();
        let include = if bases.is_empty() {
            src.file.to_string() == sem::source::DOCUMENT && !mname.starts_with("block")
        } else {
            bases.contains(&src.file.to_string())
        };
        if include {
            out.entry(mname).or_default().push(format!("{r}"));
        }
    }
    out
}

pub fn run_tests(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let cli = parse(args, &["run-tests"]);
    // With files given, the full chain stands before the tests run, as for
    // a build: what any pass refuses in a reached module is refused here,
    // not emitted and run. Without files the whole tree is the document
    // run: modules are named per refusal below instead of stopping at the
    // first, and announced refusals stay announced there.
    let load_cli = Cli {
        simulated_machine: cli.simulated_machine,
        files: cli.files.clone(),
        target: cli.target,
        out: cli.out.clone(),
        check: cli.check,
        unchecked: cli.unchecked || cli.files.is_empty(),
        refused_too: cli.refused_too,
        gpu: cli.gpu,
        opt: cli.opt,
        sanitize: cli.sanitize.clone(),
        after: cli.after.clone(),
    };
    let Some((s, p, proved_checks, facts)) = load_checked(d, reader, &load_cli) else { return false };
    let given_files = read_files(&cli.files);
    let srcs = sem::source::sources(d, &given_files);
    let bases: HashSet<String> = cli.files.iter().map(|f| f.clone()).collect();
    // The refusals the text does not announce: the document's marks and a
    // given file's own marks judge the sem refusals exactly as the document
    // run judges them (see `expect::judge`).
    let unannounced: std::collections::BTreeSet<(crate::base::name::Name, usize, crate::base::name::Name, String)> = {
        let report = crate::pass::Report { pass: "sem", refusals: s.refusals().into_iter().cloned().collect(), facts: vec![], notes: vec![], summary: String::new() };
        let mut marks = crate::expect::of_document(&d.text);
        marks.extend(given_files.iter().flat_map(crate::expect::of_file));
        crate::expect::judge(std::slice::from_ref(&report), &marks)
            .unexpected
            .iter()
            .map(|(_, r)| (r.file, r.line, r.name, r.text.clone()))
            .collect()
    };
    // Group test entries by module.
    let mut by_mod: Vec<(usize, Vec<usize>)> = vec![];
    for (di, x) in p.decls_all().iter().enumerate() {
        if &*&*x.kind != "fn" || on_name(&p, di).as_deref() != Some("test") || !in_files(&p, di, &bases) {
            continue;
        }
        match by_mod.iter_mut().find(|m| m.0 == x.m) {
            Some(m) => m.1.push(di),
            None => by_mod.push((x.m, vec![di])),
        }
    }
    // Only what the checker accepts is run; a refused module is named,
    // counted and fails the run (unless --refused-too, for compiler work).
    // A module whose test declarations the refusal took away never reaches
    // the loop below, so what it did not claim is named after the loop:
    // no module drops out of this command in silence.
    let refused = if cli.refused_too {
        HashMap::new()
    } else if cli.files.is_empty() {
        // The whole-tree run judges every pass, through the one function.
        let flags = crate::vc::Flags { files_only: false, threads: 4, ..Default::default() };
        let checked = crate::check::check_program(d, reader, &[], &flags);
        let marks = crate::expect::of_document(&d.text);
        let unannounced: std::collections::BTreeSet<(crate::base::name::Name, usize, crate::base::name::Name, String)> =
            crate::expect::judge(&checked.reports, &marks).unexpected.iter().map(|(_, r)| (r.file, r.line, r.name, r.text.clone())).collect();
        refusals_by_module(&checked.reports, &srcs, &bases, &unannounced)
    } else {
        let report = crate::pass::Report { pass: "sem", refusals: s.refusals().into_iter().cloned().collect(), facts: vec![], notes: vec![], summary: String::new() };
        refusals_by_module(std::slice::from_ref(&report), &srcs, &bases, &unannounced)
    };
    // A module that is not translated ran no test, so the run failed; the one kernel module
    // whose device a hosted target lacks is named here.
    let mut notr_new = false;
    let (mut ran, mut passed, mut notr_count, mut refused_count) = (0usize, 0usize, 0usize, 0usize);
    let (mut sim_count, mut sim_tests) = (0usize, 0usize);
    let mut claimed: HashSet<String> = HashSet::new();
    let mut seen_files: HashSet<String> = HashSet::new();
    for (module, tests) in &by_mod {
        let mname = p.m(*module).name.to_string();
        if let Some(&di) = tests.first() {
            seen_files.insert(p.d(di).at.0.to_string());
        }
        if let Some(bad) = refused.get(&mname) {
            claimed.insert(mname.clone());
            refused_count += 1;
            if bad.len() > 1 {
                println!("{mname}: refused: {} (+{} more)", bad[0], bad.len() - 1);
            } else {
                println!("{mname}: refused: {}", bad[0]);
            }
            continue;
        }
        let (mut cx, _notes) = build_cx(s.clone(), crate::vc::convert::program(&mut s.clone()), proved_checks.clone(), facts.clone(), &cli, &Mode::Tests(tests.clone()), &cli.files);
        cx.finish();
        if !cx.errors.is_empty() {
            notr_count += 1;
            notr_new |= mname != "low.sched";
            println!("{mname}: {} tests, not translated: {}", tests.len(), cx.errors.first().cloned().unwrap_or_default());
            continue;
        }
        // The test harness wrapper is generated in assemble(); test-list instances are the roots.
        let text = assemble(&mut cx, Mode::Tests(tests.clone()), tests, false);
        let stem = format!("tests-{}-{}", mname.replace('.', "-"), std::process::id());
        match compile_exe(&text, &stem, cli.opt) {
            Ok(exe) => {
                let (code, out) = run_process(&exe, &[], 20);
                let mut pass = 0usize;
                for line in out.lines() {
                    if line.ends_with("pass") {
                        pass += 1;
                    } else if line.contains("gabtest") {
                        eprintln!("{line}");
                    }
                }
                print!("{out}");
                ran += tests.len();
                if cx.simulated_used {
                    // A simulated run is evidence about the simulator, not
                    // about a host translation: counted apart, never passed.
                    sim_count += 1;
                    sim_tests += tests.len();
                    println!("{mname}: {} of {} simulated (exit {code})", pass, tests.len());
                } else {
                    passed += pass;
                    println!("{mname}: {} of {} passed (exit {code})", pass, tests.len());
                }
            }
            Err(e) => {
                notr_count += 1;
                notr_new = true;
                println!("{mname}: {} tests, not translated: {}", tests.len(), e.lines().take(4).collect::<Vec<_>>().join(" | "));
            }
        }
    }
    let mut unclaimed: Vec<&String> = refused.keys().filter(|m| !claimed.contains(*m)).collect();
    unclaimed.sort();
    for mname in unclaimed {
        let bad = &refused[mname];
        refused_count += 1;
        if bad.len() > 1 {
            println!("{mname}: refused: {} (+{} more)", bad[0], bad.len() - 1);
        } else {
            println!("{mname}: refused: {}", bad[0]);
        }
    }
    if !bases.is_empty() {
        let refused_files: HashSet<String> =
            s.refusals().iter().map(|r| r.file.to_string()).filter(|f| bases.contains(f)).collect();
        let mut given: Vec<&String> = bases.iter().collect();
        given.sort();
        for f in given {
            if !seen_files.contains(f) && !refused_files.contains(f) {
                println!("{f}: 0 tests");
            }
        }
    }
    println!("run-tests: {ran} ran, {passed} passed, {sim_count} modules simulated ({sim_tests} tests), {notr_count} modules not translated, {refused_count} modules refused");
    passed + sim_tests == ran && refused_count == 0 && !notr_new
}

pub fn run_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run(d, reader, seed, count)
}

pub fn run_front_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run_front(d, reader, seed, count)
}

pub fn run_race_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run_race(d, reader, seed, count)
}

pub fn run_mix_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run_mix(d, reader, seed, count)
}

pub fn run_wide_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run_wide(d, reader, seed, count)
}

pub fn run_uninit_fuzz(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let seed: u64 = args.first().and_then(|x| x.parse().ok()).unwrap_or(0);
    let count: usize = args.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    super::fuzz::run_uninit(d, reader, seed, count)
}

pub fn check_refusals_pub(d: &Doc, reader: &Arc<Reader>, cli: &Cli) -> Vec<String> {
    let files = read_files(&cli.files);
    let flags = crate::vc::Flags { files_only: false, threads: 4, ..Default::default() };
    let checked = crate::check::check_program(d, reader, &files, &flags);
    crate::check::reached_refusals(&checked)
}

pub fn load_checked_pub(d: &Doc, reader: &Arc<Reader>, cli: &Cli) -> Option<(Sem, Prog, std::collections::HashSet<(String, i64)>, super::cx::LoadedFacts)> {
    load_checked(d, reader, cli)
}
pub fn build_for_fuzz(s: Sem, p: Prog, cli: &Cli) -> (Cx, Vec<String>) {
    build_cx(s, p, Default::default(), Default::default(), cli, &Mode::Main, &cli.files)
}

/// As `build_for_fuzz`, with the proved checks and the checker's facts from
/// the checked load: a facts build of a fuzz program must carry them, or
/// the comparison against the unchecked build compares nothing.
pub fn build_for_fuzz_facts(s: Sem, p: Prog, proved: std::collections::HashSet<(String, i64)>, facts: super::cx::LoadedFacts, cli: &Cli) -> (Cx, Vec<String>) {
    build_cx(s, p, proved, facts, cli, &Mode::Main, &cli.files)
}
pub fn assemble_pub(cx: &mut Cx) -> String {
    assemble(cx, Mode::Main, &[], false)
}
pub fn assemble_pub_stacked(cx: &mut Cx, stacked: bool) -> String {
    assemble(cx, Mode::Main, &[], stacked)
}
pub fn compile_exe_pub(ll: &str, stem: &str) -> Result<std::path::PathBuf, String> {
    compile_exe(ll, stem, true)
}
pub fn compile_exe_pub_opt(ll: &str, stem: &str, opt: bool) -> Result<std::path::PathBuf, String> {
    compile_exe(ll, stem, opt)
}
pub fn run_process_pub(exe: &std::path::Path, timeout_secs: u64) -> (i32, String) {
    run_process(exe, &[], timeout_secs)
}

pub fn run_process_bytes_pub(exe: &std::path::Path, args: &[String], timeout_secs: u64) -> (i32, Vec<u8>) {
    run_process_bytes(exe, args, timeout_secs)
}

pub fn out_dir_pub() -> std::path::PathBuf {
    out_dir()
}

pub fn build_ptx_full_pub(d: &Doc, reader: &Arc<Reader>, files: &[String], unchecked: bool) -> Option<(Option<std::path::PathBuf>, Prog, Vec<FnInfo>)> {
    build_ptx_full(d, reader, files, unchecked)
}

pub fn cpu_case_bytes_pub(
    d: &Doc,
    reader: &Arc<Reader>,
    files: &[String],
    info_name: &str,
    case: &super::case::KernelCase,
    order: super::cx::LaneOrder,
) -> Result<Vec<u8>, String> {
    cpu_case_bytes(d, reader, files, info_name, case, order)
}

pub fn perm_for_case_pub(case: &super::case::KernelCase, seed: u64) -> Vec<i64> {
    perm_for_case(case, seed)
}

pub fn compare_bytes_pub(gpu: &[u8], cpu: &[u8], case: &super::case::KernelCase) -> (bool, u64, bool) {
    compare_bytes(gpu, cpu, case)
}

/// The constant widths a kernel is dispatched at anywhere in the program text.
fn dispatch_widths(p: &Prog, kernel: usize) -> Vec<Str> {
    fn walk_e(e: &Ex, kernel: usize, out: &mut Vec<Str>) {
        match &e.k {
            K::Call(c) => {
                if c.fun == Some(kernel) {
                    if let K::Fld(recv, _) = &c.f.k {
                        if let K::Gen(_, gs) = &recv.k {
                            for g in gs.iter().flatten() {
                                out.push(show(g).into());
                            }
                        }
                    }
                    if let K::Gen(_, gs) = &c.f.k {
                        for g in gs.iter().flatten() {
                            out.push(show(g).into());
                        }
                    }
                }
                walk_e(&c.f, kernel, out);
                if let Some(r) = &c.recv {
                    walk_e(r, kernel, out);
                }
                for (_, a) in &c.a {
                    walk_e(a, kernel, out);
                }
            }
            K::Bin(_, a, b) | K::Rng(_, a, b) => {
                walk_e(a, kernel, out);
                walk_e(b, kernel, out);
            }
            K::Un(_, a) | K::As(a, _) | K::Try(a) | K::Gen(a, _) => walk_e(a, kernel, out),
            K::Arr(v) | K::Idxn(_, v) => {
                for x in v {
                    walk_e(x, kernel, out);
                }
            }
            K::Rep(a, b) | K::Orelse(a, b) | K::Idx(a, b) => {
                walk_e(a, kernel, out);
                walk_e(b, kernel, out);
            }
            K::Fld(a, _) => walk_e(a, kernel, out),
            K::Lend(a, b, c) => {
                walk_e(a, kernel, out);
                walk_e(b, kernel, out);
                walk_e(c, kernel, out);
            }
            _ => {}
        }
    }
    fn walk_b(b: &Blk, kernel: usize, out: &mut Vec<Str>) {
        for s in b.iter() {
            match &s.k {
                Sk::Let(_, _, v, end) => {
                    if let Some(v) = v {
                        walk_e(v, kernel, out);
                    }
                    if let End::Val(x) = end {
                        walk_e(x, kernel, out);
                    }
                    if let End::Block(_, bb) = end {
                        walk_b(bb, kernel, out);
                    }
                }
                Sk::Assign(p, _, v, end) => {
                    walk_e(p, kernel, out);
                    walk_e(v, kernel, out);
                    if let End::Val(x) = end {
                        walk_e(x, kernel, out);
                    }
                }
                Sk::Expr(x, end) => {
                    walk_e(x, kernel, out);
                    if let End::Val(y) = end {
                        walk_e(y, kernel, out);
                    }
                }
                Sk::Assert(x) => walk_e(x, kernel, out),
                Sk::Defer(bb, _) | Sk::Block(bb) => walk_b(bb, kernel, out),
                Sk::If(x, a, e) | Sk::When(x, a, e) => {
                    walk_e(x, kernel, out);
                    walk_b(a, kernel, out);
                    if let Some(e) = e {
                        walk_b(e, kernel, out);
                    }
                }
                Sk::Match(x, arms) => {
                    walk_e(x, kernel, out);
                    for (_, bb) in arms {
                        walk_b(bb, kernel, out);
                    }
                }
                Sk::With(gs, bb, e) => {
                    for (_, x) in gs {
                        walk_e(x, kernel, out);
                    }
                    walk_b(bb, kernel, out);
                    if let Some(e) = e {
                        walk_b(e, kernel, out);
                    }
                }
                Sk::Return(v, end, err, parts) => {
                    if let Some(v) = v {
                        walk_e(v, kernel, out);
                    }
                    if let Some(err) = err {
                        walk_e(err, kernel, out);
                    }
                    if let Some(parts) = parts {
                        for (_, x) in parts {
                            walk_e(x, kernel, out);
                        }
                    }
                    if let End::Val(x) = end {
                        walk_e(x, kernel, out);
                    }
                }
                Sk::Loop(l) => {
                    if let Some(x) = &l.src {
                        walk_e(x, kernel, out);
                    }
                    if let Some(x) = &l.c {
                        walk_e(x, kernel, out);
                    }
                    walk_b(&l.b, kernel, out);
                    if let Some(e) = &l.e {
                        walk_b(e, kernel, out);
                    }
                }
                Sk::Break(_) | Sk::Continue(_) => {}
            }
        }
    }
    let mut out: Vec<Str> = vec![];
    for d in p.decls_all() {
        if let Some(b) = &d.body {
            walk_b(b, kernel, &mut out);
        }
    }
    out.dedup();
    out
}
