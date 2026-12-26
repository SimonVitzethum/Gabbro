//! Attack on the store of answers: change one thing in the sources and ask whether the store
//! still says what a run without it says.
//!
//! `gab store-fuzz SEED N` fills a store of its own from an unchanged corpus (three small
//! modules of this file, exercising constants, clauses, a policy, a `when` choice, an
//! interface implemented twice, associated constants, methods, a static table, floats,
//! recursion and a function used as a value), then N times takes one change of one kind at
//! one place chosen by the seed — a body, a header, a clause, a type, a constant, a
//! declaration renamed, deleted, moved or added so another name is found, a module policy,
//! the `when` choice — builds the changed corpus, runs `vc` with the filled store and
//! without it, and compares every refusal, note and number of the two runs. A difference is
//! a wrong hit: an old answer kept for a changed program. Exit code 0 means no difference
//! was found, and, under a plant, that the plant was found.
//!
//! With `GAB_PLANT_STORE=1..6` one accessor of `Prog` writes no read down while the store
//! is filled and consulted, as a bug there would: reads of declarations, of name lookups,
//! of implemented constants, of who calls a declaration, of functions as values, or of
//! modules.
//! The run without the store never plants. A plant the attack does not find within its
//! changes is reported as not found and the run fails: the net must catch what it claims.
use super::prog;
use super::store;
use crate::base::doc::Doc;
use crate::base::tree::Reader;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::Ordering::Relaxed;

/// What a plant switches off, by `GAB_PLANT_STORE=1..6`: the accessor of `prog::PLANT`.
const PLANT_NAMES: [&str; 6] = ["declaration", "name lookup", "implemented constant", "called", "function as value", "module"];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        if n == 0 {
            return 0;
        }
        (self.next() % n as u64) as usize
    }
}

fn corpus() -> Vec<(String, String)> {
    vec![
        ("base.gab".into(), BASE.into()),
        ("impls.gab".into(), IMPLS.into()),
        ("more.gab".into(), MORE.into()),
    ]
}

const BASE: &str = r#"// attack corpus base
declare rules: policy(clause_steps: 100000);

pub const CAP: usize = 2 + 2;
pub const LIMIT: u32 = 100;

pub record Pair {
    a: u32;
    b: u32;
}

pub union Choice {
    none;
    some(u32);
}

pub interface Bound {
    const MAX: u32;
    fn bound(self: &Self) -> u32 ensures result <= 100;
}

pub fn clamp(x: u32) -> u32 requires x <= 100 ensures result <= 100 {
    if x > 100 { return 100; }
    return x;
}

pub fn use_clamp(x: u32) -> u32 requires x <= 100 ensures result <= 100 {
    return clamp(x);
}

pub fn first(xs: &[CAP]u8) -> u8 {
    return xs[0];
}

pub fn cap_len(xs: &[CAP]u8) -> u32 ensures result <= 4 {
    return xs.len as u32;
}

pub fn first2(xs: &[2 * CAP]u8) -> u8 requires xs.len >= 1 {
    return xs[0];
}

pub fn width_first(xs: &[WIDTH]u8) -> u32 ensures result <= 3 {
    return xs.len as u32;
}

pub fn impls_len(xs: &[impls.CAP]u8) -> u32 ensures result <= 4 {
    return xs.len as u32;
}

pub fn len_of[N: usize](xs: &[N]u8) -> u32 requires N <= 100 ensures result <= 100 {
    return xs.len as u32;
}

pub fn use_len(xs: &[CAP]u8) -> u32 ensures result <= 4 {
    return len_of(xs);
}

pub fn loop_sum(xs: &[]u32) -> u64 requires xs.len <= 10000 {
    let mut s: u64 = 0;
    for i in 0 ..< xs.len invariant s <= 4294967295 * i as u64 {
        s += xs[i] as u64;
    }
    return s;
}

const TRACE: bool = target.flag("trace", default: false);

when TRACE { pub const SLOTS: u32 = 4096; } else { pub const SLOTS: u32 = 1; }

pub fn slots(x: u32) -> u32 requires x <= SLOTS ensures result <= SLOTS {
    return x;
}
"#;

const IMPLS: &str = r#"// attack corpus impls
pub record Pair {
    a: u32;
    b: u32;
}

pub interface Bound {
    const MAX: u32;
    fn bound(self: &Self) -> u32 ensures result <= 100;
}


implement Bound for Pair {
    const MAX: u32 = 50;
    fn bound(self: &Self) -> u32 ensures result <= 50 {
        if self.a <= 50 { return self.a; }
        return 50;
    }
}

implement Bound for u32 {
    const MAX: u32 = 60;
    fn bound(self: &Self) -> u32 ensures result <= 60 {
        let x = *self;
        if x <= 60 { return x; }
        return 60;
    }
}

pub fn pair_bound(p: &Pair) -> u32 ensures result <= 50 {
    return p.bound();
}

pub fn arr_of_bound[T: Bound](xs: &[T.MAX]u8) -> u8 requires xs.len >= 1 && xs.len <= 10000 {
    return xs[0];
}

pub fn bound_len[T: Bound](xs: &[T.MAX]u8) -> u32 ensures result == T.MAX {
    return xs.len as u32;
}

pub fn use_bound_len(xs: &[50]u8) -> u32 ensures result == 50 {
    return bound_len::[Pair](xs);
}

pub fn under_max[T: Bound](x: u32) -> u32 requires x <= T.MAX ensures result <= x {
    return x;
}

pub fn use_under(x: u32) -> u32 requires x <= 50 ensures result <= 50 {
    return under_max::[Pair](x);
}
"#;

const MORE: &str = r#"// attack corpus more
pub const WIDTH: usize = 5;

pub fn ping(x: u32) -> u32 decreases x {
    if x == 0 { return 0; }
    return pong(x - 1);
}

pub fn pong(x: u32) -> u32 decreases x {
    if x == 0 { return 0; }
    return ping(x - 1);
}

fn hidden(x: u32) -> u32 {
    let y = x + 1;
    return y;
}

pub const TABLE: [3]u32 = [10, 20, 30];

pub fn table_at(i: usize) -> u32 requires i < 3 ensures result <= 30 {
    return TABLE[i];
}

pub fn halve(x: f64) -> f64 {
    return x / 2.0;
}

pub fn use_halve(x: f64) -> f64 {
    return halve(x) * 2.0;
}

pub type Op = fn(x: u32) -> u32;

pub fn apply_op(f: Op, x: u32) -> u32 {
    return f(x);
}

pub fn inc(x: u32) -> u32 {
    return x +% 1;
}

pub fn use_inc(x: u32) -> u32 {
    let f: Op = inc;
    return apply_op(f, x);
}

"#;

/// One place of a change.
#[derive(Clone)]
struct Site {
    /// Index in the corpus (-1: append to base.gab).
    unit: usize,
    at: (usize, usize),
    to: String,
    shown: String,
    /// For a moved declaration: the other unit it goes to.
    other: Option<usize>,
}

fn is_word(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn boundary(t: &str, s: usize, e: usize) -> bool {
    let b = t.as_bytes();
    (s == 0 || !is_word(b[s - 1])) && (e == b.len() || !is_word(b[e]))
}

fn words(t: &str, needle: &str) -> Vec<usize> {
    let mut out = vec![];
    let mut from = 0;
    while let Some(k) = t[from..].find(needle) {
        let s = from + k;
        if boundary(t, s, s + needle.len()) {
            out.push(s);
        }
        from = s + needle.len().max(1);
    }
    out
}

/// Every number token of `t` as (start, end, value), hex excluded.
fn numbers(t: &str) -> Vec<(usize, usize, i64)> {
    let b = t.as_bytes();
    let mut out = vec![];
    let mut i = 0;
    while i < b.len() {
        if b[i].is_ascii_digit() && (i == 0 || !is_word(b[i - 1])) {
            if b[i] == b'0' && b.get(i + 1) == Some(&b'x') {
                i += 2;
                continue;
            }
            let mut e = i;
            while e < b.len() && (b[e].is_ascii_digit() || b[e] == b'_') {
                e += 1;
            }
            if let Ok(v) = t[i..e].replace('_', "").parse::<i64>() {
                out.push((i, e, v));
            }
            i = e;
        } else {
            i += 1;
        }
    }
    out
}

fn line_of(t: &str, at: usize) -> &str {
    let s = t[..at].rfind('\n').map_or(0, |i| i + 1);
    let e = t[at..].find('\n').map_or(t.len(), |i| at + i);
    &t[s..e]
}

fn bump(unit: usize, t: &str, s: usize, e: usize, v: i64, delta: i64) -> Site {
    let nv = (v + delta).max(0);
    Site { unit, at: (s, e), to: nv.to_string(), shown: format!("{} -> {nv}", &t[s..e]), other: None }
}

const SWAP: [(&str, &str); 6] = [
    ("u32", "u64"),
    ("u64", "u32"),
    ("usize", "u64"),
    ("u16", "u32"),
    ("i32", "i64"),
    ("bool", "u32"),
];

/// The span of the declaration whose `fn NAME` stands at `at`, from the start of its line,
/// braces included.
fn fn_span(t: &str, at: usize) -> Option<(usize, usize)> {
    let start = t[..at].rfind('\n').map_or(0, |i| i + 1);
    let open = t[at..].find('{')?;
    let from = start + (at - start);
    let mut depth = 0i32;
    let mut in_str = false;
    for (i, c) in t[at + open..].char_indices() {
        match c {
            '"' => in_str = !in_str,
            '{' if !in_str => depth += 1,
            '}' if !in_str => {
                depth -= 1;
                if depth == 0 {
                    return Some((start, at + open + i + 1));
                }
            }
            _ => {}
        }
    }
    let _ = from;
    None
}

fn fn_names(t: &str) -> Vec<(usize, String)> {
    let mut out = vec![];
    let mut from = 0;
    while let Some(k) = t[from..].find("fn ") {
        let s = from + k + 3;
        let mut e = s;
        while e < t.len() && (is_word(t.as_bytes()[e]) || t.as_bytes()[e] == b'.') {
            e += 1;
        }
        if e > s {
            out.push((from + k, t[s..e].to_string()));
        }
        from = s;
    }
    out
}

const KINDS: [&str; 16] = [
    "const-value",
    "body-number",
    "clause-number",
    "type-swap",
    "rename-decl",
    "delete-decl",
    "move-decl",
    "add-decl",
    "policy",
    "when-flip",
    "impl-const",
    "impl-target",
    "delete-const",
    "call-hidden",
    "value-swap",
    "rename-file",
];

fn sites_of(kind: &str, c: &[(String, String)]) -> Vec<Site> {
    let mut out = vec![];
    for (unit, (_, t)) in c.iter().enumerate() {
        match kind {
            "const-value" | "body-number" | "clause-number" | "policy" | "impl-const" => {
                for (s, e, v) in numbers(t) {
                    if v > 1_000_000 {
                        continue;
                    }
                    let line = line_of(t, s);
                    let hit = match kind {
                        "const-value" => line.contains("const ") && line.contains('='),
                        "policy" => line.contains("policy("),
                        "impl-const" => line.contains("const MAX"),
                        "clause-number" => ["requires", "ensures", "invariant"].iter().any(|w| line.contains(w)),
                        _ => !line.contains("const ")
                            && !line.contains("policy(")
                            && !["requires", "ensures", "invariant"].iter().any(|w| line.contains(w)),
                    };
                    if hit {
                        if kind == "policy" && v > 1000 {
                            out.push(Site { unit, at: (s, e), to: "10".into(), shown: format!("{v} -> 10"), other: None });
                        } else {
                            out.push(bump(unit, t, s, e, v, 1));
                        }
                        if kind == "const-value" && line.contains("WIDTH") && v > 2 {
                            out.push(bump(unit, t, s, e, v, -2));
                        }
                        if kind == "impl-const" && v > 1 {
                            out.push(bump(unit, t, s, e, v, -1));
                        }
                        if kind == "clause-number" && v > 0 {
                            out.push(bump(unit, t, s, e, v, 37));
                        }
                    }
                }
            }
            "type-swap" => {
                for (a, b) in SWAP {
                    for s in words(t, a) {
                        out.push(Site { unit, at: (s, s + a.len()), to: b.into(), shown: format!("{a} -> {b}"), other: None });
                    }
                }
            }
            "when-flip" => {
                for (a, b) in [("default: false", "default: true"), ("default: true", "default: false")] {
                    for s in words(t, a) {
                        out.push(Site { unit, at: (s, s + a.len()), to: b.into(), shown: format!("{a} -> {b}"), other: None });
                    }
                }
            }
            "rename-decl" => {
                for (at, name) in fn_names(t) {
                    let plain = name.rsplit('.').next().unwrap_or(&name).to_string();
                    if plain.len() < 3 || plain == "main" {
                        continue;
                    }
                    let name_at = at + 3;
                    out.push(Site {
                        unit,
                        at: (name_at, name_at + plain.len()),
                        to: format!("{plain}_renamed"),
                        shown: format!("{plain} renamed"),
                        other: None,
                    });
                }
            }
            "delete-decl" | "move-decl" => {
                for (at, name) in fn_names(t) {
                    if let Some((s, e)) = fn_span(t, at) {
                        let other = if kind == "move-decl" { Some((unit + 1) % c.len()) } else { None };
                        out.push(Site { unit, at: (s, e), to: String::new(), shown: format!("{} {} deleted/moved", if kind == "move-decl" { "moved" } else { "deleted" }, name), other });
                    }
                }
            }
            "add-decl" => {
                // A new caller of hidden (which makes its conditions owed), and a new
                // declaration with a name the corpus already has, in this file.
                let snips: &[&str] = match unit {
                    0 => &["\npub fn clamp2(x: u32) -> u32 requires x <= 55 ensures result <= 55 {\n    if x > 55 { return 55; }\n    return x;\n}\n"],
                    1 => &["\npub const CAP: usize = 4;\n"],
                    2 => &[
                        "\npub fn call_hidden(x: u32) -> u32 requires x <= 41 ensures result <= 42 {\n    return hidden(x);\n}\n",
                        "\npub fn hide_it(x: u32) -> u32 requires x <= 41 ensures result <= 42 {\n    let f: Op = hidden;\n    return f(x);\n}\n",
                    ],
                    _ => &[],
                };
                for snip in snips {
                    out.push(Site { unit: usize::MAX, at: (usize::MAX, unit), to: (*snip).into(), shown: "added declaration".into(), other: None });
                }
            }
            "call-hidden" => {
                for s in words(t, "return apply_op(f, x);") {
                    out.push(Site { unit, at: (s, s + "return apply_op(f, x);".len()), to: "return hidden(x);".into(), shown: "use_inc calls hidden".into(), other: None });
                }
            }
            "value-swap" => {
                for s in words(t, "let f: Op = inc;") {
                    out.push(Site { unit, at: (s, s + "let f: Op = inc;".len()), to: "let f: Op = hidden;".into(), shown: "inc as value -> hidden as value".into(), other: None });
                }
            }
            "rename-file" => {
                out.push(Site { unit, at: (usize::MAX, 0), to: "implx.gab".into(), shown: "impls.gab renamed".into(), other: None });
            }
            "impl-target" => {
                for s in words(t, "implement Bound for Pair") {
                    out.push(Site { unit, at: (s, s + "implement Bound for Pair".len()), to: "implement Bound for Choice".into(), shown: "implement Bound for Pair -> Choice".into(), other: None });
                }
            }
            "delete-const" => {
                for line_start in std::iter::once(0).chain(t.match_indices('\n').map(|(i, _)| i + 1)) {
                    let line = line_of(t, line_start);
                    if line.contains("const ") && line.contains('=') && !line.contains("when ") {
                        let s = line_start;
                        let e = s + line.len();
                        out.push(Site { unit, at: (s, e), to: String::new(), shown: format!("deleted {line}"), other: None });
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Applies one change to a copy of the corpus.
fn apply(c: &[(String, String)], s: &Site) -> Vec<(String, String)> {
    let mut files = c.to_vec();
    if s.at.0 == usize::MAX && s.to.ends_with(".gab") {
        files[s.unit].0 = s.to.clone();
        return files;
    }
    if s.unit == usize::MAX {
        files[s.at.1].1.push_str(&s.to);
        return files;
    }
    let moved = files[s.unit].1[s.at.0..s.at.1].to_string();
    files[s.unit].1.replace_range(s.at.0..s.at.1, &s.to);
    if let Some(other) = s.other {
        if other != s.unit {
            files[other].1.push_str(&format!("\n{moved}\n"));
        }
    }
    files
}

/// One `vc` run over `files`, as lines: refusals, notes without the timings of this run, and
/// the summary without its seconds. The counters are the run's own.
fn vc_lines(files: &[(String, String)], reader: &Arc<Reader>) -> Vec<String> {
    use crate::vc::solve::{MOST, QUERIES};
    use std::sync::atomic::Ordering::Relaxed;
    QUERIES.store(0, Relaxed);
    MOST.store(0, Relaxed);
    let doc = Doc { text: String::new(), files: Default::default(), blocks: vec![], problems: vec![] };
    let sem = crate::sem::top::check(crate::sem::source::sources(&doc, files), reader);
    let flags = crate::vc::Flags { threads: 8, files_only: true, ..Default::default() };
    let r = crate::vc::run(&sem, &flags);
    let mut lines: Vec<String> = vec![];
    for x in &r.refusals {
        lines.push(format!("refuse {}:{} {} {}", x.file, x.line, x.name, x.text));
    }
    for n in &r.notes {
        if !n.starts_with("slow ") {
            lines.push(format!("note {n}"));
        }
    }
    let mut summary = r.summary.clone();
    if let Some(p) = summary.rfind(", ") {
        let tail = &summary[p + 2..];
        if tail.ends_with(" s") && tail[..tail.len() - 2].parse::<f32>().is_ok() {
            summary.truncate(p);
        }
    }
    lines.push(format!("summary {summary}"));
    lines.sort();
    lines.dedup();
    lines
}

/// `vc_lines`, but a program the checker panics on reads as one line, so the attack goes on:
/// the two runs then agree only if both panic alike.
fn vc_lines_safe(files: &[(String, String)], reader: &Arc<Reader>) -> Vec<String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| vc_lines(files, reader))) {
        Ok(v) => v,
        Err(e) => {
            let what = e
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| e.downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".into());
            vec![format!("panic {what}")]
        }
    }
}

fn set_plant(mode: Option<u32>) {
    prog::PLANT.store(mode.unwrap_or(0), Relaxed);
}

/// Fills the store from the unchanged corpus, then makes `n` changes and compares.
pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, n: usize) -> bool {
    let _ = d;
    // A store of this attack's own, beside nothing else.
    let dir = std::env::temp_dir().join(format!("gab-store-fuzz-{}-{seed}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::env::set_var("GAB_STORE_DIR", &dir);
    std::env::remove_var("GAB_NO_STORE");
    let plant: Option<usize> = std::env::var("GAB_PLANT_STORE").ok().and_then(|v| v.parse::<usize>().ok()).filter(|v| (1..=6).contains(v)).map(|v| v - 1);
    let plant_kind = plant.map(|i| i as u32 + 1);
    store::set_enabled(true);
    let c = corpus();
    let mut cache: BTreeMap<&'static str, Vec<Site>> = BTreeMap::new();
    for k in KINDS {
        let found = sites_of(k, &c);
        eprintln!("sites {k}: {}", found.len());
        cache.insert(k, found);
    }
    set_plant(plant_kind);
    let baseline = vc_lines_safe(&c, reader);
    eprintln!("store filled: {} lines", baseline.len());
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut order: Vec<&'static str> = KINDS.to_vec();
    for i in (1..order.len()).rev() {
        let j = rng.below(i + 1);
        order.swap(i, j);
    }
    let mut stats: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    let mut wrong = 0usize;
    let mut found_plant = false;
    // One targeted change per plant first: the change whose answer only that accessor's
    // read covers, so a plant there is found even where the random changes miss it.
    let pick = |kind: &str, f: &dyn Fn(&Site) -> bool| -> Option<(&'static str, Site)> {
        let k = KINDS.iter().find(|x| **x == kind).copied()?;
        cache.get(kind)?.iter().find(|s| f(s)).map(|s| (k, s.clone()))
    };
    let mut probes: Vec<(&'static str, Site)> = vec![];
    for p in [
        pick("clause-number", &|s: &Site| s.unit == 0 && s.shown.contains("100 ->")),
        pick("const-value", &|s: &Site| s.shown == "5 -> 3"),
        pick("impl-const", &|s: &Site| s.to == "49"),
        pick("call-hidden", &|_s: &Site| true),
        pick("value-swap", &|_s: &Site| true),
        pick("policy", &|s: &Site| s.to == "10"),
    ]
    .into_iter()
    .flatten()
    {
        probes.push(p);
    }
    let mut done = 0usize;
    let mut guard = 0usize;
    while done < n && guard < n + 64 {
        guard += 1;
        let (kind, site) = if !probes.is_empty() {
            probes.remove(0)
        } else {
            let kind: &'static str = match std::env::var("GAB_ATTACK_KIND").ok().as_deref() {
                Some(k) if KINDS.contains(&k) => KINDS.iter().find(|x| **x == k).copied().unwrap(),
                _ if done < order.len() => order[done],
                _ => KINDS[rng.below(KINDS.len())],
            };
            let sites = cache.entry(kind).or_insert_with(|| sites_of(kind, &c));
            if sites.is_empty() {
                eprintln!("no sites for {kind}");
                continue;
            }
            (kind, sites[rng.below(sites.len())].clone())
        };
        let mutated = apply(&c, &site);
        eprintln!("mutation {done} kind={kind} shown={} unit={} at={:?}", site.shown, site.unit, site.at);
        set_plant(plant_kind);
        store::set_enabled(true);
        let with = vc_lines_safe(&mutated, reader);
        set_plant(None);
        store::set_enabled(false);
        let without = vc_lines_safe(&mutated, reader);
        store::set_enabled(true);
        let st = stats.entry(kind).or_default();
        st.0 += 1;
        if without != baseline {
            st.1 += 1;
        }
        if with != without {
            wrong += 1;
            st.2 += 1;
            if plant.is_some() {
                found_plant = true;
            }
            println!(
                "WRONG HIT kind={kind} change={} unit={} site={}:{}",
                site.shown,
                site.unit,
                site.at.0,
                site.at.1
            );
            let a: BTreeSet<&String> = with.iter().collect();
            let b: BTreeSet<&String> = without.iter().collect();
            for x in a.difference(&b).take(15) {
                println!("  with store: {x}");
            }
            for x in b.difference(&a).take(15) {
                println!("  no store:   {x}");
            }
        }
        done += 1;
        if done % 25 == 0 {
            eprintln!("{done} changes, {wrong} wrong hits");
        }
    }
    set_plant(None);
    store::flush_global();
    let _ = std::fs::remove_dir_all(&dir);
    for (k, (tried, effect, bad)) in &stats {
        println!("{k}: {tried} changes, {effect} changed an answer without a store, {bad} wrong hits");
    }
    let tried: usize = stats.values().map(|s| s.0).sum();
    let effect: usize = stats.values().map(|s| s.1).sum();
    println!("store-fuzz: {tried} changes, {effect} with an effect, {wrong} wrong hits");
    match plant {
        Some(i) => {
            if found_plant {
                println!("planted error found: reads of {} were not recorded, and a change showed it", PLANT_NAMES[i]);
                true
            } else {
                println!("planted error NOT found: reads of {} were not recorded, but no change showed it", PLANT_NAMES[i]);
                false
            }
        }
        None => wrong == 0,
    }
}
