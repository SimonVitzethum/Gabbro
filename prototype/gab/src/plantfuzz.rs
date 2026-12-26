//! Planted errors in every kind of place: one known error per pass and sub-rule, once in a program module, in
//! `std.*`, in `std.linux.*`, in a language module (`gabbro.*`, the declared operations of sections 14 and 19
//! with a body), and once in each structural place (a generic function with and without an instance, a private
//! function with and without a caller, a function literal, a record default, a method of an implementation, an
//! `on` handler). The planted files are written to `prototype/plant/`, checked with every pass in one run,
//! and for each probe the refusals at its lines are printed: the expected pass and code, or `UNNOTICED`.
//! A probe whose error by its nature is no error in a place (a bodyless signature in a language module, a board
//! fact in a program-level check) is marked `n/a` with its reason and does not count.
use crate::base::doc::Doc;
use crate::base::tree::Reader;
use crate::check::{self, File, Request};
use crate::pass::Report;
use std::collections::BTreeMap;
use std::sync::Arc;

/// One planted error: its place in the file (lines, from 1), what should refuse it, and the names that mark it.
struct Probe {
    id: String,
    /// The pass and code that should refuse it; `None` where it is no error in this place.
    want: Option<(&'static str, &'static str)>,
    /// Why it is no error there, with `want`.
    why: &'static str,
    from: usize,
    to: usize,
    /// A name of the probe, as it stands in refusal texts.
    mark: String,
}

struct Built {
    file: String,
    text: String,
    probes: Vec<Probe>,
}

impl Built {
    fn add(&mut self, id: &str, want: Option<(&'static str, &'static str)>, why: &'static str, mark: &str, text: &str) {
        let from = self.text.matches('\n').count() + 1;
        self.text.push_str(text);
        if !self.text.ends_with('\n') {
            self.text.push('\n');
        }
        let to = self.text.matches('\n').count();
        self.probes.push(Probe { id: id.to_string(), want, why, from, to, mark: mark.to_string() });
    }
}

/// The errors planted in a module place. `tag` stands in every name, so they stand once in the module.
fn module_place(place: &str, head: &str, tag: &str) -> Built {
    let m = format!("zz{tag}_");
    let big = format!("Zz{}", tag.to_uppercase());
    let mut b = Built { file: format!("plant_{place}.gab"), text: head.to_string(), probes: vec![] };
    let gabbro = place == "gabbro";
    let std = place == "std" || place == "stdlinux";
    // sem: names, types, mutability, stated uses.
    b.add("sem-type", Some(("sem", "type-mismatch")), "", "x", &format!("pub fn {m}semtype(x: u32) -> u32 {{ return true; }}\n"));
    b.add("sem-immut", Some(("sem", "assign-immutable")), "", "x", &format!("pub fn {m}semimmut(x: u32) -> u32 {{ let y: u32 = 1; y = 2; return y; }}\n"));
    b.add("sem-contract", Some(("sem", "contract-missing")), "", &format!("{m}semcontract"), &format!(
        "static {m}cnt: atomic[u32] = atomic.new(0);\npub fn {m}semcontract() -> u32 {{ return {m}cnt.load(.acquire); }}\n"));
    b.add("sem-cycle", Some(("sem", "declaration-cycle")), "", &format!("{big}LOOP"), &format!(
        "pub const {big}LOOP: u32 = {big}LOOP;\npub record {big}Node {{ next: {big}Node; }}\n"));
    b.add("sem-unshared", Some(("sem", "unshared-static")), "", &format!("{m}plain"), &format!(
        "static {m}plain: u32 = 3;\n"));
    // bor and sig: borrows over the body, and in results.
    b.add("bor", Some(("bor", "borrow-conflict")), "", &format!("{m}bor"), &format!(
        "fn {m}two(a: &mut u32, b: &mut u32) {{ *a = 1; *b = 2; }}\npub fn {m}bor(p: &mut [4]u32) {{ {m}two(&mut p[0], &mut p[0]); }}\n"));
    b.add("sig", Some(("sig", "borrow-escapes")), "", &format!("{m}sig"), &format!(
        "pub fn {m}sig(a: &mut u32, b: &mut u32) -> &mut u32 {{ return a; }}\n"));
    b.add("bor-source", Some(("bor", "source-missing")), "", &format!("{m}src"), &format!(
        "pub fn {m}src(a: &u32, b: &u32) -> &u32 {{ return a; }}\n"));
    // rules, by sub-rule: body, flow (written parts), decl, duty, timing, device, hardware, lanes, caps by kernel-form.
    b.add("rules-timing", Some(("rules", "secret-timing")), "", &format!("{m}timing"), &format!(
        "pub fn {m}timing(x: secret[bool]) -> u32 {{ if x {{ return 1; }} return 0; }}\n"));
    b.add("rules-rwb", Some(("rules", "read-before-write")), "", &format!("{m}rwb"), &format!(
        "pub fn {m}rwb() -> u32 {{ let x: u32; return x; }}\n"));
    b.add("rules-decl", if gabbro { None } else { Some(("rules", "syntax-error")) },
        "a bodyless signature is the text of a language module", &format!("{m}decl"), &format!(
        "pub fn {m}decl(x: u32) -> u32;\n"));
    b.add("rules-declunused", if gabbro { None } else { Some(("rules", "value-unused")) },
        "the declares of a language module are its interface", &format!("zz{tag}unusedparty"), &format!(
        "declare zz{tag}unusedparty: party(level: .public);\n"));
    b.add("rules-duty", if gabbro { None } else { Some(("rules", "answer-stale")) },
        "duty orders the questions of a program module", &format!("{m}duty"), &format!(
        "declare zz{tag}peer: party;\ndeclare zz{tag}depth: question[unit, u32] to zz{tag}peer;\n\
         pub fn {m}duty(until: deadline) -> bool else Timeout {{\n    let first = zz{tag}depth.ask();\n    \
         let old_value = first.wait(until: until)?;\n    let second = zz{tag}depth.ask();\n    \
         let new_value = second.wait(until)?;\n    if old_value > 5 {{ return true; }}\n    return new_value > 5;\n}}\n"));
    b.add("rules-device", Some(("rules", "order-missing")), "", &format!("{m}device"), &format!(
        "layout {big}Engine {{\n    work: register[device_address[zz{tag}board.engine, .shared, 8], .write] at 0x00;\n    \
         speed: register[u32, .write] at 0x08;\n}}\nlayout {big}Work {{ input: u32 at 0; output: u32 at 4; }}\n\
         interface {big}Board {{ declare engine: device[{big}Engine]; }}\ndeclare zz{tag}board: platform[{big}Board];\n\
         pub fn {m}device(w: &mut lent[{big}Work, zz{tag}board.engine, .shared]) {{ w.input = 7; zz{tag}board.engine.speed.write(2); }}\n"));
    b.add("rules-hardware", if gabbro { None } else { Some(("rules", "platform-fact-outside")) },
        "hardware reads the declares of a program module against its description", &format!("zz{tag}stray"), &format!(
        "declare zz{tag}stray: interrupt(number: 7);\n"));
    b.add("rules-lanes", Some(("rules", "barrier-divergent")), "", &format!("{m}lanes"), &format!(
        "pub fn {m}lanes(xs: &mut []u32) on grid(xs.len) {{ if lane.index == 0 {{ group.barrier(); }} }}\n"));
    // steps: costs, hold, bounds.
    b.add("cost", Some(("cost", "costs-too-low")), "", &format!("{m}cost"), &format!(
        "pub fn {m}cost() -> u64 costs 16 {{ let mut s: u64 = 0; for _ in 0 ..< 1000 {{ s += 1; }} return s; }}\n"));
    b.add("hold", Some(("hold", "hold-too-long")), "", &format!("{m}hold"), &format!(
        "static {m}sum: locked[u64, .thread] = locked.new(0);\npub fn {m}hold() uses lock {m}sum {{\n    \
         with s = {m}sum.lock() {{ for _ in 0 ..< 1_000_000 {{ *s +%= 1; }} }}\n}}\n"));
    b.add("bnd", Some(("bnd", "time-unproven")), "", &format!("{m}bnd"), &format!(
        "declare zz{tag}tick: interrupt(number: 7);\nfn {m}bnd() on interrupt(line: zz{tag}tick, priority: 1) {{ loop {{ }} }}\n"));
    // hand: handing over with an atomic.
    b.add("hand", Some(("hand", "handover-conflict")), "", &format!("{big}Slot"), &format!(
        "const {big}EMPTY: u32 = 0;\nrecord {big}Slot {{\n    cell: [1]u64;\n    state: atomic[u32];\n    \
         invariant given(cell[0 ..< select(state == {big}EMPTY, 1, 0)], state);\n}}\n\
         fn {big}Slot.bad(self: &Self) {{ self.state.store({big}EMPTY, .release); }}\n"));
    // vc: clauses and conditions of the body.
    b.add("vc-overflow", Some(("vc", "overflow-possible")), "", &format!("{m}vcovf"), &format!(
        "pub fn {m}vcovf(x: u32) -> u32 {{ return x + 1; }}\n"));
    b.add("vc-index", Some(("vc", "index-unproven")), "", &format!("{m}vcidx"), &format!(
        "pub fn {m}vcidx(xs: &[]u32) -> u32 {{ return xs[0]; }}\n"));
    b.add("vc-div", Some(("vc", "division-by-zero")), "", &format!("{m}vcdiv"), &format!(
        "pub fn {m}vcdiv(x: u32, y: u32) -> u32 {{ return x / y; }}\n"));
    // auth, closed, sat: the lines between language and library.
    b.add("auth-kind", if gabbro { Some(("auth", "kind-missing")) } else { None },
        "auth states the rights of the operations of the language", &format!("{big}Kind"), &format!(
        "@opaque pub record {big}Kind;\n"));
    b.add("closed-guard", if gabbro { None } else if std { Some(("closed", "name-unknown")) } else { Some(("rules", "attribute-impossible")) },
        "@guard is a right of the library itself", &format!("{m}guard"), &format!(
        "@guard pub fn {m}guard(x: &u32) -> &u32 from x {{ return x; }}\n"));
    b.add("sat", if gabbro { Some(("sat", "clause-unmet")) } else { Some(("rules", "syntax-error")) },
        "a signature with a body is proved by vc, a bodyless one in a program by rules", &format!("{m}sat"), &format!(
        "pub fn {m}sat(x: u32) -> u32 ensures result == x && result != x;\n"));
    b
}

/// The structural places, in one program module.
fn structural() -> Built {
    let mut b = Built { file: "plant_struct.gab".to_string(), text: String::new(), probes: vec![] };
    b.add("generic-noinst-sem", Some(("sem", "type-mismatch")), "", "zztgena", "fn zztgena[T: type](x: T) -> u32 { return true; }\n");
    b.add("generic-noinst-vc", Some(("vc", "overflow-possible")), "", "zztgenv", "pub fn zztgenv[T: integer](x: T) -> u32 { return (x + 1) as u32; }\n");
    b.add("generic-inst-vc", Some(("vc", "requires-unproven")), "", "zztgeni", "fn zztgeni[T: integer](x: T) -> u32 { return (x + 1) as u32; }\npub fn zztgeniw(x: u32) -> u32 { return zztgeni(x); }\n");
    b.add("private-caller-vc", Some(("vc", "requires-unproven")), "", "zztprivc", "fn zztprivc(x: u32) -> u32 { return x + 1; }\npub fn zztprivcw(x: u32) -> u32 { return zztprivc(x); }\n");
    b.add("private-nocaller", Some(("vc-note", "unused")), "", "zztprivn", "fn zztprivn(x: u32) -> u32 { return x + 1; }\n");
    b.add("literal-vc", Some(("vc", "requires-unproven")), "", "literal_", "type ZztCap = fn(a: u32) -> u32;\nfn zztapply[F: ZztCap](f: F, x: u32) -> u32 { return f(x); }\npub fn zztlitw(x: u32) -> u32 { return zztapply(|a| a + 1, x); }\n");
    b.add("default-sem", Some(("sem", "type-mismatch")), "", "ZztDef", "pub record ZztDef { x: u32 = true; }\npub fn zztdefw() -> ZztDef { return ZztDef(); }\n");
    b.add("impl-sem", Some(("sem", "type-mismatch")), "", "zztimpl", "interface ZztMeas { fn meas(self: &Self) -> u32; }\npub record ZztBox { x: u32; }\nimplement ZztMeas for ZztBox { fn meas(self: &ZztBox) -> u32 { return true; } }\npub fn zztimplw(b: &ZztBox) -> u32 { return b.meas(); }\n");
    b.add("on-vc", Some(("vc", "assert-unproven")), "", "zzton", "fn zzton() on test { assert 1 > 2; }\n");
    b
}

fn seen_at(reports: &[Report], b: &Built, p: &Probe) -> Vec<String> {
    let mut seen = vec![];
    for r in reports {
        for f in &r.refusals {
            if f.file.to_string() == b.file && ((p.from..=p.to).contains(&f.line) || f.text.contains(&p.mark)) {
                seen.push(format!("{}/{}", r.pass, f.name));
            }
        }
        if p.want == Some(("vc-note", "unused")) {
            for n in &r.notes {
                if n.contains("unused") && n.contains(&p.mark) {
                    seen.push(format!("vc-note/unused: {n}"));
                }
            }
        }
    }
    seen
}

pub fn run(d: &Doc, reader: &Arc<Reader>) -> bool {
    let built: Vec<Built> = vec![
        module_place("prog", "", "p"),
        module_place("std", "// std/plantstd.gab\n", "s"),
        module_place("stdlinux", "// std/linux/plantlinux.gab\n", "l"),
        module_place("gabbro", "// gabbro/plantgabbro.gab\n", "g"),
        structural(),
    ];
    std::fs::create_dir_all("prototype/plant").expect("the folder of the planted files");
    let mut files: Vec<File> = vec![];
    for b in &built {
        std::fs::write(format!("prototype/plant/{}", b.file), &b.text).expect("a planted file");
        files.push((b.file.clone(), b.text.clone()));
    }
    let q = Request { files, passes: vec![], vc: crate::vc::Flags { files_only: true, ..crate::vc::Flags::default() } };
    let reports = check::run(d, reader, &q);
    let mut unnoticed = 0;
    let mut na = 0;
    let mut total = 0;
    let mut by_pass: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for b in &built {
        let place = b.file.trim_start_matches("plant_").trim_end_matches(".gab");
        for p in &b.probes {
            total += 1;
            let seen = seen_at(&reports, b, p);
            match p.want {
                None => {
                    na += 1;
                    println!("plant {place} {:<18} n/a ({}){}", p.id, p.why, if seen.is_empty() { String::new() } else { format!("; seen {}", seen.join(", ")) });
                }
                Some((pass, code)) => {
                    let hit = seen.iter().any(|s| s.starts_with(&format!("{pass}/{code}")));
                    let slot = by_pass.entry(pass.to_string()).or_default();
                    slot.1 += 1;
                    if hit {
                        slot.0 += 1;
                        println!("plant {place} {:<18} {pass}/{code} seen", p.id);
                    } else {
                        unnoticed += 1;
                        println!("plant {place} {:<18} {pass}/{code} UNNOTICED{}", p.id, if seen.is_empty() { String::new() } else { format!("; seen {}", seen.join(", ")) });
                    }
                }
            }
        }
    }
    for (pass, (hit, all)) in &by_pass {
        println!("plant-fuzz {pass}: {hit} of {all} planted errors seen");
    }
    println!("plant-fuzz: {} probes, {} not applicable, {} unnoticed", total, na, unnoticed);
    unnoticed == 0
}
