//! Size fuzz: random nested types, judged by the emitter. For each type the
//! sem layout (`Sem::layout`, the stack rule's measure) is compared with the
//! emitter's own size for the same type (`size_align` over the converted
//! program). A rule size below the emitter's is a finding: padding the
//! checker does not count is stack it did not ask for.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::sem;
use std::collections::HashMap;
use std::sync::Arc;

fn ty_text(r: &mut Rng, depth: usize, named: &[String]) -> String {
    let scalars = ["u8", "u16", "u32", "u64", "u128", "bool", "f32", "f64", "usize"];
    if depth == 0 || r.x(0.35) {
        return r.of(&scalars).to_string();
    }
    match r.to(8) {
        0 => {
            let len = match r.to(4) {
                0 => format!("{}", r.to(300)),
                1 => r.of(&["C0", "C1", "C2", "C0 * 2", "C1 + C0", "C2 << 2", "3 * C1"]).to_string(),
                2 => format!("{}", [0u64, 1, 2, 3, 5, 8, 64, 257][r.to(8)]),
                _ => format!("{}", r.to(20)),
            };
            format!("[{}]{}", len, ty_text(r, depth - 1, named))
        }
        1 => format!("optional[{}]", ty_text(r, depth - 1, named)),
        2 => format!("vec[{}, {}]", ty_text(r, depth - 1, named), r.to(17)),
        3 => format!("mask[{}]", r.to(130)),
        4 => {
            if named.is_empty() {
                ty_text(r, 0, named)
            } else {
                r.of(named).clone()
            }
        }
        5 => {
            let inner = ty_text(r, depth - 1, named);
            if inner.starts_with('&') { inner } else { format!("&{inner}") }
        }
        6 => {
            let inner = ty_text(r, depth - 1, named);
            if inner.starts_with('&') { inner } else { format!("&mut {inner}") }
        }
        _ => format!("G9[{}, {}]", ty_text(r, depth - 1, named), r.to(40)),
    }
}

fn gen_chunk(seed: u64, chunk: usize, per: usize) -> (String, Vec<String>) {
    let mut r = Rng(seed.wrapping_add((chunk as u64).wrapping_mul(0x85EB_CA6B_9E37_79B9)));
    let mut named: Vec<String> = vec!["G9[u8, 3]".to_string(), "G9[u64, 5]".to_string()];
    let mut out = String::from("pub const C0: usize = 3;\npub const C1: usize = 17;\npub const C2: usize = C0 * 5;\npub record G9[T: number, N: usize] { xs: [N]T; }\n");
    for k in 0..3 {
        let fields: Vec<String> = (0..r.to(4) + 1).map(|j| format!("f{j}: {}", ty_text(&mut r, 1, &named))).collect();
        out.push_str(&format!("pub record R{k} {{ {}; }}\n", fields.join("; ")));
        named.push(format!("R{k}"));
    }
    for k in 0..2 {
        let cases: Vec<String> = (0..r.to(3) + 1)
            .map(|j| {
                if r.x(0.4) {
                    format!("c{j}")
                } else {
                    format!("c{j}({})", ty_text(&mut r, 1, &named))
                }
            })
            .collect();
        out.push_str(&format!("pub union U{k} {{ {}; }}\n", cases.join("; ")));
        named.push(format!("U{k}"));
    }
    let mut types = vec![];
    for i in 0..per {
        let t = ty_text(&mut r, 3, &named);
        out.push_str(&format!("pub fn probe{i}(x: {t}) -> u8 {{ return 0; }}\n"));
        types.push(t);
    }
    (out, types)
}

fn judge(d: &Doc, reader: &Arc<Reader>, jobs: Vec<(usize, String, Vec<String>)>) -> Vec<(usize, Vec<(String, Option<u64>, Option<u64>)>, usize)> {
    let _ = d;
    let _ = reader;
    jobs.into_iter()
        .map(|(chunk, text, types)| {
            let name = format!("sizefuzz{chunk}.gab");
            let files = vec![(name.clone(), text.clone())];
            let mut findings = vec![];
            let mut compared = 0usize;
            let mut s = sem::top::check(sem::source::sources(d, &files), reader);
            if s.refusals().iter().any(|r| r.file == name.as_str()) {
                return (chunk, findings, compared);
            }
            // sem sizes by probe name
            let mut sem_sizes: HashMap<String, Option<u64>> = HashMap::new();
            {
                let m = s.module_named(&format!("sizefuzz{chunk}"));
                if let Some(m) = m {
                    for i in 0..types.len() {
                        let Some(di) = s.m(m).d.get(&crate::base::name::name(&format!("probe{i}"))) else { continue };
                        let sig = s.signature(*di);
                        let t = &sig.params[0].1;
                        let v = s.layout(t, m, &crate::sem::ty::Bound::new()).map(|(sz, _)| sz);
                        sem_sizes.insert(format!("probe{i}"), v);
                    }
                }
            }
            let mut s2 = s.clone();
            let prog = crate::vc::convert::program(&mut s2);
            let cli = crate::emit::driver::Cli { simulated_machine: false,
                files: vec![name.clone()],
                target: crate::emit::cx::Target::X86,
                out: None,
                check: false,
                unchecked: true,
                refused_too: true,
                gpu: false,
                opt: false,
                sanitize: None,
                after: vec![],
            };
            let (cx, _notes) = crate::emit::driver::build_for_fuzz(s, prog, &cli);
            for info in &cx.fns {
                let dname = cx.p.d(info.decl).name.to_string();
                if !dname.starts_with("probe") {
                    continue;
                }
                let Some((_, ty)) = info.params.first() else { continue };
                let emit_size = crate::emit::types::size_align(&cx.p, ty, 0).map(|(sz, _)| sz);
                let sem_size = sem_sizes.get(&dname).copied().flatten();
                match (sem_size, emit_size) {
                    (Some(a), Some(b)) => {
                        compared += 1;
                        if a < b {
                            findings.push((dname, Some(a), Some(b)));
                        }
                    }
                    _ => {}
                }
            }
            (chunk, findings, compared)
        })
        .collect()
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let per = 100usize;
    let chunks: Vec<(usize, String, Vec<String>)> = (0..count.div_ceil(per)).map(|c| {
        let (text, types) = gen_chunk(seed, c, per);
        (c, text, types)
    }).collect();
    let type_texts: HashMap<usize, Vec<String>> = chunks.iter().map(|(c, _, t)| (*c, t.clone())).collect();
    let jobs: Vec<Vec<(usize, String, Vec<String>)>> = chunks.chunks(25).map(|c| c.to_vec()).collect();
    let results = work::each_of(8, jobs, |job| judge(d, reader, job));
    let mut total = 0usize;
    let mut compared = 0usize;
    let mut found: Vec<(usize, String, String, u64, u64)> = vec![];
    for part in &results {
        for (chunk, finds, cmp) in part {
            compared += cmp;
            total += type_texts[chunk].len();
            for (probe, a, b) in finds {
                let idx: usize = probe.trim_start_matches("probe").parse().unwrap_or(0);
                found.push((*chunk, probe.clone(), type_texts[chunk].get(idx).cloned().unwrap_or_default(), a.unwrap_or(0), b.unwrap_or(0)));
            }
        }
    }
    println!("size-fuzz SEED {seed} N {count}: {total} types, {compared} compared, {} findings (rule size below emitted)", found.len());
    for (chunk, probe, ty, a, b) in found.iter().take(8) {
        println!("--- finding chunk {chunk} {probe}: {ty} rule {a} < emitted {b}");
    }
    found.is_empty()
}
