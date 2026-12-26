//! Stack-graph fuzz: random components of 5 to 60 mutually recursive
//! functions over one measure each, with multiplicities (the limit of the
//! measure plus one, `rounds`) and frames of written sizes. Each component
//! is Gabbro text for `sem` and `rules`; an entry with `stack: 1` draws the
//! refusal that names the need the checker computed for the component.
//! Against that number stands a randomised search over the graph as
//! generated — walks whose activations of a function never exceed its
//! rounds, scored by the written frame of each activation — sharing no
//! code with the checker. A search way over the reported number is a
//! finding: a number of the stack rule is an upper bound or a refusal,
//! never less than a way. The components whose states pass the cap in
//! `limits` take the fallback bound there; this fuzzer exists for exactly
//! that bound. `hosted` shapes (one common limit, a branching body that
//! runs) feed `stack-truth`, where the machine stack is measured.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::rules;
use crate::sem;
use std::sync::Arc;

pub struct Graph {
    text: String,
    frame: Vec<u64>,
    rounds: Vec<u64>,
    edges: Vec<Vec<usize>>,
}

fn pick(r: &mut Rng, v: &[u64]) -> u64 {
    v[r.to(v.len())]
}

/// One random component. `hosted` keeps the sizes a real run can carry and
/// one limit for the circle (a call must meet the callee's `requires`), and
/// branches between two callees so a run follows one way; the plain shape
/// varies the limit per function, which only `sem` and `rules` read.
pub(crate) fn gen(i: usize, seed: u64, hosted: bool) -> Graph {
    let mut r = Rng(seed.wrapping_add((i as u64).wrapping_mul(0x85EB_CA6B)));
    let s = i.to_string();
    let n = if hosted { 5 + r.to(6) } else { 5 + r.to(56) };
    let common = (2 + r.to(5)) as u64;
    let lim: Vec<u64> = (0..n)
        .map(|_| {
            if hosted {
                common
            } else if r.x(0.08) {
                (60 + r.to(200)) as u64
            } else {
                (1 + r.to(24)) as u64
            }
        })
        .collect();
    let frame: Vec<u64> = (0..n)
        .map(|_| pick(&mut r, if hosted { &[400, 1500, 3000] } else { &[128, 512, 1024, 3000, 6000] }))
        .collect();
    // A backbone cycle in a random order carries a strict step (the measure
    // less one) on every way round; a further call may keep the measure
    // only down the order, so no round of kept calls closes either.
    let mut order: Vec<usize> = (0..n).collect();
    for k in (1..n).rev() {
        let j = r.to(k + 1);
        order.swap(k, j);
    }
    let rank: Vec<usize> = {
        let mut v = vec![0; n];
        for (at, &f) in order.iter().enumerate() {
            v[f] = at;
        }
        v
    };
    let mut edges: Vec<Vec<usize>> = vec![vec![]; n];
    let mut strict: Vec<Vec<bool>> = vec![vec![]; n];
    let mut add = |edges: &mut Vec<Vec<usize>>, strict: &mut Vec<Vec<bool>>, v: usize, u: usize, st: bool| {
        if u != v && !edges[v].contains(&u) {
            edges[v].push(u);
            strict[v].push(st);
        }
    };
    for k in 0..n {
        add(&mut edges, &mut strict, order[k], order[(k + 1) % n], true);
    }
    for v in 0..n {
        for _ in 0..r.to(4) {
            let u = r.to(n);
            let st = !(rank[u] < rank[v] && r.x(0.5));
            add(&mut edges, &mut strict, v, u, st);
        }
    }
    let dom = format!("declare dom{s}: domain(level: .public, memory: 16 << 20);\n");
    let mut text = dom;
    for v in 0..n {
        let call = |u: usize, st: bool| {
            if st {
                format!("f{u}{s}(n - 1)")
            } else {
                format!("f{u}{s}(n)")
            }
        };
        let body = if hosted {
            let a = edges[v][0];
            let b = *edges[v].get(1).unwrap_or(&a);
            let sa = strict[v][0];
            let sb = strict[v].get(1).copied().unwrap_or(sa);
            format!(
                "if n % 2 == 0 {{ return {} +% xs{v}[1] as u32; }} return {} +% xs{v}[1] as u32;",
                call(a, sa),
                call(b, sb)
            )
        } else {
            let calls: Vec<String> = edges[v].iter().zip(&strict[v]).map(|(&u, &st)| call(u, st)).collect();
            format!("return {} +% xs{v}[1] as u32;", calls.join(" +% "))
        };
        text += &format!(
            "fn f{v}{s}(n: u32) -> u32 requires n <= {lim:} decreases n {{ let xs{v}: [{k}]u8 = [1; {k}]; if n == 0 {{ return xs{v}[0] as u32; }} {body} }}\n",
            lim = lim[v],
            k = frame[v],
        );
    }
    text += &if hosted {
        format!("fn main() -> u8 on start(domain: dom{s}) {{ return (f0{s}({}) % 251) as u8; }}\n", lim[0])
    } else {
        format!("fn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: 1) {{ return f0{s}({}); }}\n", lim[0])
    };
    Graph {
        text,
        frame,
        rounds: lim.iter().map(|l| l + 1).collect(),
        edges,
    }
}

/// A hosted text for `stack-truth`: the same component, runnable.
pub(crate) fn hosted_text(i: usize, seed: u64) -> String {
    gen(i, seed, true).text
}

/// The longest way the randomised search finds from function 0: walks that
/// stand a function at most its rounds times, scored by written frames.
/// A restart walks greedily toward large frames and stops where it wills.
fn longest(g: &Graph) -> u64 {
    let n = g.frame.len();
    let mut best = 0u64;
    let mut r = Rng(0x5EED);
    for _ in 0..400 {
        let mut used = vec![0u64; n];
        let mut at = 0usize;
        let mut score = 0u64;
        loop {
            if used[at] >= g.rounds[at] {
                break;
            }
            used[at] += 1;
            score += g.frame[at];
            best = best.max(score);
            let next: Vec<usize> = g.edges[at].iter().copied().filter(|&u| used[u] < g.rounds[u]).collect();
            if next.is_empty() || r.x(0.35) {
                break;
            }
            // Greedy with noise: the largest frame wins unless outdrawn.
            at = next
                .into_iter()
                .max_by_key(|&u| g.frame[u].saturating_mul(1 + r.to(4) as u64))
                .unwrap_or(at);
        }
    }
    // One deterministic pass: always the largest frame reachable.
    let mut used = vec![0u64; n];
    let mut at = 0usize;
    loop {
        if used[at] >= g.rounds[at] {
            break;
        }
        used[at] += 1;
        best = best.max(used.iter().zip(&g.frame).map(|(u, f)| u * f).sum());
        let Some(&nx) = g.edges[at].iter().filter(|&&u| used[u] < g.rounds[u]).max_by_key(|&&u| g.frame[u]) else { break };
        at = nx;
    }
    best
}

fn file_of(i: usize) -> String {
    format!("gf{i}.gab")
}

/// Sem and rules over a chunk of components. Per program: the need the
/// stack rule reported (`may need N bytes`), or why none stands.
fn judged(d: &Doc, reader: &Arc<Reader>, gs: &[Graph], base: usize) -> Vec<Option<u64>> {
    let files: Vec<(String, String)> = gs.iter().enumerate().map(|(k, g)| (file_of(base + k), g.text.clone())).collect();
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut out: Vec<Option<u64>> = vec![None; gs.len()];
    let mut other: Vec<Option<String>> = vec![None; gs.len()];
    let mut take = |line: usize, file: &str, text: &str, out: &mut Vec<Option<u64>>, other: &mut Vec<Option<String>>| {
        let _ = line;
        let Some(k) = file.strip_prefix("gf").and_then(|t| t.strip_suffix(".gab")).and_then(|t| t.parse::<usize>().ok()) else { return };
        if k < base || k >= base + gs.len() {
            return;
        }
        let at = k - base;
        let need = text
            .split("may need ")
            .nth(1)
            .and_then(|t| t.split_whitespace().next())
            .and_then(|t| t.parse::<u64>().ok());
        if need.is_some() {
            out[at] = need;
        } else if other[at].is_none() {
            other[at] = Some(text.to_string());
        }
    };
    for r in s.refusals() {
        take(r.line, r.file, &r.text, &mut out, &mut other);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        take(r.line, r.file, &r.text, &mut out, &mut other);
    }
    eprintln!("stackgraph-fuzz: chunk at {base} judged");
    out
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize, from: usize) -> bool {
    let gs: Vec<Graph> = (from..from + count).map(|i| gen(i, seed, false)).collect();
    let chunk = 25;
    let jobs: Vec<(usize, Vec<Graph>)> = gs
        .chunks(chunk)
        .enumerate()
        .map(|(c, ch)| (from + c * chunk, ch.iter().map(|g| Graph { text: g.text.clone(), frame: g.frame.clone(), rounds: g.rounds.clone(), edges: g.edges.clone() }).collect()))
        .collect();
    let verdicts = work::each_of(8, jobs, |(base, job)| judged(d, reader, &job, base));
    let needs: Vec<Option<u64>> = verdicts.into_iter().flatten().collect();
    let (mut judged_n, mut findings, mut unjudged) = (0usize, 0usize, 0usize);
    for (k, g) in gs.iter().enumerate() {
        let Some(need) = needs.get(k).copied().flatten() else {
            unjudged += 1;
            if std::env::var("STACKGRAPH_SHOW").is_ok() && unjudged <= 5 {
                println!("--- unjudged program {}: no need reported", from + k);
                print!("{}", g.text);
            }
            continue;
        };
        judged_n += 1;
        let way = longest(g);
        if way > need {
            findings += 1;
            if findings <= 8 {
                println!("--- finding in program {}: a way of {way} bytes stands over the reported need {need}", from + k);
                print!("{}", g.text);
            }
        }
    }
    println!(
        "stackgraph-fuzz SEED {seed} FROM {from} N {count}: {judged_n} judged, {unjudged} unjudged, {findings} findings"
    );
    findings == 0
}
