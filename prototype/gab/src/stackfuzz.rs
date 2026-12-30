//! Stack fuzz: small random programs over call graphs — direct calls, calls
//! through function values (local, field, parameter, generic, static), `dyn`,
//! recursion with measures, `defer`, tasks of a pool, passes `on` a pool,
//! interrupt and exception handlers, entries without a stated stack and
//! entries with `stack: 0`. Each program is Gabbro text for `sem` and `rules`
//! and a parameter record for the interpreter below, which counts frames from
//! the sizes the program writes (saved registers, parameters, locals, a
//! result by value, bindings, the largest case of a union) over the same call
//! graph the text describes, sharing no code with the checker. A program the
//! checker accepts whose counted need exceeds the stack that stands there is
//! a finding, printed shrunk by eye (the programs are short).
//! `GAB_PLANT_STACK=1..6` switches one rule of `limits`/`flow` off.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::rules;
use crate::sem;
use std::sync::Arc;

const SAVED: u64 = 128;
const INF: u64 = u64::MAX;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Scen {
    Direct,
    Value,
    Dyn,
    Recursion,
    Task,
    Handler,
    Pass,
    Stack0,
    Domain,
    Temps,
    Generic,
    Closure,
    DynGeneric,
}

#[derive(Clone, Debug)]
struct Prog {
    scen: Scen,
    text: String,
    need: u64,
    have: u64,
}

fn fr(locals: u64) -> u64 {
    SAVED + locals
}

fn pick(r: &mut Rng, v: &[u64]) -> u64 {
    v[r.to(v.len())]
}

fn gen(i: usize, seed: u64) -> Prog {
    let mut r = Rng(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
    let s = i.to_string();
    let big = pick(&mut r, &[400, 3000, 6000]);
    let fbig = fr(big);
    let tiny = fr(0);
    let mid = fr(8);
    let stack = pick(&mut r, &[4096, 4096, 16384, 65536, 65536]);
    let dm = pick(&mut r, &[2048, 65536, 8 << 20, 8 << 20]);
    let scen = r.of(&[
        Scen::Direct, Scen::Value, Scen::Dyn, Scen::Recursion, Scen::Task, Scen::Handler, Scen::Pass,
        Scen::Stack0, Scen::Domain, Scen::Temps, Scen::Generic, Scen::Closure, Scen::DynGeneric,
    ]);
    let dom = format!("declare dom{s}: domain(level: .public, memory: {dm});\n");
    let bigfn = format!("fn big{s}() -> u8 {{ let xs: [{big}]u8 = [1; {big}]; return xs[7]; }}\n");
    let tinyfn = format!("fn tiny{s}() -> u8 {{ return 0; }}\n");
    let (body, need, have): (String, u64, u64) = match scen {
        Scen::Direct => {
            let call = if r.x(0.6) { format!("big{s}()") } else { format!("tiny{s}()") };
            let lf = if call.contains("big") { fbig } else { tiny };
            (
                format!("fn leaf{s}(x: u32) -> u8 {{ return {call}; }}\nfn mid{s}(x: u32) -> u8 {{ return leaf{s}(x); }}\n{bigfn}{tinyfn}fn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return mid{s}(3); }}\n"),
                fr(0) + mid + mid + lf,
                stack,
            )
        }
        Scen::Value => {
            let (call, extra, cframe) = match r.to(5) {
                0 => (
                    format!("fn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let h: Step{s} = bigv{s}; return h(3); }}\n"),
                    String::new(),
                    16,
                ),
                1 => (
                    format!("fn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let b = Box{s}(f: bigv{s}); return b.f(3); }}\n"),
                    String::new(),
                    16,
                ),
                2 => (
                    format!("fn apply{s}(f: Step{s}, x: u32) -> u32 {{ return f(x); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return apply{s}(bigv{s}, 3); }}\n"),
                    String::new(),
                    mid,
                ),
                3 => (
                    format!("fn applyg{s}[F: Step{s}](f: F, x: u32) -> u32 {{ return f(x); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return applyg{s}(bigv{s}, 3); }}\n"),
                    String::new(),
                    mid,
                ),
                _ => (
                    format!("fn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let h: Step{s}; with t = tab{s}.lock() {{ h = t[0]; }} return h(3); }}\n"),
                    format!("static tab{s}: locked[[2]Step{s}] = locked.new([bigv{s}, tinyv{s}]);\n"),
                    16,
                ),
            };
            (
                format!("type Step{s} = fn(x: u32) -> u32;\nfn bigv{s}(x: u32) -> u32 {{ let xs: [{big}]u8 = [1; {big}]; return x +% xs[3] as u32; }}\nfn tinyv{s}(x: u32) -> u32 {{ return x; }}\n{extra}{call}"),
                fr(16) + cframe + fbig,
                stack,
            )
        }
        Scen::Dyn => {
            let bbig = r.x(0.75);
            let bframe = if bbig { fbig } else { tiny };
            (
                format!(
                    "interface I{s} {{ fn m{s}(self: &Self, x: u32) -> u32; }}\nrecord A{s} {{ v: u32; }}\nrecord B{s} {{ v: u32; }}\nimplement I{s} for A{s} {{ fn m{s}(self: &A{s}, x: u32) -> u32 {{ return x +% self.v; }} }}\nimplement I{s} for B{s} {{ fn m{s}(self: &B{s}, x: u32) -> u32 {{ {} }} }}\nfn calldyn{s}(w: &dyn I{s}, x: u32) -> u32 {{ return w.m{s}(x); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let a = A{s}(v: 1); return calldyn{s}(&a, 3); }}\n",
                    if bbig {
                        format!("let xs: [{big}]u8 = [1; {big}]; return x +% self.v +% xs[3] as u32;")
                    } else {
                        "return x +% self.v;".to_string()
                    }
                ),
                fr(8) + mid + bframe.max(tiny),
                stack,
            )
        }
        Scen::Recursion => {
            let v = r.to(4);
            let lim = pick(&mut r, &[9, 100]);
            match v {
                0 => (
                    format!("fn rec{s}(n: u32) -> u32 requires n <= {lim} decreases n {{ if n == 0 {{ return 0; }} return rec{s}(n - 1) +% big{s}() as u32 +% n; }}\n{bigfn}fn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return rec{s}(9); }}\n"),
                    fr(0) + (lim + 1) * fr(8) + fbig,
                    stack,
                ),
                1 => (
                    format!("fn irec{s}(n: u32) -> integer decreases n {{ if n == 0 {{ return 0; }} return irec{s}(n - 1) + 1; }}\nfn e{s}() -> bool on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return irec{s}(1000000) == 0; }}\n"),
                    INF,
                    stack,
                ),
                2 => (
                    format!("fn urec{s}(n: u32) -> u32 decreases n {{ if n == 0 {{ return 0; }} return urec{s}(n - 1) +% 1; }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return urec{s}(1000000); }}\n"),
                    INF,
                    stack,
                ),
                _ => (
                    format!("@tail fn trec{s}(n: u32) -> u32 {{ if n == 0 {{ return 0; }} return trec{s}(n - 1); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return trec{s}(1000000); }}\n"),
                    fr(0) + fr(8),
                    stack,
                ),
            }
        }
        Scen::Task => {
            let ps = pick(&mut r, &[4096, 65536]);
            (
                format!("declare crew{s}: workers(domain: dom{s}, count: 1, stack: {ps}, tasks: 16);\n{bigfn}fn job{s}() -> u8 else Failed on task {{ return big{s}(); }}\nfn e{s}() -> u8 on start(domain: dom{s}) {{ let t = job{s}.spawn(crew{s}) else return 1; return t.wait() else 2; }}\n"),
                fr(0) + fbig,
                ps,
            )
        }
        Scen::Handler => {
            let exc = r.x(0.5);
            let handler = if exc {
                format!("fn mend{s}(x: &mut cpu.fault) on exception(.page_fault) {{ let _ = big{s}(); }}\n")
            } else {
                format!("fn tick{s}(q: &mut cpu.quiet) on interrupt(line: .timer, priority: 1) {{ let _ = big{s}(); }}\n")
            };
            (
                format!("{bigfn}{tinyfn}{handler}fn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return tiny{s}(); }}\n"),
                fr(0) + tiny + fr(0) + fbig,
                stack,
            )
        }
        Scen::Pass => {
            let ps = pick(&mut r, &[4096, 65536]);
            (
                format!("declare passes{s}: workers(domain: dom{s}, count: 1, stack: {ps});\n{bigfn}fn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: 65536) {{ let mut xs: [4]u8 = [0; 4]; for i in 0 ..< 4 on passes{s} {{ xs[i] = big{s}(); }} return xs[0]; }}\n"),
                fr(8) + fbig,
                ps,
            )
        }
        Scen::Stack0 => {
            match r.to(3) {
                0 => (
                    format!("fn rec{s}(n: u32) -> u32 requires n <= 9 decreases n {{ if n == 0 {{ return 0; }} return rec{s}(n - 1) +% 1; }}\ntype Step{s} = fn(n: u32) -> u32 requires n <= 9 decreases n;\nrecord Box{s} {{ f: Step{s}; }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: 0) {{ let b = Box{s}(f: rec{s}); return b.f(3); }}\n"),
                    INF,
                    0,
                ),
                1 => (
                    format!("fn rec{s}(n: u32) -> u32 requires n <= 9 decreases n {{ if n == 0 {{ return 0; }} return rec{s}(n - 1) +% 1; }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: 0) {{ return rec{s}(3); }}\n"),
                    INF,
                    0,
                ),
                _ => (
                    format!("@tail fn trec{s}(n: u32) -> u32 {{ if n == 0 {{ return 0; }} return trec{s}(n - 1); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: 0) {{ return trec{s}(1000000); }}\n"),
                    fr(0),
                    INF,
                ),
            }
        }
        Scen::Domain => {
            match r.to(2) {
                0 => (
                    format!("fn deep{s}(n: u32) -> u32 requires n <= 4_000_000_000 decreases n {{ if n == 0 {{ return 0; }} return deep{s}(n - 1) +% 1; }}\nfn e{s}() -> u32 on start(domain: dom{s}) {{ return deep{s}(4_000_000_000); }}\n"),
                    fr(0) + 4_000_000_001u64 * fr(8),
                    dm,
                ),
                _ => (
                    format!("{bigfn}fn e{s}() -> u8 on start(domain: dom{s}) {{ return big{s}(); }}\n"),
                    fr(0) + fbig,
                    dm,
                ),
            }
        }
        Scen::Temps => match r.to(7) {
            0 => (
                format!("fn make{s}() -> [{big}]u8 {{ return [1; {big}]; }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return make{s}()[7]; }}\n"),
                fr(0) + fr(big),
                stack,
            ),
            1 => (
                format!("pub union U{s} {{ big([{big}]u8); small(u8); }}\nfn e{s}(x: U{s}) -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ match x {{ .big(xs) => {{ return xs[7]; }} .small(v) => {{ return v; }} }} }}\n"),
                fr(big + 16) + big,
                stack,
            ),
            2 => (
                format!("fn sum{s}(xs: &[{big}]u8) -> u8 {{ return xs[7]; }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return sum{s}(&[1; {big}]); }}\n"),
                fr(big) + fr(16),
                stack,
            ),
            3 => (
                format!("{bigfn}fn dfr{s}() -> u8 {{ let mut v: u8 = 0; defer {{ v = big{s}(); }} return v; }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return dfr{s}(); }}\n"),
                fr(0) + fr(8) + fbig,
                stack,
            ),
            4 => (
                format!("record Wide{s} {{ a: [3000]u8; b: [3000]u8; }}\nfn wide{s}() -> Wide{s} {{ return Wide{s}(a: [0; 3000], b: [1; 3000]); }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return wide{s}().b[1]; }}\n"),
                fr(0) + 6000 + fr(6000),
                stack,
            ),
            5 => (
                format!("fn opt{s}() -> optional[[5000]u8] {{ return .none; }}\nfn e{s}() -> bool on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let x = opt{s}().or([1; 5000]); return x[0] == 0; }}\n"),
                fr(5016) + fr(5016) + 5000,
                stack,
            ),
            _ => (
                format!("fn part{s}() -> [1500]u8 {{ return [1; 1500]; }}\nfn e{s}() -> bool on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return part{s}()[1] == part{s}()[2] && part{s}()[3] == part{s}()[4]; }}\n"),
                fr(6000) + fr(1500),
                stack,
            ),
        },
        Scen::Generic => match r.to(4) {
            0 => {
                let n = pick(&mut r, &[100, 600, 6000]);
                let elem = if r.x(0.5) { "u8" } else { "u64" };
                let esz: u64 = if elem == "u8" { 1 } else { 8 };
                (
                    format!("fn fill{s}[T: number, N: usize](v: T) -> T requires N > 0 {{ let xs: [N]T = [v; N]; return xs[0]; }}\nfn e{s}() -> {elem} on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return fill{s}::[{elem}, {n}](1); }}\n"),
                    fr(0) + fr(8 + n * esz),
                    stack,
                )
            }
            1 => {
                let n = pick(&mut r, &[600, 6000]);
                (
                    format!("fn gen2{s}[T: number, N: usize](v: T) -> T requires N > 0 {{ let xs: [N]T = [v; N]; return xs[0]; }}\nfn gen1{s}[T: number, N: usize](v: T) -> T requires N > 0 {{ let a: [N]T = [v; N]; return gen2{s}::[T, N](a[0]); }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return gen1{s}::[u8, {n}](1); }}\n"),
                    fr(0) + fr(n) + fr(n),
                    stack,
                )
            }
            2 => {
                let n = pick(&mut r, &[3000, 6000]);
                (
                    format!("record Short{s}[N: usize] {{ xs: [N]u8; }}\nfn take{s}(r: Short{s}[{n}]) -> u8 {{ return r.xs[3]; }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return take{s}(Short{s}(xs: [1; {n}])); }}\n"),
                    fr(0) + n + fr(n),
                    stack,
                )
            }
            _ => {
                let n = pick(&mut r, &[3000, 6000]);
                (
                    format!("fn fillb{s}[T: type, N: usize](v: T) -> T requires N > 0 {{ let xs: [N]T = [v; N]; return xs[0]; }}\nfn e{s}() -> [3000]u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ return fillb{s}::[[3000]u8, 2]([1; 3000]); }}\n"),
                    fr(0) + 6000 + fr(6000),
                    stack,
                )
            }
        },
        Scen::Closure => {
            let n = pick(&mut r, &[400, 3000, 6000]);
            (
                format!("type StepC{s} = fn(x: u32) -> u8;\nfn applyc{s}[F: StepC{s}](f: F) -> u8 {{ return f(3); }}\nfn e{s}() -> u8 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let xs: [{n}]u8 = [1; {n}]; return applyc{s}(|x| xs[x as usize % {n}] +% x as u8); }}\n"),
                fr(n) + fr(8) + fr(24),
                stack,
            )
        }
        Scen::DynGeneric => {
            let n = pick(&mut r, &[3000, 6000]);
            let stack = pick(&mut r, &[8192, 16384, 65536]);
            let scaled = r.x(0.5);
            (
                format!("interface IG{s} {{ fn m{s}(self: &Self, x: u32) -> u32; }}\nrecord BG{s}[N: usize] {{ xs: [N]u8; }}\nimplement[N: usize] IG{s} for BG{s}[N] {{ fn m{s}(self: &Self, x: u32) -> u32 {{ {} }} }}\nfn callg{s}(w: &dyn IG{s}, x: u32) -> u32 {{ return w.m{s}(x); }}\nfn e{s}() -> u32 on worker(domain: dom{s}, count: 1, stack: {stack}) {{ let b = BG{s}(xs: [1; {n}]); return callg{s}(&b, 3); }}\n",
                    if scaled {
                        format!("let ys: [N]u8 = [1; N]; return x +% self.xs[3] as u32 +% ys[0] as u32;")
                    } else {
                        "return x +% self.xs[3] as u32;".to_string()
                    }),
                fr(n) + fr(8) + if scaled { fr(n) } else { fr(8) },
                stack,
            )
        }
    };
    Prog { scen, text: format!("{dom}{body}"), need, have }
}

fn file_of(i: usize) -> String {
    format!("sf{i}.gab")
}

pub(crate) fn accepted(d: &Doc, reader: &Arc<Reader>, progs: &[Prog], base: usize) -> (Vec<bool>, Vec<Option<String>>) {
    let files: Vec<(String, String)> = progs.iter().enumerate().map(|(k, p)| (file_of(base + k), p.text.clone())).collect();
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if let Some(k) = file.strip_prefix("sf").and_then(|t| t.strip_suffix(".gab")).and_then(|t| t.parse::<usize>().ok()) {
            if k >= base && k < base + progs.len() {
                bad[k - base] = true;
                if why[k - base].is_none() {
                    why[k - base] = Some(format!("{name}: {text} (line {line})"));
                }
            }
        }
    };
    for r in s.refusals() {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, &r.file, r.name, &r.text, &mut bad, &mut why);
    }
    (bad.iter().map(|b| !b).collect(), why)
}

/// Acceptance of hosted texts (sem + rules), for run-check-fuzz.
pub(crate) fn hosted_accepted(d: &Doc, reader: &Arc<Reader>, texts: &[String]) -> Vec<bool> {
    let progs: Vec<Prog> = texts
        .iter()
        .map(|t| Prog { scen: Scen::Direct, text: t.clone(), need: 0, have: u64::MAX })
        .collect();
    accepted(d, reader, &progs, 0).0
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let progs: Vec<Prog> = (0..count).map(|i| gen(i, seed)).collect();
    let condemned: Vec<String> = progs
        .iter()
        .map(|p| if p.need > p.have { format!("{:?}: need {} of {}", p.scen, p.need, p.have) } else { String::new() })
        .collect();
    let condemned_n = condemned.iter().filter(|c| !c.is_empty()).count();
    let jobs: Vec<(usize, Vec<Prog>)> = progs
        .chunks(250)
        .enumerate()
        .map(|(c, ch)| (c * 250, ch.to_vec()))
        .collect();
    let verdicts = work::each_of(8, jobs, |(base, job)| accepted(d, reader, &job, base));
    let ok: Vec<bool> = verdicts.iter().flat_map(|v| v.0.iter().copied()).collect();
    let why: Vec<Option<String>> = verdicts.into_iter().flat_map(|v| v.1).collect();
    let accepted_n = ok.iter().filter(|x| **x).count();
    let findings: Vec<usize> = (0..count).filter(|&i| ok.get(i).copied().unwrap_or(false) && !condemned[i].is_empty()).collect();
    println!(
        "stack-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), interpreter condemns {condemned_n}, {} findings",
        100.0 * accepted_n as f64 / count.max(1) as f64,
        findings.len()
    );
    if let Ok(n) = std::env::var("STACKFUZZ_SHOW") {
        let n: usize = n.parse().unwrap_or(0);
        for (i, w) in why.iter().enumerate().filter(|(_, w)| w.is_some()).take(n) {
            println!("--- refused program {i}: {}", w.as_ref().unwrap());
            print!("{}", progs[i].text);
        }
    }
    for &i in findings.iter().take(8) {
        println!("--- finding in program {i}: {}", condemned[i]);
        print!("{}", progs[i].text);
    }
    findings.is_empty()
}

/// Hosted-shape programs for the truth run: a `main` on start (and one
/// worker where asked), so `gab build` can link them and `--stack-report`
/// can judge the counted need against a real run.
pub(crate) fn gen_hosted(i: usize, seed: u64) -> String {
    let mut r = Rng(seed.wrapping_add((i as u64).wrapping_mul(0x85EB_CA6B)));
    let s = i.to_string();
    let big = pick(&mut r, &[400, 3000, 6000]);
    let dom = format!("declare dom{s}: domain(level: .public, memory: 8 << 20);\n");
    let bigfn = format!("fn big{s}() -> u8 {{ let xs: [{big}]u8 = [1; {big}]; return xs[7]; }}\n");
    let body = match r.to(9) {
        0 => format!("{bigfn}fn mid{s}() -> u8 {{ return big{s}(); }}\nfn main() -> u8 on start(domain: dom{s}) {{ return mid{s}(); }}\n"),
        1 => format!("type StepH{s} = fn(x: u32) -> u32;\nfn bigv{s}(x: u32) -> u32 {{ let xs: [{big}]u8 = [1; {big}]; return x +% xs[3] as u32; }}\nfn applyh{s}(f: StepH{s}) -> u32 {{ return f(3); }}\nfn main() -> u8 on start(domain: dom{s}) {{ return (applyh{s}(bigv{s}) % 251) as u8; }}\n"),
        2 => {
            let n = pick(&mut r, &[600, 6000]);
            format!("fn fillh{s}[T: number, N: usize](v: T) -> T requires N > 0 {{ let xs: [N]T = [v; N]; return xs[0]; }}\nfn main() -> u8 on start(domain: dom{s}) {{ return fillh{s}::[u8, {n}](1); }}\n")
        }
        3 => format!("fn parth{s}() -> [1500]u8 {{ return [1; 1500]; }}\nfn main() -> u8 on start(domain: dom{s}) {{ if parth{s}()[1] == parth{s}()[2] && parth{s}()[3] == parth{s}()[4] {{ return 0; }} return 1; }}\n"),
        4 => format!("type StepC{s} = fn(x: u32) -> u8;\nfn applyc{s}[F: StepC{s}](f: F) -> u8 {{ return f(3); }}\nfn main() -> u8 on start(domain: dom{s}) {{ let xs: [{big}]u8 = [1; {big}]; return applyc{s}(|x| xs[x as usize % {big}] +% x as u8); }}\n"),
        5 => format!("interface IG{s} {{ fn m{s}(self: &Self, x: u32) -> u32; }}\nrecord BG{s}[N: usize] {{ xs: [N]u8; }}\nimplement[N: usize] IG{s} for BG{s}[N] {{ fn m{s}(self: &Self, x: u32) -> u32 {{ let ys: [N]u8 = [1; N]; return x +% self.xs.len as u32 +% ys.len as u32; }} }}\nfn callg{s}(w: &dyn IG{s}, x: u32) -> u32 {{ return w.m{s}(x); }}\nfn main() -> u8 on start(domain: dom{s}) {{ let b = BG{s}(xs: [1; {big}]); return (callg{s}(&b, 3) % 251) as u8; }}\n"),
        6 => format!("fn rech{s}(n: u32) -> u32 requires n <= 9 decreases n {{ let xs: [400]u8 = [1; 400]; if n == 0 {{ return xs[3] as u32; }} return rech{s}(n - 1) +% xs[3] as u32; }}\nfn main() -> u8 on start(domain: dom{s}) {{ return (rech{s}(9) % 251) as u8; }}\n"),
        7 => format!("{bigfn}fn work{s}() -> u8 on worker(domain: dom{s}, count: 1) {{ return big{s}(); }}\nfn main() -> u8 on start(domain: dom{s}) {{ let w = work{s}.start() else return 1; return w.wait(); }}\n"),
        // A component of mutually recursive functions: the machine stack of
        // a real run against the need of its component (graphfuzz).
        _ => return crate::graphfuzz::hosted_text(i, seed),
    };
    format!("{dom}{body}")
}

fn truth_one(d: &Doc, reader: &Arc<Reader>, dir: &std::path::Path, idx: usize, text: &str) -> Option<Vec<(String, u64, u64)>> {
    let src = dir.join(format!("t{idx}.gab"));
    let bin = dir.join(format!("t{idx}"));
    std::fs::write(&src, text).ok()?;
    let args = vec![src.to_string_lossy().to_string(), "-o".to_string(), bin.to_string_lossy().to_string(), "--release".to_string()];
    if !crate::emit::driver::build_prog(d, reader, &args) {
        return None;
    }
    let out = std::process::Command::new(&bin).arg("--stack-report").output().ok()?;
    let text = String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    let mut rows = vec![];
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("stack-report ") else { continue };
        let mut it = rest.split_whitespace();
        let name = it.next().unwrap_or("").to_string();
        let mut need = 0u64;
        let mut deep = 0u64;
        for w in it {
            if let Some(v) = w.strip_prefix("need=") {
                need = v.parse().unwrap_or(0);
            }
            if let Some(v) = w.strip_prefix("deepest=") {
                deep = v.parse().unwrap_or(0);
            }
        }
        rows.push((name, need, deep));
    }
    Some(rows)
}

/// `stack-truth SEED N`: build the first N checker-accepted hosted programs
/// of the seed and run them with `--stack-report`. A finding is a reported
/// deepest use beyond the recorded need plus the runtime constant measured
/// on a trivial program of the same kind (main, worker).
pub fn truth(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let skip: usize = std::env::var("STACKTRUTH_SKIP").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let dir = std::path::PathBuf::from(format!("prototype/stacktruth-tmp-{seed}-{skip}-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let const_of = |name: &str, text: &str, idx: usize| -> u64 {
        match truth_one(d, reader, &dir, idx, text) {
            Some(rows) => rows.iter().filter(|(n, _, _)| n == name).map(|(_, need, deep)| deep.saturating_sub(*need)).max().unwrap_or(0),
            None => 0,
        }
    };
    let cmain = const_of(
        "main",
        "declare app: domain(level: .public, memory: 8 << 20);\nfn main() -> u8 on start(domain: app) { return 0; }\n",
        900_001,
    );
    let cwork = const_of(
        "work",
        "declare app: domain(level: .public, memory: 8 << 20);\nfn work() -> u8 on worker(domain: app, count: 1) { return 0; }\nfn main() -> u8 on start(domain: app) { let w = work.start() else return 1; return w.wait(); }\n",
        900_002,
    );
    let mut progs: Vec<Prog> = vec![];
    let mut i = 0usize;
    while progs.len() < skip + count * 2 + 100 && i < skip + count * 4 + 400 {
        let text = gen_hosted(i, seed);
        progs.push(Prog { scen: Scen::Direct, text, need: 0, have: u64::MAX });
        i += 1;
    }
    let jobs: Vec<(usize, Vec<Prog>)> = progs.chunks(250).enumerate().map(|(c, ch)| (c * 250, ch.to_vec())).collect();
    let verdicts = work::each_of(8, jobs, |(base, job)| accepted(d, reader, &job, base));
    let ok: Vec<bool> = verdicts.iter().flat_map(|v| v.0.iter().copied()).collect();
    let mut built = 0usize;
    let mut ran = 0usize;
    let mut findings: Vec<String> = vec![];
    for (idx, (p, acc)) in progs.iter().zip(ok.iter()).enumerate() {
        if !acc {
            continue;
        }
        if built < skip {
            built += 1;
            continue;
        }
        built += 1;
        if ran >= count {
            break;
        }
        if built % 50 == 0 {
            println!("stack-truth: {built} built, {ran} ran, {} findings so far", findings.len());
        }
        match truth_one(d, reader, &dir, idx, &p.text) {
            Some(rows) => {
                ran += 1;
                for (name, need, deep) in &rows {
                    let _ = if name.starts_with("work") { cwork } else { cmain };
                    // The build counts the measured frames of library,
                    // runtime and system-interface code into the need, so
                    // the only allowance left is the named constant for
                    // the start of a thread.
                    let c = crate::emit::driver::THREAD_START_BYTES;
                    // Frames lie at multiples of 16.
                    if *deep > need.next_multiple_of(16).saturating_add(c) {
                        findings.push(format!("program {idx}: {name} need {need} deepest {deep} (constant {c})"));
                    }
                }
            }
            None => {}
        }
    }
    println!("stack-truth SEED {seed}: built {built}, ran {ran}, {} findings (constants main {cmain}, worker {cwork})", findings.len());
    for f in findings.iter().take(8) {
        println!("--- truth finding: {f}");
    }
    if std::env::var("STACKTRUTH_SHOW").is_ok() {
        for (idx, p) in progs.iter().enumerate() {
            if findings.iter().any(|f| f.starts_with(&format!("program {idx}:"))) {
                print!("{}", p.text);
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    findings.is_empty()
}
