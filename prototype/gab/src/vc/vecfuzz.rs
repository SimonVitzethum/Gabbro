//! Random terms and lane operations against the scalar definitions: every vector result must be the
//! scalar result. Terms are built over three bound variables and read under four assignments at a
//! time by the flat evaluator and one at a time by `Model::at`; edge values include 0, ±1, MIN, MAX
//! and powers of two around the word widths. The timing lines at the end compare the lane
//! evaluation and the lane kernels against plain scalar loops on this machine.
use super::eval::*;
use super::flat::*;
use super::num::N;
use super::term::*;
use crate::base::rng::Rng;
use crate::base::vecops;
use crate::vc::fast::HashMap;
use std::time::Instant;

const POOL: [i128; 18] = [
    0, 1, -1, 2, -2, 3, 7, -7, 100, -100, (1 << 31) - 1, -(1 << 31), 1 << 32, 1 << 62, i64::MAX as i128,
    i64::MIN as i128, (i64::MAX - 1) as i128, (1 << 70),
];
fn value(rng: &mut Rng) -> N {
    match rng.to(4) {
        0 => N::S(POOL[rng.to(POOL.len())]),
        1 => N::S(rng.next() as i64 as i128 >> rng.to(40)),
        _ => N::S((rng.next() % 2_000_001) as i128 - 1_000_000),
    }
}
fn small_term(rng: &mut Rng, vars: &[T], depth: u32) -> T {
    if depth == 0 || rng.to(4) == 0 {
        return if rng.to(3) == 0 {
            let v = POOL[rng.to(POOL.len())];
            if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
                int(v as i64)
            } else {
                num(super::big::Big::from128(v))
            }
        } else {
            vars[rng.to(vars.len())]
        };
    }
    let (a, b) = (small_term(rng, vars, depth - 1), small_term(rng, vars, depth - 1));
    match rng.to(12) {
        0 => add(a, b),
        1 => mul(a, b),
        2 => div(a, b),
        3 => rem(a, b),
        4 => app("mul!", vec![a, b], Sort::Int),
        5 => app("div!", vec![a, b], Sort::Int),
        6 => app("mod!", vec![a, b], Sort::Int),
        7 => ite(bool_term(rng, vars, depth - 1), a, b),
        8 => app("f:and", vec![a, b], Sort::Int),
        9 => app("f:w|", vec![a, b], Sort::Int),
        10 => app("f:shr", vec![a, b], Sort::Int),
        _ => app(rng.of(&["f:mulw:i8", "f:mulw:u8", "f:mulw:i16", "f:mulw:u32", "f:mulw:i64", "f:mulw:u64"]), vec![a, b], Sort::Int),
    }
}
fn bool_term(rng: &mut Rng, vars: &[T], depth: u32) -> T {
    if depth == 0 || rng.to(3) == 0 {
        return match rng.to(3) {
            0 => le(small_term(rng, vars, 1), small_term(rng, vars, 1)),
            1 => eq(small_term(rng, vars, 1), small_term(rng, vars, 1)),
            _ => tru(rng.to(2) == 0),
        };
    }
    match rng.to(4) {
        0 => and(vec![bool_term(rng, vars, depth - 1), bool_term(rng, vars, depth - 1)]),
        1 => or(vec![bool_term(rng, vars, depth - 1), bool_term(rng, vars, depth - 1)]),
        2 => not(bool_term(rng, vars, depth - 1)),
        _ => ite(bool_term(rng, vars, depth - 1), bool_term(rng, vars, depth - 1), bool_term(rng, vars, depth - 1)),
    }
}

fn kernels(rng: &mut Rng) -> u64 {
    let mut cases = 0u64;
    let mut a = vec![0i64; 64];
    let mut b = vec![0i64; 64];
    let mut d = vec![0i64; 64];
    let edge = [0i64, 1, -1, 2, -2, i64::MIN, i64::MAX, 1 << 62, -(1 << 62), 1 << 32, -1 << 32];
    while cases < 1_000_000 {
        let n = rng.to(41);
        for i in 0..n {
            a[i] = if rng.to(3) == 0 { edge[rng.to(edge.len())] } else { rng.next() as i64 };
            b[i] = if rng.to(3) == 0 { edge[rng.to(edge.len())] } else { rng.next() as i64 };
        }
        let (a, b, d) = (&a[..n], &b[..n], &mut d[..n]);
        vecops::mul_i64(d, a, b);
        for i in 0..n {
            assert_eq!(d[i], a[i].wrapping_mul(b[i]), "mul lane {i}");
        }
        vecops::add_i64(d, a, b);
        for i in 0..n {
            assert_eq!(d[i], a[i].wrapping_add(b[i]), "add lane {i}");
        }
        vecops::sub_i64(d, a, b);
        for i in 0..n {
            assert_eq!(d[i], a[i].wrapping_sub(b[i]), "sub lane {i}");
        }
        vecops::neg_i64(d, a);
        for i in 0..n {
            assert_eq!(d[i], a[i].wrapping_neg(), "neg lane {i}");
        }
        let k = if rng.to(2) == 0 { edge[rng.to(edge.len())] } else { rng.next() as i64 };
        vecops::scale_i64(d, a, k);
        for i in 0..n {
            assert_eq!(d[i], a[i].wrapping_mul(k), "scale lane {i} k={k}");
        }
        cases += 5 * n as u64;
    }
    cases
}

fn sha_blocks(rng: &mut Rng) -> u64 {
    let mut cases = 0u64;
    for _ in 0..20_000 {
        let mut h1 = [0u32; 8];
        let mut block = [0u8; 64];
        for x in h1.iter_mut() {
            *x = rng.next() as u32;
        }
        for x in block.iter_mut() {
            *x = rng.next() as u8;
        }
        let mut h2 = h1;
        vecops::sha256_block(&mut h1, &block);
        crate::base::sha::step_scalar(&mut h2, &block);
        assert_eq!(h1, h2, "sha block differs");
        cases += 1;
    }
    cases
}

fn terms(rng: &mut Rng, count: usize) -> (u64, u64) {
    let mut cases = 0u64;
    let mut eligible = 0u64;
    let vars: Vec<T> = (0..3).map(|_| bound(Sort::Int)).collect();
    let c: HashMap<T, N> = HashMap::default();
    for _ in 0..count {
        let t = if rng.to(5) == 0 { bool_term(rng, &vars, 4) } else { small_term(rng, &vars, 4) };
        // four assignments: values per variable, kept as N for the scalar and i64 where they fit
        let lanes: Vec<[N; 4]> = (0..3).map(|_| [value(rng), value(rng), value(rng), value(rng)]).collect();
        let ivs: Vec<Iv> = lanes.iter().map(|vs| Iv { lo: vs.iter().map(|v| match v { N::S(x) => *x, _ => 0 }).min().unwrap(), hi: vs.iter().map(|v| match v { N::S(x) => *x, _ => 0 }).max().unwrap() }).collect();
        let Some(flat) = Flat::compile(t, &vars.iter().copied().zip(ivs.iter().copied()).collect::<Vec<_>>(), &c, &[]) else {
            continue;
        };
        let slots: Vec<[i64; 4]> = lanes
            .iter()
            .map(|vs| {
                [
                    match vs[0] { N::S(x) => x as i64, _ => 0 },
                    match vs[1] { N::S(x) => x as i64, _ => 0 },
                    match vs[2] { N::S(x) => x as i64, _ => 0 },
                    match vs[3] { N::S(x) => x as i64, _ => 0 },
                ]
            })
            .collect();
        let mut scratch = vec![];
        flat.eval4(&slots, &mut scratch);
        let got = flat.root(&scratch);
        let m = Model::default();
        for lane in 0..4 {
            let env: Vec<(T, N)> = vars.iter().copied().zip(lanes.iter().map(|vs| vs[lane].clone())).collect();
            let want = m.at(t, &env);
            assert_eq!(want, N::S(got[lane] as i128), "term {} lanes {:?} lane {lane}", tshow(t), lanes);
            cases += 1;
        }
        eligible += 1;
    }
    (cases, eligible)
}

fn bench() {
    // one eligible body over two variables, read under many assignments both ways
    let x = bound(Sort::Int);
    let y = bound(Sort::Int);
    let t = and(vec![
        le(add(mul(x, int(3)), mul(y, y)), int(1_000_000)),
        le(app("mod!", vec![add(mul(x, x), y), int(97)], Sort::Int), int(96)),
        le(app("f:and", vec![add(mul(x, x), int(5)), int(0xff)], Sort::Int), int(255)),
    ]);
    let c: HashMap<T, N> = HashMap::default();
    let iv = Iv { lo: -1000, hi: 1000 };
    let ivx = Iv { lo: 0, hi: 1000 };
    let Some(flat) = Flat::compile(t, &[(x, ivx), (y, iv)], &c, &[]) else {
        println!("bench: term does not compile to lanes: {}", tshow(t));
        return;
    };
    let n = 20_000usize;
    let data: Vec<(i64, i64)> = (0..n).map(|i| ((i * 37 % 1001) as i64, (i * 91 % 2001) as i64 - 1000)).collect();
    let scalar = |data: &[(i64, i64)]| {
        let m = Model::default();
        let mut hits = 0i64;
        for &(a, b) in data {
            hits += m.at(t, &[(x, N::S(a as i128)), (y, N::S(b as i128))]).sgn() as i64;
        }
        hits
    };
    let lanes = |data: &[(i64, i64)]| {
        let mut hits = 0i64;
        let mut scratch = vec![];
        for g in data.chunks(4) {
            let mut slots = [[0i64; 4]; 2];
            for (l, &(a, b)) in g.iter().enumerate() {
                slots[0][l] = a;
                slots[1][l] = b;
            }
            for l in g.len()..4 {
                if !g.is_empty() {
                    slots[0][l] = g[0].0;
                    slots[1][l] = g[0].1;
                }
            }
            flat.eval4(&slots, &mut scratch);
            let r = flat.root(&scratch);
            for l in 0..g.len() {
                hits += (r[l] != 0) as i64;
            }
        }
        hits
    };
    assert_eq!(scalar(&data), lanes(&data), "bench counts differ");
    let time = |f: &mut dyn FnMut(&[(i64, i64)]) -> i64| {
        let mut best = f64::MAX;
        for _ in 0..3 {
            let t0 = Instant::now();
            std::hint::black_box(f(&data));
            best = best.min(t0.elapsed().as_secs_f64());
        }
        best
    };
    let ts = time(&mut |d| {
        let mut s = 0;
        for _ in 0..30 {
            s += scalar(d);
        }
        s
    });
    let tl = time(&mut |d| {
        let mut s = 0;
        for _ in 0..30 {
            s += lanes(d);
        }
        s
    });
    println!("bench eval: scalar {ts:.4} s, lanes {tl:.4} s, ratio {:.2}x (avx2={})", ts / tl, vecops::avx2());
    // the lane kernels on long slices, against plain loops
    let a: Vec<i64> = (0..4096).map(|i| i as i64 * 7 - 1000).collect();
    let b: Vec<i64> = (0..4096).map(|i| i as i64 * 3 + 5).collect();
    let mut d = vec![0i64; 4096];
    let mut e = vec![0i64; 4096];
    let mut kern = |name: &str, vf: &mut dyn FnMut(&mut [i64], &[i64], &[i64]), sf: &mut dyn FnMut(&mut [i64], &[i64], &[i64])| {
        let tv = time(&mut |_| {
            for _ in 0..200 {
                vf(&mut d, &a, &b);
            }
            d.iter().sum()
        });
        let tsc = time(&mut |_| {
            for _ in 0..200 {
                sf(&mut e, &a, &b);
            }
            e.iter().sum()
        });
        assert_eq!(d, e, "{name} differs");
        println!("bench {name}4096x200: scalar {tsc:.4} s, vecops {tv:.4} s, ratio {:.2}x", tsc / tv);
    };
    kern("mul", &mut |d, a, b| vecops::mul_i64(d, a, b), &mut |d, a, b| {
        for i in 0..a.len() {
            d[i] = a[i].wrapping_mul(b[i]);
        }
    });
    kern("add", &mut |d, a, b| vecops::add_i64(d, a, b), &mut |d, a, b| {
        for i in 0..a.len() {
            d[i] = a[i].wrapping_add(b[i]);
        }
    });
    kern("neg", &mut |d, a, _| vecops::neg_i64(d, a), &mut |d, a, _| {
        for i in 0..a.len() {
            d[i] = a[i].wrapping_neg();
        }
    });
    kern("scale3", &mut |d, a, _| vecops::scale_i64(d, a, 3), &mut |d, a, _| {
        for i in 0..a.len() {
            d[i] = a[i].wrapping_mul(3);
        }
    });
    let kv2 = time(&mut |_| {
        let mut h = [7u32; 8];
        for _ in 0..100_000 {
            vecops::sha256_block(&mut h, &[9u8; 64]);
        }
        h[0] as i64
    });
    let ks2 = time(&mut |_| {
        let mut h = [7u32; 8];
        for _ in 0..100_000 {
            crate::base::sha::step_scalar(&mut h, &[9u8; 64]);
        }
        h[0] as i64
    });
    println!("bench sha block: scalar {ks2:.6} s, vecops {kv2:.6} s, ratio {:.2}x (sha_ni={})", ks2 / kv2, vecops::sha_ni());
}

fn bench_lex() {
    let Ok(text) = std::fs::read_to_string("prototype/tests/negedge_i64.gab") else {
        println!("bench lex: no program text here");
        return;
    };
    let Ok(rules) = crate::base::gram::read_rules(&{
        let d = crate::base::doc::Doc::load();
        d.rules("ebnf")
    }) else {
        println!("bench lex: no grammar");
        return;
    };
    let lex = crate::base::gram::Grammar::new(rules, "file").lexer();
    let t0 = Instant::now();
    let mut n = 0usize;
    for _ in 0..20 {
        n += lex.read(&text).map_or(0, |v| v.len());
    }
    println!("bench lex: {} tokens x20 in {:.4} s ({n} tokens)", n / 20, t0.elapsed().as_secs_f64());
}

pub fn run(seed: u64, count: usize) {
    super::term::reset();
    let mut rng = Rng(seed);
    let k = kernels(&mut rng);
    let s = sha_blocks(&mut rng);
    let (tc, elig) = terms(&mut rng, count);
    println!(
        "vec-fuzz seed {seed}: kernels {k} cases, sha blocks {s}, term lanes {tc} cases ({elig} eligible terms), all as scalar (avx2={}, sha_ni={})",
        vecops::avx2(),
        vecops::sha_ni()
    );
    bench();
    bench_lex();
}
