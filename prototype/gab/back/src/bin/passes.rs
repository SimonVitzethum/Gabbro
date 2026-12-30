//! The passes over a graph in a file, as a yardstick for those written in Gabbro.
//!   passes run IN OUT       tidies and places the graph of IN; OUT gets the text of both
//!   passes card IN OUT      the same after what the card has no operation for is written with others, and what differs
//!   passes time N IN...     the mean time of reading, tidying and placing, each done N times
//!   passes wild SEED OUT    a kernel that nobody wrote and that can run, not yet simplified
//!   passes tidied SEED      whether that kernel does the same after `tidy`, step by step
//!   passes blame IN SELFC   which node of the kernel of IN comes out wrong though its operands come out right
//!   passes shrink IN SELFC OUT  the kernel with less and less in it, while it still comes out wrong
//!   passes start IN IMAGE [slow]  the kernel of IN from the image on the card, against what `sim` says of it
//!   passes cpu IN CODE     the kernel of IN from the bytes of x86-64 of CODE, one lane after another, against `sim`
//!   passes random SEED OUT  a graph that nobody wrote, not yet simplified
use back::{card, cpu, gir::*, nv, place, text, tidy, wild};
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<&str> = a.iter().map(String::as_str).collect();
    let load = |f: &str| text::read(&std::fs::read_to_string(f).expect("a file")).unwrap_or_else(|| panic!("{f}: no graph"));
    match a[..] {
        ["run", from, to] => {
            let g = tidy::tidy_all(load(from));
            let c = place::cfg(&g);
            std::fs::write(to, text::write(&g) + &text::placed(&c, &place::place(&g, &c))).expect("written");
        }
        ["card", from, to] => {
            let mut g = tidy::tidy(&tidy::tidy_all(load(from)), Some(nv::low::lower));
            tidy::split(&mut g);
            let c = place::cfg(&g);
            let d: String = place::differs(&g, &c).iter().enumerate().filter(|x| *x.1).map(|x| format!(" {}", x.0)).collect();
            std::fs::write(to, text::write(&g) + &text::placed(&c, &place::place(&g, &c)) + "differ" + &d + "\n").expect("written");
        }
        ["time", n, ref files @ ..] => {
            let n: u32 = n.parse().expect("a number");
            for f in files {
                let s = std::fs::read_to_string(f).expect("a file");
                let (mut r, mut t, mut p) = (0, 0, 0);
                for _ in 0..n {
                    let x = Instant::now();
                    let g = text::read(&s).expect("a graph");
                    r += x.elapsed().as_nanos();
                    let x = Instant::now();
                    let g = tidy::tidy_all(g);
                    t += x.elapsed().as_nanos();
                    let x = Instant::now();
                    let c = place::cfg(&g);
                    let o = place::place(&g, &c);
                    p += x.elapsed().as_nanos();
                    std::hint::black_box(o);
                }
                let n = n as u128;
                println!("{f} read {} tidy {} place {} ns", r / n, t / n, p / n);
            }
        }
        ["wild", seed, to] => std::fs::write(to, text::write(&wild::graph(seed.parse().expect("a number")))).expect("written"),
        ["tidied", seed] => {
            let g = wild::graph(seed.parse().expect("a number"));
            let want = wild::expected(&g);
            println!("the graph runs");
            let g = tidy::tidy_all(g);
            assert!(want == wild::expected(&g), "another result");
            assert!(want == wild::expected(&tidy::tidy(&g, Some(nv::low::lower))), "another result for the card");
        }
        ["shrink", from, selfc, to] => {
            std::panic::set_hook(Box::new(|_| {}));
            let wrong = |g: &Gir| -> bool {
                let (f, i) = (format!("{from}.b"), format!("{from}.i"));
                let t = text::write(g);
                if std::panic::catch_unwind(|| wild::expected(&text::read(&t).expect("a graph"))).is_err() { return false; }
                std::fs::write(&f, &t).expect("written");
                if !made(selfc, &f, &i) { return false; }
                // In a process of its own, for a kernel that does not end takes the card with it. Its exit is 1 for other results.
                let me = std::env::current_exe().expect("a program");
                std::process::Command::new("timeout").arg("4").arg(me).args([if on_cpu() { "cpu" } else { "start" }, &f, &i]).output().expect("a start").status.code() == Some(if std::env::var("LOST").is_ok() { 139 } else { 1 })
            };
            let mut g = load(from);
            assert!(wrong(&g), "the kernel comes out right");
            let mut keep = |g: &mut Gir, new: Gir| { let ok = wrong(&new); if ok { *g = new; std::fs::write(to, text::write(g)).expect("written"); } ok };
            let copy = |g: &Gir| text::read(&text::write(g)).expect("a graph");
            loop {
                let mut more = false;
                for b in 0..g.b.len() {
                    if let Term::Br(_, x, y) = g.b[b].t.clone() { for e in [x, y] { let mut n = copy(&g); n.b[b].t = Term::Jump(e); if keep(&mut g, n) { more = true; break; } } }
                    for k in (0..g.b[b].i.len()).rev() { if g.ty(g.b[b].i[k]) == T::None { let mut n = copy(&g); n.b[b].i.remove(k); more |= keep(&mut g, n); } }
                }
                // What is there for something, in the parts that are reached.
                let live = |g: &Gir| {
                    let (mut to, mut in_, mut m) = (vec![0], vec![0; g.b.len()], vec![false; g.n.len()]);
                    in_[0] = 1;
                    let mut work = vec![];
                    while let Some(b) = to.pop() {
                        work.extend(g.b[b].i.iter().filter(|i| g.ty(**i) == T::None));
                        if let Term::Br(c, ..) = g.b[b].t { work.push(c); }
                        for e in g.b[b].t.edges() { work.extend(&e.a); in_[e.to] += 1; if in_[e.to] == 1 { to.push(e.to); } }
                    }
                    while let Some(n) = work.pop() { if !std::mem::replace(&mut m[n as usize], true) && !matches!(g.op(n), Op::Param(_)) { work.extend(g.args_of(n)); } }
                    (in_, m)
                };
                for v in (0..g.n.len() as N).rev() {
                    let (ways, m) = live(&g);
                    if g.op(v).effect() && !m[v as usize] && g.ty(v) != T::None && g.b.iter().any(|b| b.i.contains(&v)) { let mut n = copy(&g); for b in &mut n.b { b.i.retain(|i| *i != v); } more |= keep(&mut g, n); continue; }
                    if matches!(g.op(v), Op::Const(_) | Op::Arg(_)) || g.ty(v) == T::None || !m[v as usize] { continue; }
                    if let Op::Param(k) = g.op(v) {
                        let to = g.a(v, 0) as usize;
                        let from: Vec<N> = g.b.iter().zip(&ways).filter(|b| *b.1 > 0).flat_map(|b| b.0.t.edges()).filter(|e| e.to == to).map(|e| e.a[k as usize]).collect();
                        if from.len() == 1 && from[0] < v { let mut n = copy(&g); let put = |x: &mut N| if *x == v { *x = from[0] }; for m in &mut n.n { if !matches!(m.op, Op::Param(_)) { m.a.iter_mut().for_each(put); } } for b in &mut n.b { if let Term::Br(c, ..) = &mut b.t { put(c); } for e in b.t.edges_mut() { e.a.iter_mut().for_each(put); } } more |= keep(&mut g, n); }
                        continue;
                    }
                    // A number in its place, or one of its operands.
                    let mut by: Vec<Result<u64, N>> = g.args_of(v).filter(|a| g.ty(*a) == g.ty(v) && !matches!(g.op(v), Op::Param(_))).map(Err).collect();
                    by.push(Ok(0));
                    for by in by {
                        let mut n = copy(&g);
                        // Numbers stand first, so that operands stay before those that read them: the place of `v` holds the number.
                        match by {
                            Ok(c) => { let was = n.n[v as usize]; if was.op.effect() { for b in &mut n.b { b.i.retain(|i| *i != v); } } if let Op::Param(_) = was.op { continue; } n.n[v as usize] = Node { op: Op::Const(c), ty: was.ty, a: [NO; 3] }; n.rng[v as usize] = (c, c); }
                            Err(a) => { let put = |x: &mut N| if *x == v { *x = a }; for m in &mut n.n { if !matches!(m.op, Op::Param(_)) { m.a.iter_mut().for_each(put); } } for b in &mut n.b { if let Term::Br(c, ..) = &mut b.t { put(c); } for e in b.t.edges_mut() { e.a.iter_mut().for_each(put); } } }
                        }
                        if keep(&mut g, n) { more = true; break; }
                    }
                }
                if !more { break; }
            }
            std::fs::write(to, text::write(&g)).expect("written");
            print!("{}", g.show());
        }
        ["blame", from, selfc] => {
            let g = load(from);
            // The words of the memory of the lanes that come out wrong when the store `s` writes `v` in place of its own value.
            let wrong = |s: N, v: N| -> Option<Vec<usize>> {
                let mut g = load(from);
                let mut v = v;
                if g.ty(v).float() { let t = T::int_of(g.ty(v).bits()); let same = g.raw(Node { op: Op::Feq, ty: T::B, a: [v, v, NO] }); let nan = g.raw(Node { op: Op::Const(0), ty: t, a: [NO; 3] }); let b = g.raw(Node { op: Op::Bits, ty: t, a: [v, NO, NO] }); v = g.raw(Node { op: Op::Sel, ty: t, a: [same, b, nan] }); }
                if g.ty(v) != T::I64 { v = g.raw(Node { op: Op::Zext, ty: T::I64, a: [v, NO, NO] }); }
                // The store becomes a new node, for operands stand before those that read them.
                let mut n = g.n[s as usize];
                n.a[1] = v;
                let n = g.raw(n);
                for b in &mut g.b { for i in &mut b.i { if *i == s { *i = n; } } }
                let (f, i) = (format!("{from}.b"), format!("{from}.i"));
                std::fs::write(&f, text::write(&g)).expect("written");
                if !made(selfc, &f, &i) { return None; }
                let want = wild::expected(&g);
                let (b, v) = wild::inputs(&g);
                let its = std::fs::read(&i).expect("an image");
                let got = if on_cpu() { cpu::launch(&its, &g, b, &v, wild::GROUPS) } else { card::launch(its, &g.name, &b, &v, wild::GROUPS, g.group) }.ok()?;
                Some((0..want[2].len() / 8).filter(|k| want[2][8 * k..8 * k + 8] != got[2][8 * k..8 * k + 8]).collect())
            };
            let ends: Vec<N> = g.b.iter().flat_map(|b| b.i.iter().copied()).filter(|n| matches!(g.op(*n), Op::Store { sp: Sp::Global, .. })).collect();
            for (k, s) in ends.iter().enumerate() {
                let bad = |w: &Vec<usize>| w.len();
                let mut v = g.a(*s, 1);
                let Some(w) = wrong(*s, v) else { println!("no image"); continue };
                if bad(&w) == 0 { continue; }
                println!("store {k}: {} lanes", bad(&w));
                'down: loop {
                    println!("  node {v} {:?} {:?} of {:?}", g.op(v), g.ty(v), g.args_of(v).map(|a| (a, g.op(a), g.ty(a))).collect::<Vec<_>>());
                    if matches!(g.op(v), Op::Param(_)) || g.op(v).effect() { break; }
                    for a in g.args_of(v) { if let Some(w) = wrong(*s, a) { if bad(&w) != 0 { v = a; continue 'down; } } else { println!("  no image for {a}"); } }
                    break;
                }
                break;
            }
        }
        ["start", from, image, ref how @ ..] => {
            let g = load(from);
            let want = wild::expected(&g);
            let (b, v) = wild::inputs(&g);
            let mut i = std::fs::read(image).expect("an image");
            if how == ["slow"] { i = card::slow(i); }
            let got = card::launch(i, &g.name, &b, &v, wild::GROUPS, g.group).unwrap_or_else(|e| { println!("{} card: {e}", g.name); std::process::exit(3) });
            tell(&g.name, &how.concat(), &want, &got);
        }
        ["cpu", from, code] => {
            let g = load(from);
            let want = wild::expected(&g);
            let (b, v) = wild::inputs(&g);
            let got = cpu::launch(&std::fs::read(code).expect("code"), &g, b, &v, wild::GROUPS).unwrap_or_else(|e| { println!("{} cpu: {e}", g.name); std::process::exit(3) });
            tell(&g.name, "", &want, &got);
        }
        ["random", seed, to] => std::fs::write(to, text::write(&Dice(seed.parse::<u64>().expect("a number").wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1).graph())).expect("written"),
        _ => { eprintln!("usage: passes run IN OUT | blame IN SELFC | shrink IN SELFC OUT | wild SEED OUT | tidied SEED | start IN IMAGE [slow] | time N IN... | random SEED OUT"); std::process::exit(2); }
    }
}

/// `blame` and `shrink` ask the processor in place of the card; with LOST also for programs that are stopped.
fn on_cpu() -> bool { std::env::var("ON").is_ok_and(|v| v == "cpu") }
fn made(selfc: &str, graph: &str, to: &str) -> bool {
    let a = if on_cpu() { ["host", graph, to] } else { ["image", to, graph] };
    std::process::Command::new(selfc).args(a).output().expect("selfc").status.success()
}

/// The words in which two runs differ; the program ends with 1 when there are some.
fn tell(name: &str, how: &str, want: &[Vec<u8>], got: &[Vec<u8>]) {
    let bad: Vec<String> = (0..want.len()).flat_map(|k| want[k].chunks(8).zip(got[k].chunks(8)).enumerate().filter(|x| x.1.0 != x.1.1).map(move |(i, (w, g))| { let h = |b: &[u8]| u64::from_le_bytes(b.try_into().unwrap()); format!("buffer {k} word {i}: {:x} wanted, {:x} came", h(w), h(g)) }).collect::<Vec<_>>()).collect();
    if !bad.is_empty() { println!("{} {}differs in {} words, {}", name, how, bad.len(), bad[..bad.len().min(3)].join("; ")); std::process::exit(1); }
}

struct Dice(u64);
const TS: [T; 8] = [T::B, T::I8, T::I16, T::I32, T::I64, T::F16, T::F32, T::F64];
impl Dice {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 11 }
    fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    fn ty(&mut self) -> T { [T::B, T::I32, T::I32, T::I32, T::I64, T::I64, T::I64, T::I8, T::I16, T::F16, T::F32, T::F32, T::F64][self.below(13)] }
    fn number(&mut self, t: T) -> u64 {
        let v = match t {
            T::F16 => [0, 0x8000, 0x3c00, 0xbc00, 0x3800, 0x7c00, 0x7e00, 1, 0x4248][self.below(9)],
            T::F32 => [0.0f32, -0.0, 1.0, -1.0, 0.5, 4.0, 3.14159, f32::INFINITY, 1e-40, 1e30, 2.5, f32::NAN][self.below(12)].to_bits() as u64,
            T::F64 => [0.0f64, -0.0, 1.0, -1.0, 0.5, 4.0, 3.14159, f64::INFINITY, 1e-310, 1e300, 2.5, 0.1, f64::NAN][self.below(13)].to_bits(),
            _ => { let x = self.next(); [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 16, 31, 32, 63, 255, 256, 1000, u64::MAX, u64::MAX - 1, 1 << 31, u32::MAX as u64, 1 << 63, x, x % 100][self.below(24)] }
        };
        v & t.mask()
    }
    /// A value of the type: one there is, a number, or a new computation.
    fn value(&mut self, g: &mut Gir, all: &mut Vec<N>, t: T, deep: usize) -> N {
        let have: Vec<N> = all.iter().copied().filter(|n| g.ty(*n) == t).collect();
        let k = self.below(10);
        if k < 4 && !have.is_empty() { let i = self.below(have.len()); return have[if self.below(2) == 0 { i } else { have.len() - 1 - i / 4 }]; }
        if k < 6 || deep == 0 { let v = self.number(t); return g.raw(Node { op: Op::Const(v), ty: t, a: [NO; 3] }); }
        let x = [X::Wraps, X::U, X::S][self.below(3)];
        let s = self.below(2) == 0;
        let r = [Rnd::Near, Rnd::Near, Rnd::Near, Rnd::Down, Rnd::Up, Rnd::Zero][self.below(6)];
        let o = self.ty();
        let int = |d: &mut Dice| [T::B, T::I8, T::I16, T::I32, T::I64][d.below(5)];
        let (op, ts): (Op, Vec<T>) = if t.float() {
            match self.below(13) {
                0 => (Op::Fadd(r), vec![t; 2]), 1 => (Op::Fmul(r), vec![t; 2]), 2 => (Op::Fdiv(r), vec![t; 2]), 3 => (Op::Fma(r), vec![t; 3]), 4 => (Op::Fsqrt(r), vec![t]),
                5 => (Op::Fneg, vec![t]), 6 => (Op::Fabs, vec![t]), 7 => (Op::Fmin, vec![t; 2]), 8 => (Op::Fcvt(r), vec![[T::F16, T::F32, T::F64][self.below(3)]]),
                9 => (Op::I2f { s, r }, vec![[T::I32, T::I64][self.below(2)]]), 10 => (Op::Frnd(r), vec![t]), 11 => (Op::Bits, vec![T::int_of(t.bits())]), _ => (Op::Sel, vec![T::B, t, t]),
            }
        } else {
            let u = if o.float() || o == T::B { T::I32 } else { o };
            match self.below(if t == T::B { 12 } else { 29 }) {
                0 | 1 => (Op::Eq, vec![int(self); 2]).fit(t, u, s), 2 | 3 => (Op::Lt { s }, vec![u; 2]).fit(t, u, s), 4 => (Op::Flt, vec![[T::F16, T::F32, T::F64][self.below(3)]; 2]).fit(t, u, s),
                5 => (Op::Feq, vec![T::F32; 2]).fit(t, u, s), 6 | 7 => (Op::Sel, vec![T::B, t, t]), 8 => (Op::And, vec![t; 2]), 9 => (Op::Or, vec![t; 2]), 10 | 11 => (Op::Xor, vec![t; 2]),
                12 | 13 => (Op::Add(x), vec![t; 2]), 14 => (Op::Sub(x), vec![t; 2]), 15 | 16 => (Op::Mul(x), vec![t; 2]), 17 => (Op::Div { s }, vec![t; 2]), 18 => (Op::Rem { s }, vec![t; 2]),
                19 => (Op::Shl, vec![t, T::I32]), 20 | 21 => (Op::Shr { s }, vec![t, T::I32]), 22 => (Op::Min { s }, vec![t; 2]), 23 => (Op::Max { s }, vec![t; 2]),
                24 => if t.bits() > 8 { (if s { Op::Sext } else { Op::Zext }, vec![[T::B, T::I8, T::I16, T::I32][self.below(if t == T::I64 { 4 } else if t == T::I32 { 3 } else { 2 })]]) } else { (Op::Trunc, vec![T::I32]) },
                25 => if t.bits() < 64 { (Op::Trunc, vec![T::I64]) } else { (Op::Pack, vec![T::I32; 2]) },
                26 => ([Op::Popc, Op::Clz, Op::Brev][self.below(3)], vec![t]),
                27 => { let (a, b) = (self.number(t), self.number(t)); (Op::Within(a.min(b), a.max(b)), vec![t]) }
                _ => if t == T::I32 { (Op::Sreg([Sr::Tid(0), Sr::Ctaid(1), Sr::Ntid(2), Sr::Nctaid(0), Sr::Lane, Sr::Warp, Sr::LtMask][self.below(7)]), vec![]) } else { (Op::MulHi { s }, vec![t; 2]) },
            }
        };
        let a: Vec<N> = ts.iter().map(|t| self.value(g, all, *t, deep - 1)).collect();
        let n = g.raw(Node { op, ty: t, a: pad(&a) });
        all.push(n);
        n
    }
    fn edge(&mut self, g: &mut Gir, all: &mut Vec<N>, to: B) -> Edge {
        let ts: Vec<T> = g.b[to].p.iter().map(|p| g.ty(*p)).collect();
        Edge { to, a: ts.into_iter().map(|t| self.value(g, all, t, 2)).collect() }
    }
    fn block(&mut self, g: &mut Gir, all: &mut Vec<N>, empty: bool) -> B {
        let b = g.block();
        if !empty { for _ in 0..self.below(4) { let t = self.ty(); let p = g.param(b, t); if !t.float() && self.below(3) == 0 { g.rng[p as usize].1 = self.number(t); } all.push(p); } }
        b
    }
    fn effects(&mut self, g: &mut Gir, all: &mut Vec<N>, b: B) {
        for _ in 0..self.below(4) {
            let a = self.value(g, all, T::I64, 3);
            if self.below(2) == 0 {
                let t = self.ty();
                let n = g.effect(b, Op::Load { sp: Sp::Global, r: 0 }, t, &[a]);
                if !t.float() && self.below(3) == 0 { g.rng[n as usize].1 = self.number(t); }
                all.push(n);
            } else { let t = self.ty(); let v = self.value(g, all, t, 3); g.effect(b, Op::Store { sp: Sp::Shared, r: 1 }, T::None, &[a, v]); }
        }
    }
    /// Text from block `b` on; the block where it ends.
    fn part(&mut self, g: &mut Gir, all: &mut Vec<N>, mut b: B, deep: usize) -> B {
        for _ in 0..1 + self.below(3) {
            self.effects(g, all, b);
            let was = all.len();
            match self.below(if deep == 0 { 1 } else { 5 }) {
                0 => {}
                1 | 2 => {
                    let c = self.value(g, all, T::B, 3);
                    let was = all.len();
                    let (x, y) = (g.block(), g.block());
                    let x2 = if self.below(2) == 0 { x } else { self.part(g, all, x, deep - 1) };
                    let e = self.below(4) == 0;
                    g.b[b].t = Term::Br(c, Edge { to: x, a: vec![] }, Edge { to: y, a: vec![] });
                    let kept = all.split_off(was);
                    let y2 = if self.below(2) == 0 { y } else { self.part(g, all, y, deep - 1) };
                    let other = all.split_off(was);
                    all.extend(&kept);
                    let j = self.block(g, all, e);
                    let p = all.split_off(all.len() - g.b[j].p.len());
                    let t = self.edge(g, all, j);
                    g.b[x2].t = Term::Jump(t);
                    all.truncate(was);
                    all.extend(&other);
                    let t = self.edge(g, all, j);
                    g.b[y2].t = Term::Jump(t);
                    all.truncate(was);
                    all.extend(p);
                    b = j;
                }
                _ => {
                    let was_out = all.len();
                    let h = self.block(g, all, false);
                    let p = all.split_off(was_out);
                    let t = self.edge(g, all, h);
                    g.b[b].t = Term::Jump(t);
                    all.truncate(was_out);
                    all.extend(p);
                    let e = self.part(g, all, h, deep - 1);
                    let c = self.value(g, all, T::B, 3);
                    let out = g.block();
                    let mut t = self.edge(g, all, h);
                    // Some of the parameters stay what they are.
                    for k in 0..t.a.len() { if self.below(3) == 0 { t.a[k] = g.b[h].p[k]; } }
                    g.b[e].t = Term::Br(c, t, Edge { to: out, a: vec![] });
                    b = out;
                }
            }
            let _ = was;
        }
        b
    }
    fn graph(&mut self) -> Gir {
        let mut g = Gir::new("a graph");
        g.group = [32, 4, 1];
        g.args = 64;
        g.reg = vec![Reg { name: "read".into(), still: true }, Reg { name: "shared".into(), still: false }];
        g.obj = vec![Obj { name: "table".into(), sp: Sp::Shared, size: 64, align: 8, init: vec![1, 2, 255] }];
        let b = self.block(&mut g, &mut vec![], true);
        let mut all = vec![];
        for k in 0..4 { let t = TS[1 + self.below(7)]; let a = g.raw(Node { op: Op::Arg(8 * k), ty: T::I64, a: [NO; 3] }); let n = g.effect(b, Op::Load { sp: Sp::Global, r: 0 }, t, &[a]); all.push(n); }
        let e = self.part(&mut g, &mut all, b, 3);
        self.effects(&mut g, &mut all, e);
        g
    }
}
trait Fit { fn fit(self, t: T, u: T, s: bool) -> (Op, Vec<T>); }
/// A comparison gives a truth value; where another type is asked for, a computation of that type stands instead.
impl Fit for (Op, Vec<T>) { fn fit(self, t: T, _: T, s: bool) -> (Op, Vec<T>) { if t == T::B { self } else { (Op::Min { s }, vec![t; 2]) } } }

#[cfg(test)]
mod test {
    use super::*;
    /// No number of the passes leaves its type, whatever the graph: the tests are built with the checks for it.
    #[test]
    fn graphs_that_nobody_wrote() {
        for seed in 0..2000u64 {
            let g = Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1).graph();
            let t = text::write(&g);
            assert_eq!(text::write(&text::read(&t).expect("a graph")), t);
            let g = tidy::tidy_all(g);
            let c = place::cfg(&g);
            place::place(&g, &c);
        }
    }
}
