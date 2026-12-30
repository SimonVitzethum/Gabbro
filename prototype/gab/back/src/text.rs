//! A graph as lines of words, for the compiler that is written in Gabbro: what one side writes the other one reads, and
//! two graphs are the same when their texts are.
use crate::gir::*;
use crate::place::Cfg;
use std::fmt::Write;

const TYPES: [(T, &str); 9] = [(T::B, "i1"), (T::I8, "i8"), (T::I16, "i16"), (T::I32, "i32"), (T::I64, "i64"), (T::F16, "f16"), (T::F32, "f32"), (T::F64, "f64"), (T::None, "none")];
const X3: [X; 3] = [X::Wraps, X::U, X::S];
const R4: [Rnd; 4] = [Rnd::Near, Rnd::Down, Rnd::Up, Rnd::Zero];
const S3: [Sp; 3] = [Sp::Global, Sp::Shared, Sp::Private];
const F6: [Fn1; 6] = [Fn1::Rcp, Fn1::Rsq, Fn1::Sin, Fn1::Cos, Fn1::Exp2, Fn1::Log2];
const A9: [At; 9] = [At::Add, At::Min, At::Max, At::SMin, At::SMax, At::And, At::Or, At::Xor, At::Xchg];
fn at<V: PartialEq>(all: &[V], v: &V) -> u64 { all.iter().position(|x| x == v).unwrap() as u64 }

fn words(op: Op) -> (&'static str, Vec<u64>) {
    let s = |s: bool| vec![s as u64];
    match op {
        Op::Const(v) => ("const", vec![v]), Op::Param(k) => ("param", vec![k as u64]),
        Op::Add(x) => ("add", vec![at(&X3, &x)]), Op::Sub(x) => ("sub", vec![at(&X3, &x)]), Op::Mul(x) => ("mul", vec![at(&X3, &x)]),
        Op::MulHi { s: k } => ("mulhi", s(k)), Op::Div { s: k } => ("div", s(k)), Op::Rem { s: k } => ("rem", s(k)),
        Op::And => ("and", vec![]), Op::Or => ("or", vec![]), Op::Xor => ("xor", vec![]), Op::Shl => ("shl", vec![]), Op::Shr { s: k } => ("shr", s(k)),
        Op::Min { s: k } => ("min", s(k)), Op::Max { s: k } => ("max", s(k)), Op::Eq => ("eq", vec![]), Op::Lt { s: k } => ("lt", s(k)),
        Op::Sel => ("sel", vec![]), Op::Zext => ("zext", vec![]), Op::Sext => ("sext", vec![]), Op::Trunc => ("trunc", vec![]),
        Op::Popc => ("popc", vec![]), Op::Clz => ("clz", vec![]), Op::Brev => ("brev", vec![]),
        Op::Fadd(r) => ("fadd", vec![at(&R4, &r)]), Op::Fmul(r) => ("fmul", vec![at(&R4, &r)]), Op::Fdiv(r) => ("fdiv", vec![at(&R4, &r)]),
        Op::Fma(r) => ("fma", vec![at(&R4, &r)]), Op::Fsqrt(r) => ("fsqrt", vec![at(&R4, &r)]),
        Op::Fneg => ("fneg", vec![]), Op::Fabs => ("fabs", vec![]), Op::Fmin => ("fmin", vec![]), Op::Fmax => ("fmax", vec![]),
        Op::Feq => ("feq", vec![]), Op::Flt => ("flt", vec![]), Op::Fle => ("fle", vec![]),
        Op::Fcvt(r) => ("fcvt", vec![at(&R4, &r)]), Op::F2i { s, r } => ("f2i", vec![s as u64, at(&R4, &r)]), Op::I2f { s, r } => ("i2f", vec![s as u64, at(&R4, &r)]),
        Op::Frnd(r) => ("frnd", vec![at(&R4, &r)]), Op::Bits => ("bits", vec![]), Op::Approx(f) => ("approx", vec![at(&F6, &f)]),
        Op::Sreg(r) => ("sreg", match r { Sr::Tid(k) => vec![0, k as u64], Sr::Ctaid(k) => vec![1, k as u64], Sr::Ntid(k) => vec![2, k as u64], Sr::Nctaid(k) => vec![3, k as u64], Sr::Lane => vec![4, 0], Sr::Warp => vec![5, 0], Sr::LtMask => vec![6, 0] }),
        Op::Arg(k) => ("arg", vec![k as u64]), Op::Sym(k) => ("sym", vec![k as u64]), Op::Frame(k) => ("frame", vec![k as u64]),
        Op::Pack => ("pack", vec![]), Op::Within(a, b) => ("within", vec![a, b]),
        Op::Load { sp, r } => ("load", vec![at(&S3, &sp), r as u64]), Op::Store { sp, r } => ("store", vec![at(&S3, &sp), r as u64]),
        Op::ALoad { sp } => ("aload", vec![at(&S3, &sp)]), Op::AStore { sp } => ("astore", vec![at(&S3, &sp)]),
        Op::Atom { sp, op } => ("atom", vec![at(&S3, &sp), at(&A9, &op)]), Op::Cas { sp } => ("cas", vec![at(&S3, &sp)]),
        Op::Meet { warp } => ("meet", s(warp)), Op::Fence { sys } => ("fence", s(sys)),
        Op::Ballot => ("ballot", vec![]), Op::Shuffle => ("shuffle", vec![]), Op::Same => ("same", vec![]), Op::Trap => ("trap", vec![]),
    }
}

fn op_of(w: &str) -> Option<Op> {
    let mut p = w.split(':');
    let name = p.next()?;
    let v: Vec<u64> = p.map(|x| x.parse().ok()).collect::<Option<_>>()?;
    let k = |i: usize| v.get(i).copied();
    let s = || k(0).map(|x| x != 0);
    let x = || X3.get(k(0)? as usize).copied();
    let r = |i: usize| R4.get(k(i)? as usize).copied();
    let sp = || S3.get(k(0)? as usize).copied();
    Some(match name {
        "const" => Op::Const(k(0)?), "param" => Op::Param(k(0)? as u32), "add" => Op::Add(x()?), "sub" => Op::Sub(x()?), "mul" => Op::Mul(x()?),
        "mulhi" => Op::MulHi { s: s()? }, "div" => Op::Div { s: s()? }, "rem" => Op::Rem { s: s()? }, "and" => Op::And, "or" => Op::Or, "xor" => Op::Xor,
        "shl" => Op::Shl, "shr" => Op::Shr { s: s()? }, "min" => Op::Min { s: s()? }, "max" => Op::Max { s: s()? }, "eq" => Op::Eq, "lt" => Op::Lt { s: s()? },
        "sel" => Op::Sel, "zext" => Op::Zext, "sext" => Op::Sext, "trunc" => Op::Trunc, "popc" => Op::Popc, "clz" => Op::Clz, "brev" => Op::Brev,
        "fadd" => Op::Fadd(r(0)?), "fmul" => Op::Fmul(r(0)?), "fdiv" => Op::Fdiv(r(0)?), "fma" => Op::Fma(r(0)?), "fsqrt" => Op::Fsqrt(r(0)?),
        "fneg" => Op::Fneg, "fabs" => Op::Fabs, "fmin" => Op::Fmin, "fmax" => Op::Fmax, "feq" => Op::Feq, "flt" => Op::Flt, "fle" => Op::Fle,
        "fcvt" => Op::Fcvt(r(0)?), "f2i" => Op::F2i { s: s()?, r: r(1)? }, "i2f" => Op::I2f { s: s()?, r: r(1)? }, "frnd" => Op::Frnd(r(0)?), "bits" => Op::Bits,
        "approx" => Op::Approx(*F6.get(k(0)? as usize)?),
        "sreg" => { let d = k(1)? as u8; Op::Sreg(match k(0)? { 0 => Sr::Tid(d), 1 => Sr::Ctaid(d), 2 => Sr::Ntid(d), 3 => Sr::Nctaid(d), 4 => Sr::Lane, 5 => Sr::Warp, 6 => Sr::LtMask, _ => return None }) }
        "arg" => Op::Arg(k(0)? as u32), "sym" => Op::Sym(k(0)? as u32), "frame" => Op::Frame(k(0)? as u32), "pack" => Op::Pack, "within" => Op::Within(k(0)?, k(1)?),
        "load" => Op::Load { sp: sp()?, r: k(1)? as u32 }, "store" => Op::Store { sp: sp()?, r: k(1)? as u32 }, "aload" => Op::ALoad { sp: sp()? }, "astore" => Op::AStore { sp: sp()? },
        "atom" => Op::Atom { sp: sp()?, op: *A9.get(k(1)? as usize)? }, "cas" => Op::Cas { sp: sp()? }, "meet" => Op::Meet { warp: s()? }, "fence" => Op::Fence { sys: s()? },
        "ballot" => Op::Ballot, "shuffle" => Op::Shuffle, "same" => Op::Same, "trap" => Op::Trap,
        _ => return None,
    })
}

fn one<V: Copy + Into<u64>>(o: &mut String, v: V, none: u64) { let v: u64 = v.into(); if v == none { *o += " -"; } else { write!(o, " {v}").unwrap(); } }

pub fn write(g: &Gir) -> String {
    let mut o = format!("gir {} {} {} {} {} {}\n", g.args, g.frame, g.group[0], g.group[1], g.group[2], g.name);
    for x in &g.obj {
        write!(o, "object {} {} {} ", at(&S3, &x.sp), x.size, x.align).unwrap();
        if x.init.is_empty() { o += "-"; }
        for b in &x.init { write!(o, "{b:02x}").unwrap(); }
        writeln!(o, " {}", x.name).unwrap();
    }
    for r in &g.reg { writeln!(o, "region {} {}", r.still as u8, r.name).unwrap(); }
    for (r, at, most) in &g.extents { writeln!(o, "extent {r} {at} {most}").unwrap(); }
    for n in 0..g.n.len() {
        let nd = g.n[n];
        let (w, v) = words(nd.op);
        o += "node ";
        o += w;
        for v in v { write!(o, ":{v}").unwrap(); }
        write!(o, " {} {} {} {} {}", TYPES[at(&TYPES.map(|t| t.0), &nd.ty) as usize].1, g.rng[n].0, g.rng[n].1, g.total[n] as u8, g.low_zero(n as N)).unwrap();
        for a in nd.a { one(&mut o, a, NO as u64); }
        o += "\n";
    }
    for b in &g.b {
        write!(o, "block {}", b.p.len()).unwrap();
        for p in &b.p { one(&mut o, *p, NO as u64); }
        write!(o, " {}", b.i.len()).unwrap();
        for p in &b.i { one(&mut o, *p, NO as u64); }
        match &b.t { Term::Ret => o += " ret", Term::Jump(_) => o += " jump", Term::Br(c, ..) => write!(o, " if {c}").unwrap() }
        for e in b.t.edges() { write!(o, " {} {}", e.to, e.a.len()).unwrap(); for a in &e.a { one(&mut o, *a, NO as u64); } }
        o += "\n";
    }
    o
}

/// The graph of a text that `write` made.
pub fn read(text: &str) -> Option<Gir> {
    let mut g = Gir::new("");
    for l in text.lines() {
        let mut w = l.split(' ');
        let num = |x: &str| -> Option<u64> { if x == "-" { Some(NO as u64) } else { x.parse().ok() } };
        match w.next()? {
            "gir" => { let v: Vec<u32> = w.by_ref().take(5).map(|x| x.parse().ok()).collect::<Option<_>>()?; (g.args, g.frame, g.group) = (v[0], v[1], [v[2], v[3], v[4]]); g.name = w.collect::<Vec<_>>().join(" "); }
            "object" => {
                let (sp, size, align) = (S3[num(w.next()?)? as usize], num(w.next()?)? as u32, num(w.next()?)? as u32);
                let h = w.next()?;
                let init = if h == "-" { vec![] } else { (0..h.len() / 2).map(|k| u8::from_str_radix(&h[2 * k..2 * k + 2], 16).ok()).collect::<Option<_>>()? };
                g.obj.push(Obj { name: w.collect::<Vec<_>>().join(" "), sp, size, align, init });
            }
            "region" => { let still = num(w.next()?)? != 0; g.reg.push(Reg { still, name: w.collect::<Vec<_>>().join(" ") }); }
            "extent" => { let r = num(w.next()?)? as u32; let at = num(w.next()?)? as u32; g.extents.push((r, at, num(w.next()?)?)); }
            "node" => {
                let op = op_of(w.next()?)?;
                let t = w.next()?;
                let ty = TYPES.iter().find(|x| x.1 == t)?.0;
                let v: Vec<u64> = w.map(num).collect::<Option<_>>()?;
                let n = g.raw(Node { op, ty, a: [v[4] as N, v[5] as N, v[6] as N] });
                g.rng[n as usize] = (v[0], v[1]);
                g.total[n as usize] = v[2] != 0;
                g.set_low_zero(n, v[3] as u8);
            }
            "block" => {
                let k = num(w.next()?)? as usize;
                let p = w.by_ref().take(k).map(|x| Some(num(x)? as N)).collect::<Option<Vec<_>>>()?;
                let k = num(w.next()?)? as usize;
                let i = w.by_ref().take(k).map(|x| Some(num(x)? as N)).collect::<Option<Vec<_>>>()?;
                let end = w.next()?;
                let c = if end == "if" { num(w.next()?)? as N } else { NO };
                let mut edge = || -> Option<Edge> { let to = num(w.next()?)? as B; let k = num(w.next()?)? as usize; Some(Edge { to, a: w.by_ref().take(k).map(|x| Some(num(x)? as N)).collect::<Option<_>>()? }) };
                let t = match end { "ret" => Term::Ret, "jump" => Term::Jump(edge()?), "if" => { let x = edge()?; Term::Br(c, x, edge()?) } _ => return None };
                g.b.push(Blk { p, i, t });
            }
            _ => return None,
        }
    }
    Some(g)
}

/// The skeleton of the graph as `place` sees it, and the nodes of each block in their order.
pub fn placed(c: &Cfg, at: &[Vec<N>]) -> String {
    let mut o = String::from("order");
    for b in &c.rpo { write!(o, " {b}").unwrap(); }
    o += "\n";
    for b in 0..at.len() {
        write!(o, "at {b}").unwrap();
        // Of a block that nothing reaches nothing is known.
        if c.pos[b] == usize::MAX { o += " -\n"; continue; }
        write!(o, " {} {} {}", c.idom[b], c.depth[b], c.ldepth[b]).unwrap();
        for x in [c.join[b], c.head[b], c.outer[b]] { match x { None => o += " -", Some(x) => write!(o, " {x}").unwrap() } }
        o += " :";
        for n in &at[b] { write!(o, " {n}").unwrap(); }
        o += "\n";
    }
    o
}
