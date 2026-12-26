//! SHA-256 (FIPS 180-4) and HMAC-SHA-256 (RFC 2104) as LLVM helper text, generated
//! by this module and pushed once per program, per variant actually called: the
//! scalar compression is one outlined noinline function shared by every call site
//! (inlining its unrolled body at each site cost megabytes of IR on the server
//! build). The compression loop streams segments through a 64-byte buffer, so a
//! keyed hash never copies its data together.
use super::cx::*;

const H: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// The one-segment hash and the two compression paths everything else calls.
pub fn ensure_base(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_sha_attr".into()) {
        cx.helpers.push(
            "declare <4 x i32> @llvm.x86.sha256rnds2(<4 x i32>, <4 x i32>, <4 x i32>)\n\
             declare <4 x i32> @llvm.x86.sha256msg1(<4 x i32>, <4 x i32>)\n\
             declare <4 x i32> @llvm.x86.sha256msg2(<4 x i32>, <4 x i32>)\n\
             @gab_sha_fast = global i64 -1, align 8\n\
             attributes #11 = { nounwind \"target-features\"=\"+sha,+ssse3,+sse4.1\" }\n\
             attributes #12 = { noinline nounwind }"
                .into(),
        );
    }
    if cx.helper_seen.insert("gab_sha256_compress_ni".into()) {
        cx.helpers.push(compress_ni_fn());
    }
    if cx.helper_seen.insert("gab_sha256_compress_scalar".into()) {
        cx.helpers.push(compress_scalar_fn());
    }
    if cx.helper_seen.insert("gab_sha256".into()) {
        cx.helpers.push(sha256_multi("gab_sha256", 1));
    }
}

/// HMAC over two data segments (which hashes three: ipad, d1, d2).
pub fn ensure_hmac(cx: &mut Cx) {
    ensure_base(cx);
    if cx.helper_seen.insert("gab_sha256_3".into()) {
        cx.helpers.push(sha256_multi("gab_sha256_3", 3));
    }
    if cx.helper_seen.insert("gab_hmac_sha256".into()) {
        cx.helpers.push(hmac_fn());
    }
}

/// HMAC over three data segments (which hashes four: ipad, d1, d2, d3).
pub fn ensure_hmac3(cx: &mut Cx) {
    ensure_base(cx);
    if cx.helper_seen.insert("gab_sha256_4".into()) {
        cx.helpers.push(sha256_multi("gab_sha256_4", 4));
    }
    if cx.helper_seen.insert("gab_hmac_sha256_3".into()) {
        cx.helpers.push(hmac3_fn());
    }
}

struct Gen {
    lines: Vec<String>,
    n: usize,
}

impl Gen {
    fn fresh(&mut self) -> String {
        self.n += 1;
        format!("%t{}", self.n)
    }
    fn emit(&mut self, s: String) {
        self.lines.push(format!("  {s}"));
    }
    fn ins(&mut self, s: String) -> String {
        let r = self.fresh();
        self.emit(format!("{r} = {s}"));
        r
    }
    fn rotr(&mut self, x: &str, n: u32) -> String {
        let lo = self.fresh();
        let hi = self.fresh();
        let out = self.fresh();
        self.emit(format!("{lo} = lshr i32 {x}, {n}"));
        self.emit(format!("{hi} = shl i32 {x}, {}", 32 - n));
        self.emit(format!("{out} = or i32 {lo}, {hi}"));
        out
    }
    fn xor2(&mut self, a: &str, b: &str) -> String {
        self.ins(format!("xor i32 {a}, {b}"))
    }
    fn add2(&mut self, a: &str, b: &str) -> String {
        self.ins(format!("add i32 {a}, {b}"))
    }
    fn addn(&mut self, xs: &[String]) -> String {
        let mut acc = xs[0].clone();
        for x in &xs[1..] {
            acc = self.add2(&acc, x);
        }
        acc
    }
}

fn state_ptr(g: &mut Gen, state: &str, i: usize) -> String {
    g.ins(format!("getelementptr [8 x i32], ptr {state}, i64 0, i64 {i}"))
}

/// Shuffle a <4 x i32> vector by the lane indices of an SSE shuffle
/// immediate (result lane i takes lane `lanes[i]`).
fn shuf4(g: &mut Gen, v: &str, lanes: [i32; 4]) -> String {
    g.ins(format!(
        "shufflevector <4 x i32> {v}, <4 x i32> {v}, <4 x i32> <i32 {}, i32 {}, i32 {}, i32 {}>",
        lanes[0], lanes[1], lanes[2], lanes[3]
    ))
}

/// The SHA extension compression function: rounds through SHA256RNDS2 with
/// the state held as [B,A,F,E] and [D,C,H,G] lane orders (the forms the
/// instruction consumes and returns), the message schedule through
/// SHA256MSG1/MSG2. Verified lane-for-lane against the scalar path.
fn compress_ni_fn() -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    g.lines.push("define void @gab_sha256_compress_ni(ptr %state, ptr %blk) #11 {".into());
    g.lines.push("entry:".into());
    let s0 = g.ins("load <4 x i32>, ptr %state, align 1".into());
    let sp = g.ins("getelementptr i8, ptr %state, i64 16".into());
    let s1 = g.ins(format!("load <4 x i32>, ptr {sp}, align 1"));
    let tmp = shuf4(&mut g, &s0, [1, 0, 3, 2]);
    let s1sh = shuf4(&mut g, &s1, [3, 2, 1, 0]);
    let mut state0 = g.ins(format!("shufflevector <4 x i32> {s1sh}, <4 x i32> {tmp}, <4 x i32> <i32 2, i32 3, i32 4, i32 5>"));
    let mut state1 = g.ins(format!("shufflevector <4 x i32> {s1sh}, <4 x i32> {tmp}, <4 x i32> <i32 0, i32 1, i32 6, i32 7>"));
    let save0 = state0.clone();
    let save1 = state1.clone();
    let bmask = "<16 x i32> <i32 3, i32 2, i32 1, i32 0, i32 7, i32 6, i32 5, i32 4, i32 11, i32 10, i32 9, i32 8, i32 15, i32 14, i32 13, i32 12>";
    let mut slot: [String; 4] = Default::default();
    for i in 0..4 {
        let at = if i == 0 {
            "%blk".to_string()
        } else {
            g.ins(format!("getelementptr i8, ptr %blk, i64 {}", 16 * i))
        };
        let v = g.ins(format!("load <4 x i32>, ptr {at}, align 1"));
        let vb = g.ins(format!("bitcast <4 x i32> {v} to <16 x i8>"));
        let sh = g.ins(format!("shufflevector <16 x i8> {vb}, <16 x i8> {vb}, {bmask}"));
        slot[i] = g.ins(format!("bitcast <16 x i8> {sh} to <4 x i32>"));
    }
    for gr in 0..16 {
        if gr >= 4 {
            let partials = g.ins(format!(
                "call <4 x i32> @llvm.x86.sha256msg1(<4 x i32> {}, <4 x i32> {})",
                slot[(gr - 4) & 3],
                slot[(gr - 3) & 3]
            ));
            let w7 = g.ins(format!(
                "shufflevector <4 x i32> {}, <4 x i32> {}, <4 x i32> <i32 1, i32 2, i32 3, i32 4>",
                slot[(gr - 2) & 3],
                slot[(gr - 1) & 3]
            ));
            let base = g.ins(format!("add <4 x i32> {partials}, {w7}"));
            slot[gr & 3] = g.ins(format!(
                "call <4 x i32> @llvm.x86.sha256msg2(<4 x i32> {base}, <4 x i32> {})",
                slot[(gr - 1) & 3]
            ));
        }
        let kk = format!(
            "<i32 {}, i32 {}, i32 {}, i32 {}>",
            K[4 * gr] as i32,
            K[4 * gr + 1] as i32,
            K[4 * gr + 2] as i32,
            K[4 * gr + 3] as i32
        );
        let t = g.ins(format!("add <4 x i32> {}, {kk}", slot[gr & 3]));
        state1 = g.ins(format!("call <4 x i32> @llvm.x86.sha256rnds2(<4 x i32> {state1}, <4 x i32> {state0}, <4 x i32> {t})"));
        let t2 = shuf4(&mut g, &t, [2, 3, 0, 1]);
        state0 = g.ins(format!("call <4 x i32> @llvm.x86.sha256rnds2(<4 x i32> {state0}, <4 x i32> {state1}, <4 x i32> {t2})"));
    }
    let state0 = g.ins(format!("add <4 x i32> {state0}, {save0}"));
    let state1 = g.ins(format!("add <4 x i32> {state1}, {save1}"));
    let tmp = shuf4(&mut g, &state0, [1, 0, 3, 2]);
    let s1sh = shuf4(&mut g, &state1, [3, 2, 1, 0]);
    let abcd = g.ins(format!("shufflevector <4 x i32> {tmp}, <4 x i32> {s1sh}, <4 x i32> <i32 2, i32 3, i32 4, i32 5>"));
    let efgh = g.ins(format!("shufflevector <4 x i32> {tmp}, <4 x i32> {s1sh}, <4 x i32> <i32 0, i32 1, i32 6, i32 7>"));
    g.emit(format!("store <4 x i32> {abcd}, ptr %state, align 1"));
    let sp = g.ins("getelementptr i8, ptr %state, i64 16".into());
    g.emit(format!("store <4 x i32> {efgh}, ptr {sp}, align 1"));
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

/// Probe the SHA extension (leaf 7 EBX bit 29) with SSE3/SSSE3/SSE4.1 (leaf
/// 1 ECX bits 0/9/19) by CPUID, cached in @gab_sha_fast: store 1 or 0 into
/// the %shafast i64 alloca of the enclosing function.
fn compute_sha_fast(g: &mut Gen) {
    let fc = g.ins("load atomic i64, ptr @gab_sha_fast acquire, align 8".into());
    let known = g.ins(format!("icmp ne i64 {fc}, -1"));
    g.emit(format!("br i1 {known}, label %shave, label %shanext"));
    g.emit("shave:".into());
    g.emit(format!("store i64 {fc}, ptr %shafast"));
    g.emit("br label %shadone".into());
    g.emit("shanext:".into());
    let cpuid = |g: &mut Gen, leaf: i32| -> [String; 4] {
        let r = g.ins(format!(
            "call {{ i32, i32, i32, i32 }} asm \"  xchgq  %rbx,${{1:q}}\\0A  cpuid\\0A  xchgq  %rbx,${{1:q}}\", \"={{ax}},=r,={{cx}},={{dx}},0,2,~{{dirflag}},~{{fpsr}},~{{flags}}\"(i32 {leaf}, i32 0)"
        ));
        [
            g.ins(format!("extractvalue {{ i32, i32, i32, i32 }} {r}, 0")),
            g.ins(format!("extractvalue {{ i32, i32, i32, i32 }} {r}, 1")),
            g.ins(format!("extractvalue {{ i32, i32, i32, i32 }} {r}, 2")),
            g.ins(format!("extractvalue {{ i32, i32, i32, i32 }} {r}, 3")),
        ]
    };
    let maxleaf = cpuid(g, 0)[0].clone();
    let has7 = g.ins(format!("icmp uge i32 {maxleaf}, 7"));
    g.emit(format!("br i1 {has7}, label %sha7, label %shamiss"));
    g.emit("sha7:".into());
    let c1 = cpuid(g, 1);
    let c7 = cpuid(g, 7);
    let bit = |g: &mut Gen, v: &str, b: i32| -> String {
        let a = g.ins(format!("and i32 {v}, {}", 1 << b));
        g.ins(format!("icmp ne i32 {a}, 0"))
    };
    let mut all = bit(g, &c1[2], 0);
    for b in [bit(g, &c1[2], 9), bit(g, &c1[2], 19), bit(g, &c7[1], 29)] {
        all = g.ins(format!("and i1 {all}, {b}"));
    }
    g.emit(format!("br i1 {all}, label %shahit, label %shamiss"));
    g.emit("shahit:".into());
    g.emit("store i64 1, ptr %shafast".into());
    g.emit("store atomic i64 1, ptr @gab_sha_fast release, align 8".into());
    g.emit("br label %shadone".into());
    g.emit("shamiss:".into());
    g.emit("store i64 0, ptr %shafast".into());
    g.emit("store atomic i64 0, ptr @gab_sha_fast release, align 8".into());
    g.emit("br label %shadone".into());
    g.emit("shadone:".into());
}

/// One compression: the SHA extension path when probed present, else the
/// scalar body below. %shafast is probed once at function entry.
fn compress(g: &mut Gen, state: &str, blk: &str, tag: &str) {
    let flag = g.ins("load i64, ptr %shafast".into());
    let isfast = g.ins(format!("icmp ne i64 {flag}, 0"));
    g.emit(format!("br i1 {isfast}, label %{tag}ni, label %{tag}sc"));
    g.emit(format!("{tag}ni:"));
    g.emit(format!("call void @gab_sha256_compress_ni(ptr {state}, ptr {blk})"));
    g.emit(format!("br label %{tag}done"));
    g.emit(format!("{tag}sc:"));
    g.emit(format!("call void @gab_sha256_compress_scalar(ptr {state}, ptr {blk})"));
    g.emit(format!("br label %{tag}done"));
    g.emit(format!("{tag}done:"));
}

/// The scalar compression as one outlined function (#12: noinline), called
/// from every site that branches to it; inlining its unrolled body at each
/// site duplicated ~3,600 lines per site into the module.
fn compress_scalar_fn() -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    g.lines.push("define void @gab_sha256_compress_scalar(ptr %state, ptr %blk) #12 {".into());
    g.lines.push("entry:".into());
    compress_scalar(&mut g, "%state", "%blk");
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn compress_scalar(g: &mut Gen, state: &str, blk: &str) {
    let mut w: Vec<String> = Vec::with_capacity(64);
    for t in 0..16 {
        let mut acc: Option<String> = None;
        for b in 0..4 {
            let addr = g.ins(format!("getelementptr i8, ptr {blk}, i64 {}", t * 4 + b));
            let byte = g.ins(format!("load i8, ptr {addr}"));
            let wide = g.ins(format!("zext i8 {byte} to i32"));
            let shifted = if b == 3 {
                wide
            } else {
                g.ins(format!("shl i32 {wide}, {}", 8 * (3 - b)))
            };
            acc = Some(match acc {
                None => shifted,
                Some(prev) => g.ins(format!("or i32 {prev}, {shifted}")),
            });
        }
        w.push(acc.expect("four bytes"));
    }
    for t in 16..64 {
        let s0a = g.rotr(&w[t - 15].clone(), 7);
        let s0b = g.rotr(&w[t - 15].clone(), 18);
        let s0c = g.ins(format!("lshr i32 {}, 3", w[t - 15]));
        let s0x = g.xor2(&s0a, &s0b);
        let s0 = g.xor2(&s0x, &s0c);
        let s1a = g.rotr(&w[t - 2].clone(), 17);
        let s1b = g.rotr(&w[t - 2].clone(), 19);
        let s1c = g.ins(format!("lshr i32 {}, 10", w[t - 2]));
        let s1x = g.xor2(&s1a, &s1b);
        let s1 = g.xor2(&s1x, &s1c);
        let v = g.addn(&[w[t - 16].clone(), s0, w[t - 7].clone(), s1]);
        w.push(v);
    }
    let mut v: Vec<String> = (0..8).map(|i| {
        let p = state_ptr(g, state, i);
        g.ins(format!("load i32, ptr {p}"))
    }).collect();
    for t in 0..64 {
        let (a, b, c, d, e, f, gg, h) = (v[0].clone(), v[1].clone(), v[2].clone(), v[3].clone(), v[4].clone(), v[5].clone(), v[6].clone(), v[7].clone());
        let s1a = g.rotr(&e, 6);
        let s1b = g.rotr(&e, 11);
        let s1c = g.rotr(&e, 25);
        let s1 = {
            let x = g.xor2(&s1a, &s1b);
            g.xor2(&x, &s1c)
        };
        let enot = g.ins(format!("xor i32 {e}, -1"));
        let ch1 = g.ins(format!("and i32 {e}, {f}"));
        let ch2 = g.ins(format!("and i32 {enot}, {gg}"));
        let ch = g.xor2(&ch1, &ch2);
        let t1 = g.addn(&[h.clone(), s1, ch, format!("{}", K[t] as i32), w[t].clone()]);
        let s0a = g.rotr(&a, 2);
        let s0b = g.rotr(&a, 13);
        let s0c = g.rotr(&a, 22);
        let s0 = {
            let x = g.xor2(&s0a, &s0b);
            g.xor2(&x, &s0c)
        };
        let m1 = g.ins(format!("and i32 {a}, {b}"));
        let m2 = g.ins(format!("and i32 {a}, {c}"));
        let m3 = g.ins(format!("and i32 {b}, {c}"));
        let maj = {
            let x = g.xor2(&m1, &m2);
            g.xor2(&x, &m3)
        };
        let t2 = g.add2(&s0, &maj);
        let nd = g.add2(&d, &t1);
        v = vec![g.add2(&t1, &t2), a, b, c, nd, e, f, gg];
    }
    for i in 0..8 {
        let p = state_ptr(g, state, i);
        let old = g.ins(format!("load i32, ptr {p}"));
        let sum = g.add2(&old, &v[i]);
        g.emit(format!("store i32 {sum}, ptr {p}"));
    }
}

fn feed_segment(g: &mut Gen, seg: &str, seglen: &str, state: &str, buf: &str, have: &str, tag: &str) {
    let pos = format!("%{tag}_pos");
    let loop_bb = format!("{tag}loop");
    let body_bb = format!("{tag}body");
    let comp_bb = format!("{tag}comp");
    let done_bb = format!("{tag}done");
    g.emit(format!("store i64 0, ptr {pos}"));
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{loop_bb}:"));
    let p = g.ins(format!("load i64, ptr {pos}"));
    let more = g.ins(format!("icmp ult i64 {p}, {seglen}"));
    g.emit(format!("br i1 {more}, label %{body_bb}, label %{done_bb}"));
    g.emit(format!("{body_bb}:"));
    let hav = g.ins(format!("load i64, ptr {have}"));
    let space = g.ins(format!("sub i64 64, {hav}"));
    let left = g.ins(format!("sub i64 {seglen}, {p}"));
    let take_le = g.ins(format!("icmp ule i64 {space}, {left}"));
    let take = g.ins(format!("select i1 {take_le}, i64 {space}, i64 {left}"));
    let dst = g.ins(format!("getelementptr i8, ptr {buf}, i64 {hav}"));
    let src = g.ins(format!("getelementptr i8, ptr {seg}, i64 {p}"));
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 {take}, i1 false)"));
    let nhav = g.ins(format!("add i64 {hav}, {take}"));
    g.emit(format!("store i64 {nhav}, ptr {have}"));
    let npos = g.ins(format!("add i64 {p}, {take}"));
    g.emit(format!("store i64 {npos}, ptr {pos}"));
    let full = g.ins(format!("icmp eq i64 {nhav}, 64"));
    g.emit(format!("br i1 {full}, label %{comp_bb}, label %{loop_bb}"));
    g.emit(format!("{comp_bb}:"));
    compress(g, state, buf, &format!("{tag}c"));
    g.emit("store i64 0, ptr ".to_string() + have);
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

fn sha256_multi(name: &str, nseg: usize) -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    let params: Vec<String> = (0..nseg).map(|i| format!("ptr %s{i}, i64 %l{i}")).collect();
    g.lines.push(format!("define void @{name}({segp}, ptr %out) {{", segp = params.join(", ")));
    g.lines.push("entry:".into());
    g.emit("%state = alloca [8 x i32], align 4".into());
    for (i, h) in H.iter().enumerate() {
        let p = state_ptr(&mut g, "%state", i);
        g.emit(format!("store i32 {}, ptr {p}", *h as i32));
    }
    g.emit("%buf = alloca [64 x i8], align 1".into());
    g.emit("%have = alloca i64, align 8".into());
    g.emit("store i64 0, ptr %have".into());
    g.emit("%shafast = alloca i64, align 8".into());
    compute_sha_fast(&mut g);
    for i in 0..nseg {
        g.emit(format!("%s{i}_pos = alloca i64, align 8"));
    }
    for i in 0..nseg {
        feed_segment(&mut g, &format!("%s{i}"), &format!("%l{i}"), "%state", "%buf", "%have", &format!("s{i}"));
    }
    g.emit("%tail = alloca [128 x i8], align 1".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %tail, i8 0, i64 128, i1 false)".into());
    let hav = g.ins("load i64, ptr %have".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %tail, ptr %buf, i64 {hav}, i1 false)"));
    let mpos = g.ins(format!("getelementptr i8, ptr %tail, i64 {hav}"));
    g.emit(format!("store i8 128, ptr {mpos}"));
    let total = (0..nseg).fold("%l0".to_string(), |acc, i| {
        if i == 0 { acc } else { g.ins(format!("add i64 {acc}, %l{i}")) }
    });
    let bits = g.ins(format!("shl i64 {total}, 3"));
    let unders = g.ins(format!("icmp ult i64 {hav}, 56"));
    g.emit(format!("br i1 {unders}, label %pad1, label %pad2"));
    g.emit("pad1:".into());
    for i in 0..8 {
        let part = g.ins(format!("lshr i64 {bits}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 56 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    compress(&mut g, "%state", "%tail", "pd1");
    g.emit("br label %paddone".into());
    g.emit("pad2:".into());
    for i in 0..8 {
        let part = g.ins(format!("lshr i64 {bits}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 120 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    compress(&mut g, "%state", "%tail", "pd2a");
    let second = g.ins("getelementptr i8, ptr %tail, i64 64".into());
    compress(&mut g, "%state", &second, "pd2b");
    g.emit("br label %paddone".into());
    g.emit("paddone:".into());
    for i in 0..8 {
        let p = state_ptr(&mut g, "%state", i);
        let word = g.ins(format!("load i32, ptr {p}"));
        for b in 0..4 {
            let part = if b == 3 { word.clone() } else { g.ins(format!("lshr i32 {word}, {}", 8 * (3 - b))) };
            let byte = g.ins(format!("trunc i32 {part} to i8"));
            let at = g.ins(format!("getelementptr i8, ptr %out, i64 {}", i * 4 + b));
            g.emit(format!("store i8 {byte}, ptr {at}"));
        }
    }
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn hmac_fn() -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    g.lines.push("define void @gab_hmac_sha256(ptr %key, i64 %klen, ptr %d1, i64 %l1, ptr %d2, i64 %l2, ptr %out) {".into());
    g.lines.push("entry:".into());
    g.emit("%kbuf = alloca [64 x i8], align 1".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %kbuf, i8 0, i64 64, i1 false)".into());
    g.emit("%kh = alloca [32 x i8], align 1".into());
    g.emit("%over = icmp ugt i64 %klen, 64".into());
    g.emit("br i1 %over, label %hashkey, label %prep".into());
    g.emit("hashkey:".into());
    g.emit("call void @gab_sha256(ptr %key, i64 %klen, ptr %kh)".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %kbuf, ptr %kh, i64 32, i1 false)".into());
    g.emit("br label %prep".into());
    g.emit("prep:".into());
    let short = g.ins("icmp ule i64 %klen, 64".into());
    let take = g.ins(format!("select i1 {short}, i64 %klen, i64 32"));
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %kbuf, ptr %key, i64 {take}, i1 false)"));
    g.emit("%ipad = alloca [64 x i8], align 1".into());
    g.emit("%opad = alloca [64 x i8], align 1".into());
    for i in 0..64 {
        let at = g.ins(format!("getelementptr i8, ptr %kbuf, i64 {i}"));
        let byte = g.ins(format!("load i8, ptr {at}"));
        let x = g.ins(format!("xor i8 {byte}, 54"));
        let y = g.ins(format!("xor i8 {byte}, 92"));
        let pa = g.ins(format!("getelementptr i8, ptr %ipad, i64 {i}"));
        let pb = g.ins(format!("getelementptr i8, ptr %opad, i64 {i}"));
        g.emit(format!("store i8 {x}, ptr {pa}"));
        g.emit(format!("store i8 {y}, ptr {pb}"));
    }
    g.emit("%inner = alloca [32 x i8], align 1".into());
    g.emit("call void @gab_sha256_3(ptr %ipad, i64 64, ptr %d1, i64 %l1, ptr %d2, i64 %l2, ptr %inner)".into());
    g.emit("%obuf = alloca [96 x i8], align 1".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %obuf, ptr %opad, i64 64, i1 false)".into());
    let tail = g.ins("getelementptr i8, ptr %obuf, i64 64".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {tail}, ptr %inner, i64 32, i1 false)"));
    g.emit("call void @gab_sha256(ptr %obuf, i64 96, ptr %out)".into());
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

/// HMAC over three data segments: the padded key block, then the segments in order.
fn hmac3_fn() -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    g.lines.push("define void @gab_hmac_sha256_3(ptr %key, i64 %klen, ptr %d1, i64 %l1, ptr %d2, i64 %l2, ptr %d3, i64 %l3, ptr %out) {".into());
    g.lines.push("entry:".into());
    g.emit("%kbuf = alloca [64 x i8], align 1".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %kbuf, i8 0, i64 64, i1 false)".into());
    g.emit("%kh = alloca [32 x i8], align 1".into());
    g.emit("%over = icmp ugt i64 %klen, 64".into());
    g.emit("br i1 %over, label %hashkey, label %prep".into());
    g.emit("hashkey:".into());
    g.emit("call void @gab_sha256(ptr %key, i64 %klen, ptr %kh)".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %kbuf, ptr %kh, i64 32, i1 false)".into());
    g.emit("br label %prep".into());
    g.emit("prep:".into());
    let short = g.ins("icmp ule i64 %klen, 64".into());
    let take = g.ins(format!("select i1 {short}, i64 %klen, i64 32"));
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %kbuf, ptr %key, i64 {take}, i1 false)"));
    g.emit("%ipad = alloca [64 x i8], align 1".into());
    g.emit("%opad = alloca [64 x i8], align 1".into());
    for i in 0..64 {
        let at = g.ins(format!("getelementptr i8, ptr %kbuf, i64 {i}"));
        let byte = g.ins(format!("load i8, ptr {at}"));
        let x = g.ins(format!("xor i8 {byte}, 54"));
        let y = g.ins(format!("xor i8 {byte}, 92"));
        let pa = g.ins(format!("getelementptr i8, ptr %ipad, i64 {i}"));
        let pb = g.ins(format!("getelementptr i8, ptr %opad, i64 {i}"));
        g.emit(format!("store i8 {x}, ptr {pa}"));
        g.emit(format!("store i8 {y}, ptr {pb}"));
    }
    g.emit("%inner = alloca [32 x i8], align 1".into());
    g.emit("call void @gab_sha256_4(ptr %ipad, i64 64, ptr %d1, i64 %l1, ptr %d2, i64 %l2, ptr %d3, i64 %l3, ptr %inner)".into());
    g.emit("%obuf = alloca [96 x i8], align 1".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %obuf, ptr %opad, i64 64, i1 false)".into());
    let tail = g.ins("getelementptr i8, ptr %obuf, i64 64".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {tail}, ptr %inner, i64 32, i1 false)"));
    g.emit("call void @gab_sha256(ptr %obuf, i64 96, ptr %out)".into());
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}
