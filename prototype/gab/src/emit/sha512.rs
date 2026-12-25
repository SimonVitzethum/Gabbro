//! SHA-512 (FIPS 180-4) as generated LLVM helper text, unrolled by this
//! module and pushed once per program. The compression loop streams
//! segments through a 128-byte buffer, so a hash over several parts never
//! copies its data together.
use super::cx::*;

const H: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];
const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

pub fn ensure(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_sha512".into()) {
        cx.helpers.push(sha512_multi("gab_sha512", 1));
    }
    if cx.helper_seen.insert("gab_sha512_2".into()) {
        cx.helpers.push(sha512_multi("gab_sha512_2", 2));
    }
    if cx.helper_seen.insert("gab_sha512_3".into()) {
        cx.helpers.push(sha512_multi("gab_sha512_3", 3));
    }
    if cx.helper_seen.insert("gab_sha512_4".into()) {
        cx.helpers.push(sha512_multi("gab_sha512_4", 4));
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
        self.emit(format!("{lo} = lshr i64 {x}, {n}"));
        self.emit(format!("{hi} = shl i64 {x}, {}", 64 - n));
        self.emit(format!("{out} = or i64 {lo}, {hi}"));
        out
    }
    fn xor2(&mut self, a: &str, b: &str) -> String {
        self.ins(format!("xor i64 {a}, {b}"))
    }
    fn add2(&mut self, a: &str, b: &str) -> String {
        self.ins(format!("add i64 {a}, {b}"))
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
    g.ins(format!("getelementptr [8 x i64], ptr {state}, i64 0, i64 {i}"))
}

fn compress(g: &mut Gen, state: &str, blk: &str) {
    let mut w: Vec<String> = Vec::with_capacity(80);
    for t in 0..16 {
        let mut acc: Option<String> = None;
        for b in 0..8 {
            let addr = g.ins(format!("getelementptr i8, ptr {blk}, i64 {}", t * 8 + b));
            let byte = g.ins(format!("load i8, ptr {addr}"));
            let wide = g.ins(format!("zext i8 {byte} to i64"));
            let shifted = if b == 7 {
                wide
            } else {
                g.ins(format!("shl i64 {wide}, {}", 8 * (7 - b)))
            };
            acc = Some(match acc {
                None => shifted,
                Some(prev) => g.ins(format!("or i64 {prev}, {shifted}")),
            });
        }
        w.push(acc.expect("eight bytes"));
    }
    for t in 16..80 {
        let s0a = g.rotr(&w[t - 15].clone(), 1);
        let s0b = g.rotr(&w[t - 15].clone(), 8);
        let s0c = g.ins(format!("lshr i64 {}, 7", w[t - 15]));
        let s0x = g.xor2(&s0a, &s0b);
        let s0 = g.xor2(&s0x, &s0c);
        let s1a = g.rotr(&w[t - 2].clone(), 19);
        let s1b = g.rotr(&w[t - 2].clone(), 61);
        let s1c = g.ins(format!("lshr i64 {}, 6", w[t - 2]));
        let s1x = g.xor2(&s1a, &s1b);
        let s1 = g.xor2(&s1x, &s1c);
        let v = g.addn(&[w[t - 16].clone(), s0, w[t - 7].clone(), s1]);
        w.push(v);
    }
    let mut v: Vec<String> = (0..8).map(|i| {
        let p = state_ptr(g, state, i);
        g.ins(format!("load i64, ptr {p}"))
    }).collect();
    for t in 0..80 {
        let (a, b, c, d, e, f, gg, h) = (v[0].clone(), v[1].clone(), v[2].clone(), v[3].clone(), v[4].clone(), v[5].clone(), v[6].clone(), v[7].clone());
        let s1a = g.rotr(&e, 14);
        let s1b = g.rotr(&e, 18);
        let s1c = g.rotr(&e, 41);
        let s1 = {
            let x = g.xor2(&s1a, &s1b);
            g.xor2(&x, &s1c)
        };
        let enot = g.ins(format!("xor i64 {e}, -1"));
        let ch1 = g.ins(format!("and i64 {e}, {f}"));
        let ch2 = g.ins(format!("and i64 {enot}, {gg}"));
        let ch = g.xor2(&ch1, &ch2);
        let t1 = g.addn(&[h.clone(), s1, ch, format!("{}", K[t] as i64), w[t].clone()]);
        let s0a = g.rotr(&a, 28);
        let s0b = g.rotr(&a, 34);
        let s0c = g.rotr(&a, 39);
        let s0 = {
            let x = g.xor2(&s0a, &s0b);
            g.xor2(&x, &s0c)
        };
        let m1 = g.ins(format!("and i64 {a}, {b}"));
        let m2 = g.ins(format!("and i64 {a}, {c}"));
        let m3 = g.ins(format!("and i64 {b}, {c}"));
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
        let old = g.ins(format!("load i64, ptr {p}"));
        let sum = g.add2(&old, &v[i]);
        g.emit(format!("store i64 {sum}, ptr {p}"));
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
    let space = g.ins(format!("sub i64 128, {hav}"));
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
    let full = g.ins(format!("icmp eq i64 {nhav}, 128"));
    g.emit(format!("br i1 {full}, label %{comp_bb}, label %{loop_bb}"));
    g.emit(format!("{comp_bb}:"));
    compress(g, state, buf);
    g.emit("store i64 0, ptr ".to_string() + have);
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

fn sha512_multi(name: &str, nseg: usize) -> String {
    let mut g = Gen { lines: vec![], n: 0 };
    let params: Vec<String> = (0..nseg).map(|i| format!("ptr %s{i}, i64 %l{i}")).collect();
    g.lines.push(format!("define void @{name}({segp}, ptr %out) {{", segp = params.join(", ")));
    g.lines.push("entry:".into());
    g.emit("%state = alloca [8 x i64], align 8".into());
    for (i, h) in H.iter().enumerate() {
        let p = state_ptr(&mut g, "%state", i);
        g.emit(format!("store i64 {}, ptr {p}", *h as i64));
    }
    g.emit("%buf = alloca [128 x i8], align 1".into());
    g.emit("%have = alloca i64, align 8".into());
    g.emit("store i64 0, ptr %have".into());
    for i in 0..nseg {
        g.emit(format!("%s{i}_pos = alloca i64, align 8"));
    }
    for i in 0..nseg {
        feed_segment(&mut g, &format!("%s{i}"), &format!("%l{i}"), "%state", "%buf", "%have", &format!("s{i}"));
    }
    g.emit("%tail = alloca [256 x i8], align 1".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %tail, i8 0, i64 256, i1 false)".into());
    let hav = g.ins("load i64, ptr %have".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %tail, ptr %buf, i64 {hav}, i1 false)"));
    let mpos = g.ins(format!("getelementptr i8, ptr %tail, i64 {hav}"));
    g.emit(format!("store i8 128, ptr {mpos}"));
    let total = (0..nseg).fold("%l0".to_string(), |acc, i| {
        if i == 0 { acc } else { g.ins(format!("add i64 {acc}, %l{i}")) }
    });
    // The bit length as a 128-bit value: high word total >> 61, low total << 3.
    let hi = g.ins(format!("lshr i64 {total}, 61"));
    let lo = g.ins(format!("shl i64 {total}, 3"));
    let unders = g.ins(format!("icmp ult i64 {hav}, 112"));
    g.emit(format!("br i1 {unders}, label %pad1, label %pad2"));
    g.emit("pad1:".into());
    for i in 0..8 {
        let part = g.ins(format!("lshr i64 {hi}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 112 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
        let part = g.ins(format!("lshr i64 {lo}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 120 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    compress(&mut g, "%state", "%tail");
    g.emit("br label %paddone".into());
    g.emit("pad2:".into());
    for i in 0..8 {
        let part = g.ins(format!("lshr i64 {hi}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 240 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
        let part = g.ins(format!("lshr i64 {lo}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 248 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    compress(&mut g, "%state", "%tail");
    let second = g.ins("getelementptr i8, ptr %tail, i64 128".into());
    compress(&mut g, "%state", &second);
    g.emit("br label %paddone".into());
    g.emit("paddone:".into());
    for i in 0..8 {
        let p = state_ptr(&mut g, "%state", i);
        let word = g.ins(format!("load i64, ptr {p}"));
        for b in 0..8 {
            let part = if b == 7 { word.clone() } else { g.ins(format!("lshr i64 {word}, {}", 8 * (7 - b))) };
            let byte = g.ins(format!("trunc i64 {part} to i8"));
            let at = g.ins(format!("getelementptr i8, ptr %out, i64 {}", i * 8 + b));
            g.emit(format!("store i8 {byte}, ptr {at}"));
        }
    }
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}
