//! SHA-256 (FIPS 180-4) and HMAC-SHA-256 (RFC 2104) as LLVM helper text, generated
//! unrolled by this module and pushed once per program. The compression loop streams
//! segments through a 64-byte buffer, so a keyed hash never copies its data together.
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

pub fn ensure(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_sha256".into()) {
        cx.helpers.push(sha256_multi("gab_sha256", 1));
    }
    if cx.helper_seen.insert("gab_sha256_3".into()) {
        cx.helpers.push(sha256_multi("gab_sha256_3", 3));
    }
    if cx.helper_seen.insert("gab_sha256_4".into()) {
        cx.helpers.push(sha256_multi("gab_sha256_4", 4));
    }
    if cx.helper_seen.insert("gab_hmac_sha256".into()) {
        cx.helpers.push(hmac_fn());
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

fn compress(g: &mut Gen, state: &str, blk: &str) {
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
    compress(g, state, buf);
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
    compress(&mut g, "%state", "%tail");
    g.emit("br label %paddone".into());
    g.emit("pad2:".into());
    for i in 0..8 {
        let part = g.ins(format!("lshr i64 {bits}, {}", 56 - 8 * i));
        let byte = g.ins(format!("trunc i64 {part} to i8"));
        let at = g.ins(format!("getelementptr i8, ptr %tail, i64 {}", 120 + i));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    compress(&mut g, "%state", "%tail");
    let second = g.ins("getelementptr i8, ptr %tail, i64 64".into());
    compress(&mut g, "%state", &second);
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
