//! AES-GCM (NIST SP 800-38D) encryption and decryption as generated LLVM helper
//! text: AES-CTR under the AES instructions, GHASH by carryless multiplication
//! folded through x^128 = x^7 + x^2 + x + 1. Nonces are 12 bytes (the Sealing
//! algorithms of SYNTAX.md 13 all use 12).
use super::aead::{ensure as aes_ensure, Gen};
use super::cx::*;

pub fn ensure(cx: &mut Cx) {
    aes_ensure(cx);
    if cx.helper_seen.insert("gab_aes_gcm_enc".into()) {
        cx.helpers.push(gcm_fn(false));
    }
    if cx.helper_seen.insert("gab_aes_gcm_dec".into()) {
        cx.helpers.push(gcm_fn(true));
    }
}

fn load_be(g: &mut Gen, at: &str) -> String {
    let v = g.ins(format!("load i64, ptr {at}"));
    g.ins(format!("call i64 @llvm.bswap.i64(i64 {v})"))
}

/// A block in the multiplication domain: bit i from the left of the block is
/// the coefficient of x^i, so the 128-bit value is the bit reversal of the
/// big-endian integer. Returns (high 64, low 64) of that value.
fn be_hi_lo(g: &mut Gen, base: &str) -> (String, String) {
    let hi = load_be(g, base);
    let p8 = g.gep(base, "8");
    let lo = load_be(g, &p8);
    let rlo = g.ins(format!("call i64 @llvm.bitreverse.i64(i64 {hi})"));
    let rhi = g.ins(format!("call i64 @llvm.bitreverse.i64(i64 {lo})"));
    (rhi, rlo)
}

fn pack2(g: &mut Gen, lo: &str, hi: &str) -> String {
    let v = g.ins(format!("insertelement <2 x i64> undef, i64 {lo}, i32 0"));
    g.ins(format!("insertelement <2 x i64> {v}, i64 {hi}, i32 1"))
}

fn pclmul(g: &mut Gen, a: &str, b: &str) -> String {
    g.ins(format!("call <2 x i64> @llvm.x86.pclmulqdq(<2 x i64> {a}, <2 x i64> {b}, i8 0)"))
}

fn elem(g: &mut Gen, v: &str, i: i32) -> String {
    g.ins(format!("extractelement <2 x i64> {v}, i32 {i}"))
}

/// Carryless product of two 128-bit values reduced modulo the GCM polynomial.
/// Each half product is one pclmulqdq of the two 64-bit halves.
fn ghash_mul(g: &mut Gen, yhi: &str, ylo: &str, hhi: &str, hlo: &str) -> (String, String) {
    let prod = |g: &mut Gen, a: &str, b: &str| -> (String, String) {
        let pa = pack2(g, a, a);
        let pb = pack2(g, b, b);
        let r = pclmul(g, &pa, &pb);
        (elem(g, &r, 0), elem(g, &r, 1))
    };
    let (pl0, pl1) = prod(g, ylo, hlo);
    let (pm10, pm11) = prod(g, ylo, hhi);
    let (pm20, pm21) = prod(g, yhi, hlo);
    let (ph0, ph1) = prod(g, yhi, hhi);
    let x = |g: &mut Gen, a: &str, b: &str| g.ins(format!("xor i64 {a}, {b}"));
    let p1 = {
        let t = x(g, &pl1, &pm10);
        x(g, &t, &pm20)
    };
    let p2 = {
        let t = x(g, &pm11, &pm21);
        x(g, &t, &ph0)
    };
    let shl = |g: &mut Gen, a: &str, k: i32| g.ins(format!("shl i64 {a}, {k}"));
    let shr = |g: &mut Gen, a: &str, k: i32| g.ins(format!("lshr i64 {a}, {k}"));
    // t2, the bits at and past 128 of (P3,P2) * R
    let t2a = shr(g, &ph1, 63);
    let t2b = shr(g, &ph1, 62);
    let t2c = shr(g, &ph1, 57);
    let t2 = {
        let t = x(g, &t2a, &t2b);
        x(g, &t, &t2c)
    };
    let p2s1 = shl(g, &p2, 1);
    let p2s2 = shl(g, &p2, 2);
    let p2s7 = shl(g, &p2, 7);
    let p3s1 = shl(g, &ph1, 1);
    let p3s2 = shl(g, &ph1, 2);
    let p3s7 = shl(g, &ph1, 7);
    let p2r1 = shr(g, &p2, 63);
    let p2r2 = shr(g, &p2, 62);
    let p2r7 = shr(g, &p2, 57);
    let t1 = [ph1.clone(), p3s1, p3s2, p3s7, p2r1, p2r2, p2r7].iter().fold("0".to_string(), |acc, v| {
        if acc == "0" { v.clone() } else { x(g, &acc, v) }
    });
    let t0 = {
        let a = x(g, &p2s1, &p2s2);
        let b = x(g, &a, &p2s7);
        x(g, &b, &p2)
    };
    let t2s1 = shl(g, &t2, 1);
    let t2s2 = shl(g, &t2, 2);
    let t2s7 = shl(g, &t2, 7);
    let rlo = [pl0.clone(), t0, t2.clone(), t2s1, t2s2, t2s7].iter().fold("0".to_string(), |acc, v| {
        if acc == "0" { v.clone() } else { x(g, &acc, v) }
    });
    let rhi = x(g, &p1, &t1);
    (rhi, rlo)
}

fn expand_dispatch(g: &mut Gen, key: &str, klen: &str, rk: &str) {
    let is128 = g.ins(format!("icmp eq i64 {klen}, 16"));
    g.emit(format!("br i1 {is128}, label %ex128, label %ex256"));
    g.emit("ex128:".into());
    g.emit(format!("call void @gab_aes128_expand(ptr {key}, ptr {rk})"));
    g.emit("br label %exdone".into());
    g.emit("ex256:".into());
    g.emit(format!("call void @gab_aes256_expand(ptr {key}, ptr {rk})"));
    g.emit("br label %exdone".into());
    g.emit("exdone:".into());
}

fn nr_of(g: &mut Gen, klen: &str) -> String {
    let is128 = g.ins(format!("icmp eq i64 {klen}, 16"));
    g.ins(format!("select i1 {is128}, i64 10, i64 14"))
}

fn feed_ghash(g: &mut Gen, seg: &str, seglen: &str, tag: &str) {
    let loop_bb = format!("{tag}loop");
    let body_bb = format!("{tag}body");
    let done_bb = format!("{tag}done");
    g.emit(format!("store i64 0, ptr %gidx"));
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{loop_bb}:"));
    let idx = g.ins("load i64, ptr %gidx".into());
    let more = g.ins(format!("icmp ult i64 {idx}, {seglen}"));
    g.emit(format!("br i1 {more}, label %{body_bb}, label %{done_bb}"));
    g.emit(format!("{body_bb}:"));
    g.emit("call void @llvm.memset.p0.i64(ptr %gbuf, i8 0, i64 16, i1 false)".into());
    let left = g.ins(format!("sub i64 {seglen}, {idx}"));
    let le16 = g.ins(format!("icmp ule i64 16, {left}"));
    let take = g.ins(format!("select i1 {le16}, i64 16, i64 {left}"));
    let src = g.gep(seg, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %gbuf, ptr {src}, i64 {take}, i1 false)"));
    let (bhi, blo) = be_hi_lo(g, "%gbuf");
    let yhi = g.ins("load i64, ptr %yhi".into());
    let ylo = g.ins("load i64, ptr %ylo".into());
    let xhi = g.ins(format!("xor i64 {yhi}, {bhi}"));
    let xlo = g.ins(format!("xor i64 {ylo}, {blo}"));
    let hhi = g.ins("load i64, ptr %hhi".into());
    let hlo = g.ins("load i64, ptr %hlo".into());
    let (rhi, rlo) = ghash_mul(g, &xhi, &xlo, &hhi, &hlo);
    g.emit(format!("store i64 {rhi}, ptr %yhi"));
    g.emit(format!("store i64 {rlo}, ptr %ylo"));
    let ni = g.ins(format!("add i64 {idx}, {take}"));
    g.emit(format!("store i64 {ni}, ptr %gidx"));
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

fn ctr_loop(g: &mut Gen, src: &str, srclen: &str, dst: &str, nr: &str) {
    g.emit("store i64 0, ptr %cidx".into());
    g.emit("br label %ctrloop".into());
    g.emit("ctrloop:".into());
    let idx = g.ins("load i64, ptr %cidx".into());
    let more = g.ins(format!("icmp ult i64 {idx}, {srclen}"));
    g.emit(format!("br i1 {more}, label %ctrbody, label %ctrdone"));
    g.emit("ctrbody:".into());
    // increment the 32-bit big-endian counter in %ctr bytes 12..16
    let mut word = "0".to_string();
    for k in 0..4 {
        let at = g.gep("%ctr", &format!("{}", 12 + k));
        let byte = g.ins(format!("load i8, ptr {at}"));
        let wide = g.ins(format!("zext i8 {byte} to i32"));
        word = if k == 3 {
            g.ins(format!("or i32 {word}, {wide}"))
        } else {
            let shifted = g.ins(format!("shl i32 {wide}, {}", 8 * (3 - k)));
            g.ins(format!("or i32 {word}, {shifted}"))
        };
    }
    let word = g.ins(format!("add i32 {word}, 1"));
    for k in 0..4 {
        let part = if k == 3 { word.clone() } else { g.ins(format!("lshr i32 {word}, {}", 8 * (3 - k))) };
        let byte = g.ins(format!("trunc i32 {part} to i8"));
        let at = g.gep("%ctr", &format!("{}", 12 + k));
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    g.emit(format!("call void @gab_aes_enc_expanded(ptr %rk, i64 {nr}, ptr %ctr, ptr %ks)"));
    g.emit("call void @llvm.memset.p0.i64(ptr %pbuf, i8 0, i64 16, i1 false)".into());
    let left = g.ins(format!("sub i64 {srclen}, {idx}"));
    let le16 = g.ins(format!("icmp ule i64 16, {left}"));
    let take = g.ins(format!("select i1 {le16}, i64 16, i64 {left}"));
    let srcp = g.gep(src, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %pbuf, ptr {srcp}, i64 {take}, i1 false)"));
    for k in 0..16 {
        let pa = g.gep("%pbuf", &k.to_string());
        let ka = g.gep("%ks", &k.to_string());
        let pb = g.ins(format!("load i8, ptr {pa}"));
        let kb = g.ins(format!("load i8, ptr {ka}"));
        let xb = g.ins(format!("xor i8 {pb}, {kb}"));
        let xa = g.gep("%xbuf", &k.to_string());
        g.emit(format!("store i8 {xb}, ptr {xa}"));
    }
    let dstp = g.gep(dst, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dstp}, ptr %xbuf, i64 {take}, i1 false)"));
    let ni = g.ins(format!("add i64 {idx}, {take}"));
    g.emit(format!("store i64 {ni}, ptr %cidx"));
    g.emit("br label %ctrloop".into());
    g.emit("ctrdone:".into());
}

fn fold_block(g: &mut Gen, buf: &str) {
    let (bhi, blo) = be_hi_lo(g, buf);
    let yhi = g.ins("load i64, ptr %yhi".into());
    let ylo = g.ins("load i64, ptr %ylo".into());
    let xhi = g.ins(format!("xor i64 {yhi}, {bhi}"));
    let xlo = g.ins(format!("xor i64 {ylo}, {blo}"));
    let hhi = g.ins("load i64, ptr %hhi".into());
    let hlo = g.ins("load i64, ptr %hlo".into());
    let (rhi, rlo) = ghash_mul(g, &xhi, &xlo, &hhi, &hlo);
    g.emit(format!("store i64 {rhi}, ptr %yhi"));
    g.emit(format!("store i64 {rlo}, ptr %ylo"));
}

fn gcm_fn(dec: bool) -> String {
    let mut g = Gen::new();
    let (name, sig) = if dec {
        (
            "gab_aes_gcm_dec",
            "define i32 @gab_aes_gcm_dec(ptr %key, i64 %klen, ptr %nonce, ptr %aad, i64 %alen, ptr %in, i64 %inlen, ptr %out, ptr %tag) #9 {",
        )
    } else {
        (
            "gab_aes_gcm_enc",
            "define void @gab_aes_gcm_enc(ptr %key, i64 %klen, ptr %nonce, ptr %aad, i64 %alen, ptr %plain, i64 %plen, ptr %ct, ptr %tag) #9 {",
        )
    };
    let _ = name;
    g.lines.push(sig.into());
    g.lines.push("entry:".into());
    for a in ["%rk = alloca [240 x i8], align 16", "%zero = alloca [16 x i8], align 16", "%hbuf = alloca [16 x i8], align 16", "%j0 = alloca [16 x i8], align 16", "%ctr = alloca [16 x i8], align 16", "%ks = alloca [16 x i8], align 16", "%xbuf = alloca [16 x i8], align 16", "%tagb = alloca [16 x i8], align 16", "%pbuf = alloca [16 x i8], align 16", "%ybuf = alloca [16 x i8], align 16", "%ebuf = alloca [16 x i8], align 16", "%gbuf = alloca [16 x i8], align 16", "%lenb = alloca [16 x i8], align 16"] {
        g.emit(a.to_string());
    }
    g.emit("%gidx = alloca i64, align 8".into());
    g.emit("%cidx = alloca i64, align 8".into());
    g.emit("%yhi = alloca i64, align 8".into());
    g.emit("%ylo = alloca i64, align 8".into());
    g.emit("%hhi = alloca i64, align 8".into());
    g.emit("%hlo = alloca i64, align 8".into());
    g.emit("store i64 0, ptr %yhi".into());
    g.emit("store i64 0, ptr %ylo".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %zero, i8 0, i64 16, i1 false)".into());
    expand_dispatch(&mut g, "%key", "%klen", "%rk");
    let nr = nr_of(&mut g, "%klen");
    g.emit(format!("call void @gab_aes_enc_expanded(ptr %rk, i64 {nr}, ptr %zero, ptr %hbuf)"));
    let (hhi, hlo) = be_hi_lo(&mut g, "%hbuf");
    g.emit(format!("store i64 {hhi}, ptr %hhi"));
    g.emit(format!("store i64 {hlo}, ptr %hlo"));
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %j0, ptr %nonce, i64 12, i1 false)".into());
    for (off, v) in [(12i64, 0i32), (13, 0), (14, 0), (15, 1)] {
        let at = g.gep("%j0", &off.to_string());
        g.emit(format!("store i8 {v}, ptr {at}"));
    }
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %ctr, ptr %j0, i64 16, i1 false)".into());
    let (in_ptr, in_len) = if dec { ("%in", "%inlen") } else { ("%plain", "%plen") };
    if !dec {
        ctr_loop(&mut g, in_ptr, in_len, "%ct", &nr);
    }
    feed_ghash(&mut g, "%aad", "%alen", "a");
    let ct_ptr = if dec { "%in" } else { "%ct" };
    feed_ghash(&mut g, ct_ptr, in_len, "c");
    let abits = g.ins("shl i64 %alen, 3".into());
    let ibits = g.ins(format!("shl i64 {in_len}, 3"));
    let alen = g.ins(format!("call i64 @llvm.bswap.i64(i64 {abits})"));
    let ilen = g.ins(format!("call i64 @llvm.bswap.i64(i64 {ibits})"));
    g.emit(format!("store i64 {alen}, ptr %lenb"));
    let lp = g.gep("%lenb", "8");
    g.emit(format!("store i64 {ilen}, ptr {lp}"));
    fold_block(&mut g, "%lenb");
    g.emit(format!("call void @gab_aes_enc_expanded(ptr %rk, i64 {nr}, ptr %j0, ptr %ebuf)"));
    let yhi = g.ins("load i64, ptr %yhi".into());
    let ylo = g.ins("load i64, ptr %ylo".into());
    let rlo = g.ins(format!("call i64 @llvm.bitreverse.i64(i64 {ylo})"));
    let rhi = g.ins(format!("call i64 @llvm.bitreverse.i64(i64 {yhi})"));
    let shi = g.ins(format!("call i64 @llvm.bswap.i64(i64 {rlo})"));
    let slo = g.ins(format!("call i64 @llvm.bswap.i64(i64 {rhi})"));
    g.emit(format!("store i64 {shi}, ptr %ybuf"));
    let yp = g.gep("%ybuf", "8");
    g.emit(format!("store i64 {slo}, ptr {yp}"));
    let tagdst = if dec { "%tagb" } else { "%xbuf" };
    for k in 0..16 {
        let ea = g.gep("%ebuf", &k.to_string());
        let ya = g.gep("%ybuf", &k.to_string());
        let eb = g.ins(format!("load i8, ptr {ea}"));
        let yb = g.ins(format!("load i8, ptr {ya}"));
        let xb = g.ins(format!("xor i8 {eb}, {yb}"));
        let xa = g.gep(tagdst, &k.to_string());
        g.emit(format!("store i8 {xb}, ptr {xa}"));
    }
    if dec {
        let mut acc = "0".to_string();
        for k in 0..16 {
            let xa = g.gep("%tagb", &k.to_string());
            let ta = g.gep("%tag", &k.to_string());
            let xb = g.ins(format!("load i8, ptr {xa}"));
            let tb = g.ins(format!("load i8, ptr {ta}"));
            let d = g.ins(format!("xor i8 {xb}, {tb}"));
            let dw = g.ins(format!("zext i8 {d} to i64"));
            acc = g.ins(format!("or i64 {acc}, {dw}"));
        }
        let eq = g.ins(format!("icmp eq i64 {acc}, 0"));
        g.emit(format!("br i1 {eq}, label %dok, label %dbad"));
        g.emit("dok:".into());
        ctr_loop(&mut g, in_ptr, in_len, "%out", &nr);
        g.emit("ret i32 1".into());
        g.emit("dbad:".into());
        g.emit("ret i32 0".into());
    } else {
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %tag, ptr %xbuf, i64 16, i1 false)".into());
        g.emit("ret void".into());
    }
    g.lines.push("}".into());
    g.lines.join("\n")
}
