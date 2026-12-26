//! AES-GCM (NIST SP 800-38D) encryption and decryption as generated LLVM helper
//! text: AES-CTR under the AES instructions, GHASH by carryless multiplication
//! folded through x^128 = x^7 + x^2 + x + 1. Nonces are 12 bytes (the Sealing
//! algorithms of SYNTAX.md 13 all use 12).
use super::aead::{ensure as aes_ensure, Gen};
use super::cx::*;

pub fn ensure(cx: &mut Cx) {
    aes_ensure(cx);
    if cx.helper_seen.insert("gab_gcm_ctr_fast".into()) {
        cx.helpers.push(ctr_fast_fn());
    }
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

/// One 128-bit partial product of two packed (lo, hi) operand vectors: the
/// immediate selects the halves (0x00 lo*lo, 0x01 hi*lo, 0x10 lo*hi,
/// 0x11 hi*hi), so no operand packing beyond the natural lane order.
fn pclmul_i(g: &mut Gen, a: &str, b: &str, imm: i32) -> String {
    g.ins(format!("call <2 x i64> @llvm.x86.pclmulqdq(<2 x i64> {a}, <2 x i64> {b}, i8 {imm})"))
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

/// Store 1 into %fastf when the processor has AES, PCLMULQDQ, VAES,
/// VPCLMULQDQ and OS support for AVX registers, by CPUID (leaf 7) and XGETBV;
/// the fast paths are only entered then. %fastf is an i64 alloca. The probe
/// result is cached in @gab_gcm_fast (-1 unknown, else 0/1): CPUID costs
/// microseconds and the answer cannot change within a run.
fn compute_fast(g: &mut Gen) {
    let fc = g.ins("load atomic i64, ptr @gab_gcm_fast acquire, align 8".into());
    let known = g.ins(format!("icmp ne i64 {fc}, -1"));
    g.emit(format!("br i1 {known}, label %fchave, label %fcnext"));
    g.emit("fchave:".into());
    g.emit(format!("store i64 {fc}, ptr %fastf"));
    g.emit("br label %cpdone".into());
    g.emit("fcnext:".into());
    let cpuid = |g: &mut Gen, leaf: i32| -> [String; 4] {
        // The rbx xchg keeps the PIC register intact; the same text clang
        // emits for __get_cpuid_count.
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
    g.emit(format!("br i1 {has7}, label %cp7, label %cpmiss"));
    g.emit("cp7:".into());
    let c1 = cpuid(g, 1);
    let c7 = cpuid(g, 7);
    let bit = |g: &mut Gen, v: &str, b: i32| -> String {
        let a = g.ins(format!("and i32 {v}, {}", 1 << b));
        g.ins(format!("icmp ne i32 {a}, 0"))
    };
    let aes = bit(g, &c1[2], 25);
    let pcl = bit(g, &c1[2], 1);
    let avx = bit(g, &c1[2], 28);
    let osx = bit(g, &c1[2], 27);
    let vaes = bit(g, &c7[1], 9);
    let vpcl = bit(g, &c7[2], 10);
    let xcr0 = g.ins("call i64 @llvm.x86.xgetbv(i32 0)".into());
    let xbits = g.ins("and i64 %tX, 6".replace("%tX", &xcr0));
    let xok = g.ins(format!("icmp eq i64 {xbits}, 6"));
    let mut all = aes;
    for b in [pcl, avx, osx, vaes, vpcl, xok] {
        all = g.ins(format!("and i1 {all}, {b}"));
    }
    g.emit(format!("br i1 {all}, label %cphit, label %cpmiss"));
    g.emit("cphit:".into());
    g.emit("store i64 1, ptr %fastf".into());
    g.emit("store atomic i64 1, ptr @gab_gcm_fast release, align 8".into());
    g.emit("br label %cpdone".into());
    g.emit("cpmiss:".into());
    g.emit("store i64 0, ptr %fastf".into());
    g.emit("store atomic i64 0, ptr @gab_gcm_fast release, align 8".into());
    g.emit("br label %cpdone".into());
    g.emit("cpdone:".into());
}

/// Broadcast a 128-bit round key to both 128-bit lanes of a 256-bit vector.
fn bcast4(g: &mut Gen, k2: &str) -> String {
    g.ins(format!("shufflevector <2 x i64> {k2}, <2 x i64> {k2}, <4 x i32> <i32 0, i32 1, i32 0, i32 1>"))
}

/// Four cipher blocks at once over the %ctr counter (left at the last counter
/// used): the numeric counter stays in a register, counter blocks are built
/// from the loaded prefix in %cbuf, encrypted under VAES in two 256-bit
/// states, and xored in %ksbuf lanes. Returns the bytes done, a multiple of
/// 64 not past %len; the caller finishes the tail with the scalar loop.
fn ctr_fast_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define i64 @gab_gcm_ctr_fast(ptr %rk, i64 %nr, ptr %ctr, ptr %src, i64 %len, ptr %dst, ptr %cbuf, ptr %ksbuf) #10 {".into());
    g.lines.push("entry:".into());
    g.emit("%idx = alloca i64, align 8".into());
    g.emit("%ri = alloca i64, align 8".into());
    g.emit("%sta = alloca <4 x i64>, align 32".into());
    g.emit("%stb = alloca <4 x i64>, align 32".into());
    g.emit("%cnt = alloca i32, align 4".into());
    g.emit("%ploa = alloca i64, align 8".into());
    let cp0 = g.gep("%ctr", "12");
    let w0 = g.ins(format!("load i32, ptr {cp0}"));
    let c0 = g.ins(format!("call i32 @llvm.bswap.i32(i32 {w0})"));
    g.emit(format!("store i32 {c0}, ptr %cnt"));
    let pre = g.ins("load <2 x i64>, ptr %ctr".into());
    let pre1 = g.ins(format!("extractelement <2 x i64> {pre}, i32 1"));
    let plo = g.ins(format!("and i64 {pre1}, 4294967295"));
    g.emit(format!("store i64 {plo}, ptr %ploa"));
    g.emit("store i64 0, ptr %idx".into());
    g.emit("br label %floop".into());
    g.emit("floop:".into());
    let idx = g.ins("load i64, ptr %idx".into());
    let left = g.ins(format!("sub i64 %len, {idx}"));
    let enough = g.ins(format!("icmp uge i64 {left}, 64"));
    g.emit(format!("br i1 {enough}, label %fbody, label %fdone"));
    g.emit("fbody:".into());
    for k in 0..4 {
        let c = g.ins("load i32, ptr %cnt".into());
        let n = g.ins(format!("add i32 {c}, 1"));
        g.emit(format!("store i32 {n}, ptr %cnt"));
        let bw = g.ins(format!("call i32 @llvm.bswap.i32(i32 {n})"));
        let wide = g.ins(format!("zext i32 {bw} to i64"));
        let hi = g.ins(format!("shl i64 {wide}, 32"));
        let pl = g.ins("load i64, ptr %ploa".into());
        let lane1 = g.ins(format!("or i64 {hi}, {pl}"));
        let v = g.ins(format!("insertelement <2 x i64> {pre}, i64 {lane1}, i32 1"));
        let dp = g.gep("%cbuf", &(16 * k).to_string());
        g.emit(format!("store <2 x i64> {v}, ptr {dp}"));
    }
    let sa = g.ins("load <4 x i64>, ptr %cbuf, align 32".into());
    let sbp = g.gep("%cbuf", "32");
    let sb = g.ins(format!("load <4 x i64>, ptr {sbp}, align 32"));
    let k0 = g.ins("load <2 x i64>, ptr %rk".into());
    let k0b = bcast4(&mut g, &k0);
    let sa = g.ins(format!("xor <4 x i64> {sa}, {k0b}"));
    let sb = g.ins(format!("xor <4 x i64> {sb}, {k0b}"));
    g.emit(format!("store <4 x i64> {sa}, ptr %sta"));
    g.emit(format!("store <4 x i64> {sb}, ptr %stb"));
    g.emit("store i64 1, ptr %ri".into());
    g.emit("br label %frloop".into());
    g.emit("frloop:".into());
    let ri = g.ins("load i64, ptr %ri".into());
    let cont = g.ins(format!("icmp ult i64 {ri}, %nr"));
    g.emit(format!("br i1 {cont}, label %frbody, label %frdone"));
    g.emit("frbody:".into());
    let off = g.ins(format!("mul i64 {ri}, 16"));
    let kp = g.gep("%rk", &off);
    let k128 = g.ins(format!("load <2 x i64>, ptr {kp}"));
    let kk = bcast4(&mut g, &k128);
    let cur = g.ins("load <4 x i64>, ptr %sta".into());
    let cur = g.ins(format!("call <4 x i64> @llvm.x86.aesni.aesenc.256(<4 x i64> {cur}, <4 x i64> {kk})"));
    g.emit(format!("store <4 x i64> {cur}, ptr %sta"));
    let cur = g.ins("load <4 x i64>, ptr %stb".into());
    let cur = g.ins(format!("call <4 x i64> @llvm.x86.aesni.aesenc.256(<4 x i64> {cur}, <4 x i64> {kk})"));
    g.emit(format!("store <4 x i64> {cur}, ptr %stb"));
    let nri = g.ins(format!("add i64 {ri}, 1"));
    g.emit(format!("store i64 {nri}, ptr %ri"));
    g.emit("br label %frloop".into());
    g.emit("frdone:".into());
    let loff = g.ins("mul i64 %nr, 16".into());
    let lp = g.gep("%rk", &loff);
    let lk = g.ins(format!("load <2 x i64>, ptr {lp}"));
    let lkb = bcast4(&mut g, &lk);
    let cur = g.ins("load <4 x i64>, ptr %sta".into());
    let cur = g.ins(format!("call <4 x i64> @llvm.x86.aesni.aesenclast.256(<4 x i64> {cur}, <4 x i64> {lkb})"));
    g.emit(format!("store <4 x i64> {cur}, ptr %ksbuf"));
    let cur = g.ins("load <4 x i64>, ptr %stb".into());
    let cur = g.ins(format!("call <4 x i64> @llvm.x86.aesni.aesenclast.256(<4 x i64> {cur}, <4 x i64> {lkb})"));
    let kbp = g.gep("%ksbuf", "32");
    g.emit(format!("store <4 x i64> {cur}, ptr {kbp}"));
    let sp = g.gep("%src", &idx);
    let dp = g.gep("%dst", &idx);
    let v = g.ins(format!("load <4 x i64>, ptr {sp}, align 1"));
    let ks = g.ins("load <4 x i64>, ptr %ksbuf, align 32".into());
    let v = g.ins(format!("xor <4 x i64> {v}, {ks}"));
    g.emit(format!("store <4 x i64> {v}, ptr {dp}, align 1"));
    let sp2 = g.gep(&sp, "32");
    let dp2 = g.gep(&dp, "32");
    let kbp2 = g.gep("%ksbuf", "32");
    let v = g.ins(format!("load <4 x i64>, ptr {sp2}, align 1"));
    let ks = g.ins(format!("load <4 x i64>, ptr {kbp2}, align 32"));
    let v = g.ins(format!("xor <4 x i64> {v}, {ks}"));
    g.emit(format!("store <4 x i64> {v}, ptr {dp2}, align 1"));
    let ni = g.ins(format!("add i64 {idx}, 64"));
    g.emit(format!("store i64 {ni}, ptr %idx"));
    g.emit("br label %floop".into());
    g.emit("fdone:".into());
    let cfin = g.ins("load i32, ptr %cnt".into());
    let bwfin = g.ins(format!("call i32 @llvm.bswap.i32(i32 {cfin})"));
    let cpf = g.gep("%ctr", "12");
    g.emit(format!("store i32 {bwfin}, ptr {cpf}"));
    let idx = g.ins("load i64, ptr %idx".into());
    g.emit(format!("ret i64 {idx}"));
    g.lines.push("}".into());
    g.lines.join("\n")
}

/// The scalar counter loop over one segment; %ctr holds the current counter.
fn ctr_loop(g: &mut Gen, src: &str, srclen: &str, dst: &str, nr: &str, tag: &str) {
    let loop_bb = format!("{tag}loop");
    let body_bb = format!("{tag}body");
    let done_bb = format!("{tag}done");
    g.emit("store i64 0, ptr %cidx".into());
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{loop_bb}:"));
    let idx = g.ins("load i64, ptr %cidx".into());
    let more = g.ins(format!("icmp ult i64 {idx}, {srclen}"));
    g.emit(format!("br i1 {more}, label %{body_bb}, label %{done_bb}"));
    g.emit(format!("{body_bb}:"));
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
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

/// The counter mode over one segment: the VAES path for full groups of eight
/// blocks when the processor has it, then the scalar loop over the tail.
fn ctr_call(g: &mut Gen, src: &str, srclen: &str, dst: &str, nr: &str, tag: &str) {
    let fast_bb = format!("{tag}fast");
    let slow_bb = format!("{tag}slow");
    let tail_bb = format!("{tag}tail");
    let done_bb = format!("{tag}done");
    let flag = g.ins("load i64, ptr %fastf".into());
    let isfast = g.ins(format!("icmp ne i64 {flag}, 0"));
    g.emit(format!("br i1 {isfast}, label %{fast_bb}, label %{slow_bb}"));
    g.emit(format!("{fast_bb}:"));
    let done = g.ins(format!("call i64 @gab_gcm_ctr_fast(ptr %rk, i64 {nr}, ptr %ctr, ptr {src}, i64 {srclen}, ptr {dst}, ptr %cbuf, ptr %ksbuf)"));
    let rem = g.ins(format!("sub i64 {srclen}, {done}"));
    g.emit(format!("store i64 {rem}, ptr %crem"));
    g.emit(format!("store i64 {done}, ptr %coff"));
    g.emit(format!("br label %{tail_bb}"));
    g.emit(format!("{slow_bb}:"));
    g.emit("store i64 0, ptr %coff".into());
    g.emit(format!("store i64 {srclen}, ptr %crem"));
    g.emit(format!("br label %{tail_bb}"));
    g.emit(format!("{tail_bb}:"));
    let off = g.ins("load i64, ptr %coff".into());
    let rem = g.ins("load i64, ptr %crem".into());
    let has = g.ins(format!("icmp ne i64 {rem}, 0"));
    g.emit(format!("br i1 {has}, label %{tag}tailbody, label %{done_bb}"));
    g.emit(format!("{tag}tailbody:"));
    let sp = g.gep(src, &off);
    let dp = g.gep(dst, &off);
    ctr_loop(g, &sp, &rem, &dp, nr, &format!("{tag}t"));
    g.emit(format!("br label %{done_bb}"));
    g.emit(format!("{done_bb}:"));
}

/// Add the unreduced carryless product of two 128-bit values (each a
/// (hi, lo) pair) into the vector accumulator (slo = words w0/w1, shi =
/// w2/w3). Operands are packed once in natural lane order and the four
/// partials come from the pclmul immediates, so the only shuffles are the
/// two that place the middle cross products across the accumulator halves.
fn add_prod256(g: &mut Gen, slo: &str, shi: &str, a: (&str, &str), b: (&str, &str)) -> (String, String) {
    let opa = pack2(g, a.1, a.0);
    let opb = pack2(g, b.1, b.0);
    let p0 = pclmul_i(g, &opa, &opb, 0x00);
    let pm1 = pclmul_i(g, &opa, &opb, 0x10);
    let pm2 = pclmul_i(g, &opa, &opb, 0x01);
    let p2 = pclmul_i(g, &opa, &opb, 0x11);
    let pm = g.ins(format!("xor <2 x i64> {pm1}, {pm2}"));
    let zero = pack2(g, "0", "0");
    let mid_lo = g.ins(format!("shufflevector <2 x i64> {zero}, <2 x i64> {pm}, <2 x i32> <i32 0, i32 2>"));
    let mid_hi = g.ins(format!("shufflevector <2 x i64> {pm}, <2 x i64> {zero}, <2 x i32> <i32 1, i32 2>"));
    let slo = g.ins(format!("xor <2 x i64> {slo}, {p0}"));
    let slo = g.ins(format!("xor <2 x i64> {slo}, {mid_lo}"));
    let shi = g.ins(format!("xor <2 x i64> {shi}, {p2}"));
    let shi = g.ins(format!("xor <2 x i64> {shi}, {mid_hi}"));
    (slo, shi)
}

/// Reduce a 256-bit carryless product modulo x^128 + x^7 + x^2 + x + 1: fold
/// the high half through the polynomial once (at most 135 bits remain), then
/// the five-plus bits past 128 through it again.
fn reduce256(g: &mut Gen, w3: &str, w2: &str, w1: &str, w0: &str) -> (String, String) {
    let x = |g: &mut Gen, u: &str, v: &str| g.ins(format!("xor i64 {u}, {v}"));
    let shl = |g: &mut Gen, u: &str, k: i32| g.ins(format!("shl i64 {u}, {k}"));
    let shr = |g: &mut Gen, u: &str, k: i32| g.ins(format!("lshr i64 {u}, {k}"));
    let mut t = shr(g, w3, 63);
    let mut h = w3.to_string();
    let mut l = w2.to_string();
    for k in [1i32, 2, 7] {
        let a = shr(g, w3, 64 - k);
        t = x(g, &t, &a);
        let b = shl(g, w3, k);
        let c = shr(g, w2, 64 - k);
        let d = g.ins(format!("or i64 {b}, {c}"));
        h = x(g, &h, &d);
        let e = shl(g, w2, k);
        l = x(g, &l, &e);
    }
    let qhi = x(g, &h, w1);
    let qlo = x(g, &l, w0);
    let t1 = shl(g, &t, 1);
    let t2 = shl(g, &t, 2);
    let t7 = shl(g, &t, 7);
    let rlo = {
        let a = x(g, &qlo, &t);
        let b = x(g, &a, &t1);
        let c = x(g, &b, &t2);
        x(g, &c, &t7)
    };
    (qhi, rlo)
}

/// Eight GHASH blocks at once: the products Y*H^8, B1*H^8, ..., B8*H are
/// summed unreduced and reduced once. %pw2..%pw8 hold H^2..H^8 (hi, lo).
/// Returns through %gfidx the bytes done.
fn feed_ghash_fast(g: &mut Gen, seg: &str, seglen: &str, tag: &str) {
    let loop_bb = format!("{tag}floop");
    let body_bb = format!("{tag}fbody");
    let done_bb = format!("{tag}fdone");
    g.emit("store i64 0, ptr %gfidx".into());
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{loop_bb}:"));
    let idx = g.ins("load i64, ptr %gfidx".into());
    let left = g.ins(format!("sub i64 {seglen}, {idx}"));
    let enough = g.ins(format!("icmp uge i64 {left}, 128"));
    g.emit(format!("br i1 {enough}, label %{body_bb}, label %{done_bb}"));
    g.emit(format!("{body_bb}:"));
    let yhi = g.ins("load i64, ptr %yhi".into());
    let ylo = g.ins("load i64, ptr %ylo".into());
    let h8 = (g.ins("load i64, ptr %pw8hi".into()), g.ins("load i64, ptr %pw8lo".into()));
    let mut blocks: Vec<(String, String)> = Vec::new();
    for k in 0..8 {
        let off = g.ins(format!("add i64 {idx}, {}", 16 * k));
        let bp = g.gep(seg, &off);
        blocks.push(be_hi_lo(g, &bp));
    }
    let pw = |g: &mut Gen, p: usize| -> (String, String) {
        let hi = g.ins(format!("load i64, ptr %pw{p}hi"));
        let lo = g.ins(format!("load i64, ptr %pw{p}lo"));
        (hi, lo)
    };
    let hh = (g.ins("load i64, ptr %hhi".into()), g.ins("load i64, ptr %hlo".into()));
    let prods: Vec<((String, String), (String, String))> = vec![
        ((yhi, ylo), h8.clone()),
        (blocks[0].clone(), h8),
        (blocks[1].clone(), pw(g, 7)),
        (blocks[2].clone(), pw(g, 6)),
        (blocks[3].clone(), pw(g, 5)),
        (blocks[4].clone(), pw(g, 4)),
        (blocks[5].clone(), pw(g, 3)),
        (blocks[6].clone(), pw(g, 2)),
        (blocks[7].clone(), hh),
    ];
    let mut slo = pack2(g, "0", "0");
    let mut shi = pack2(g, "0", "0");
    for (pa, pb) in prods.iter() {
        let (nslo, nshi) = add_prod256(g, &slo, &shi, (&pa.0, &pa.1), (&pb.0, &pb.1));
        slo = nslo;
        shi = nshi;
    }
    let w0 = elem(g, &slo, 0);
    let w1 = elem(g, &slo, 1);
    let w2 = elem(g, &shi, 0);
    let w3 = elem(g, &shi, 1);
    let (rhi, rlo) = reduce256(g, &w3, &w2, &w1, &w0);
    g.emit(format!("store i64 {rhi}, ptr %yhi"));
    g.emit(format!("store i64 {rlo}, ptr %ylo"));
    let ni = g.ins(format!("add i64 {idx}, 128"));
    g.emit(format!("store i64 {ni}, ptr %gfidx"));
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

/// One segment through GHASH: the eight-block path, then the scalar loop over
/// the tail the scalar loop has always covered.
fn feed_ghash_call(g: &mut Gen, seg: &str, seglen: &str, tag: &str) {
    let fast_bb = format!("{tag}fast");
    let slow_bb = format!("{tag}slow");
    let tail_bb = format!("{tag}tail");
    let done_bb = format!("{tag}done");
    let flag = g.ins("load i64, ptr %fastf".into());
    let isfast = g.ins(format!("icmp ne i64 {flag}, 0"));
    g.emit(format!("br i1 {isfast}, label %{fast_bb}, label %{slow_bb}"));
    g.emit(format!("{fast_bb}:"));
    feed_ghash_fast(g, seg, seglen, &format!("{tag}F"));
    let off = g.ins("load i64, ptr %gfidx".into());
    let rem = g.ins(format!("sub i64 {seglen}, {off}"));
    g.emit(format!("store i64 {rem}, ptr %grem"));
    g.emit(format!("store i64 {off}, ptr %goff"));
    g.emit(format!("br label %{tail_bb}"));
    g.emit(format!("{slow_bb}:"));
    g.emit("store i64 0, ptr %goff".into());
    g.emit(format!("store i64 {seglen}, ptr %grem"));
    g.emit(format!("br label %{tail_bb}"));
    g.emit(format!("{tail_bb}:"));
    let off2 = g.ins("load i64, ptr %goff".into());
    let rem2 = g.ins("load i64, ptr %grem".into());
    let has = g.ins(format!("icmp ne i64 {rem2}, 0"));
    g.emit(format!("br i1 {has}, label %{tag}tailbody, label %{done_bb}"));
    g.emit(format!("{tag}tailbody:"));
    let sp = g.gep(seg, &off2);
    feed_ghash(g, &sp, &rem2, &format!("{tag}T"));
    g.emit(format!("br label %{done_bb}"));
    g.emit(format!("{done_bb}:"));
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
    g.emit("%gfidx = alloca i64, align 8".into());
    g.emit("%goff = alloca i64, align 8".into());
    g.emit("%grem = alloca i64, align 8".into());
    g.emit("%cidx = alloca i64, align 8".into());
    g.emit("%coff = alloca i64, align 8".into());
    g.emit("%crem = alloca i64, align 8".into());
    g.emit("%fastf = alloca i64, align 8".into());
    g.emit("%cbuf = alloca [128 x i8], align 32".into());
    g.emit("%ksbuf = alloca [128 x i8], align 32".into());
    for p in 2..=8 {
        g.emit(format!("%pw{p}hi = alloca i64, align 8"));
        g.emit(format!("%pw{p}lo = alloca i64, align 8"));
    }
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
    compute_fast(&mut g);
    // H^2..H^8 in the multiplication domain, for the eight-block GHASH.
    {
        let flag = g.ins("load i64, ptr %fastf".into());
        let isfast = g.ins(format!("icmp ne i64 {flag}, 0"));
        g.emit(format!("br i1 {isfast}, label %pwmake, label %pwdone"));
        g.emit("pwmake:".into());
        let hh0 = g.ins("load i64, ptr %hhi".into());
        let hl0 = g.ins("load i64, ptr %hlo".into());
        let (mut chi, mut clo) = (hh0.clone(), hl0.clone());
        for p in 2..=8 {
            let (rhi, rlo) = ghash_mul(&mut g, &chi, &clo, &hh0.clone(), &hl0.clone());
            g.emit(format!("store i64 {rhi}, ptr %pw{p}hi"));
            g.emit(format!("store i64 {rlo}, ptr %pw{p}lo"));
            chi = rhi;
            clo = rlo;
        }
        g.emit("br label %pwdone".into());
        g.emit("pwdone:".into());
    }
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %j0, ptr %nonce, i64 12, i1 false)".into());
    for (off, v) in [(12i64, 0i32), (13, 0), (14, 0), (15, 1)] {
        let at = g.gep("%j0", &off.to_string());
        g.emit(format!("store i8 {v}, ptr {at}"));
    }
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %ctr, ptr %j0, i64 16, i1 false)".into());
    let (in_ptr, in_len) = if dec { ("%in", "%inlen") } else { ("%plain", "%plen") };
    if !dec {
        ctr_call(&mut g, in_ptr, in_len, "%ct", &nr, "ce");
    }
    feed_ghash_call(&mut g, "%aad", "%alen", "a");
    let ct_ptr = if dec { "%in" } else { "%ct" };
    feed_ghash_call(&mut g, ct_ptr, in_len, "c");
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
        ctr_call(&mut g, in_ptr, in_len, "%out", &nr, "cd");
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
