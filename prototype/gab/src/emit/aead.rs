//! AES (FIPS 197) by the processor's AES instructions: rounds and key expansion
//! through them, and AES key wrap (RFC 3394), as generated LLVM helper text.
//! Round keys stand in one 240-byte buffer; no table is indexed by a key byte.
use super::cx::*;

pub fn ensure(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_aes_attr".into()) {
        cx.helpers.push(
            "declare <2 x i64> @llvm.x86.aesni.aesenc(<2 x i64>, <2 x i64>)\n\
             declare <2 x i64> @llvm.x86.aesni.aesenclast(<2 x i64>, <2 x i64>)\n\
             declare <2 x i64> @llvm.x86.aesni.aesdec(<2 x i64>, <2 x i64>)\n\
             declare <2 x i64> @llvm.x86.aesni.aesdeclast(<2 x i64>, <2 x i64>)\n\
             declare <2 x i64> @llvm.x86.aesni.aesimc(<2 x i64>)\n\
             declare <2 x i64> @llvm.x86.pclmulqdq(<2 x i64>, <2 x i64>, i8 immarg)\n\
              declare i64 @llvm.bswap.i64(i64)\n\
              declare i32 @llvm.bswap.i32(i32)\n\
              declare i64 @llvm.bitreverse.i64(i64)\n\
              declare <4 x i64> @llvm.x86.aesni.aesenc.256(<4 x i64>, <4 x i64>)\n\
               declare <4 x i64> @llvm.x86.aesni.aesenclast.256(<4 x i64>, <4 x i64>)\n\
               declare i64 @llvm.x86.xgetbv(i32)\n\
               @gab_gcm_fast = global i64 -1, align 8\n\
              attributes #9 = { nounwind \"target-features\"=\"+aes,+pclmul,+sse4.1\" }\n\
              attributes #10 = { nounwind \"target-features\"=\"+aes,+pclmul,+sse4.1,+ssse3,+avx2,+vaes,+vpclmulqdq,+sha\" }"
                .into(),
        );
    }
    for (name, text) in [
        ("gab_aes128_expand", expand_fn("gab_aes128_expand", 44, 4, 16)),
        ("gab_aes256_expand", expand_fn("gab_aes256_expand", 60, 8, 32)),
        ("gab_aes_enc_expanded", enc_fn()),
        ("gab_aes_dec_expanded", dec_fn()),
        ("gab_aes_kw_wrap", kw_fn(true)),
        ("gab_aes_kw_unwrap", kw_fn(false)),
        ("gab_aes_xts_enc", xts_fn(false)),
        ("gab_aes_xts_dec", xts_fn(true)),
    ] {
        if cx.helper_seen.insert(name.into()) {
            cx.helpers.push(text);
        }
    }
}

pub struct Gen {
    pub lines: Vec<String>,
    pub n: usize,
}

impl Gen {
    pub fn new() -> Gen {
        Gen { lines: vec![], n: 0 }
    }
    pub fn fresh(&mut self) -> String {
        self.n += 1;
        format!("%t{}", self.n)
    }
    pub fn emit(&mut self, s: String) {
        self.lines.push(format!("  {s}"));
    }
    pub fn ins(&mut self, s: String) -> String {
        let r = self.fresh();
        self.emit(format!("{r} = {s}"));
        r
    }
    pub fn gep(&mut self, base: &str, off: &str) -> String {
        self.ins(format!("getelementptr i8, ptr {base}, i64 {off}"))
    }
    pub fn load128(&mut self, at: &str) -> String {
        self.ins(format!("load <2 x i64>, ptr {at}"))
    }
    pub fn call2(&mut self, name: &str, a: &str, b: &str) -> String {
        self.ins(format!("call <2 x i64> @{name}(<2 x i64> {a}, <2 x i64> {b})"))
    }
    pub fn done(&mut self, head: String) -> String {
        self.lines.insert(0, head);
        self.lines.push("}".into());
        self.lines.join("\n")
    }
}

/// SubWord of a word, rotated first when `rotate`, through one AES round on the word
/// broadcast to every lane followed by inverse mix columns, which removes the mix
/// again and leaves the substituted bytes in every lane.
fn sub_word(g: &mut Gen, word: &str, rotate: bool) -> String {
    let wide = g.ins(format!("zext i32 {word} to i64"));
    let hi = g.ins(format!("shl i64 {wide}, 32"));
    let both = g.ins(format!("or i64 {wide}, {hi}"));
    let bc = g.ins(format!("insertelement <2 x i64> undef, i64 {both}, i32 0"));
    let bc = g.ins(format!("insertelement <2 x i64> {bc}, i64 {both}, i32 1"));
    let zero = g.ins("insertelement <2 x i64> undef, i64 0, i32 0".into());
    let zero = g.ins(format!("insertelement <2 x i64> {zero}, i64 0, i32 1"));
    let enc = g.call2("llvm.x86.aesni.aesenc", &bc, &zero);
    let inv = g.ins(format!("call <2 x i64> @llvm.x86.aesni.aesimc(<2 x i64> {enc})"));
    let lo = g.ins(format!("extractelement <2 x i64> {inv}, i32 0"));
    let sub = g.ins(format!("trunc i64 {lo} to i32"));
    if rotate {
        let down = g.ins(format!("lshr i32 {sub}, 8"));
        let up = g.ins(format!("shl i32 {sub}, 24"));
        g.ins(format!("or i32 {down}, {up}"))
    } else {
        sub
    }
}

fn expand_fn(name: &str, words: usize, step: usize, keylen: usize) -> String {
    let mut g = Gen::new();
    g.lines.push(format!("define void @{name}(ptr %key, ptr %rk) #9 {{"));
    g.lines.push("entry:".into());
    g.emit("%rcon = alloca [11 x i32], align 4".into());
    for (i, r) in [1i32, 2, 4, 8, 16, 32, 64, 128, 27, 54].iter().enumerate() {
        let p = g.ins(format!("getelementptr [11 x i32], ptr %rcon, i64 0, i64 {}", i + 1));
        g.emit(format!("store i32 {r}, ptr {p}"));
    }
    g.emit("%tword = alloca i32, align 4".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %rk, ptr %key, i64 {keylen}, i1 false)"));
    g.emit("%i = alloca i64, align 8".into());
    g.emit(format!("store i64 {step}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("loop:".into());
    let i = g.ins("load i64, ptr %i".into());
    let cont = g.ins(format!("icmp ult i64 {i}, {words}"));
    g.emit(format!("br i1 {cont}, label %body, label %done"));
    g.emit("body:".into());
    let pm1 = g.ins(format!("sub i64 {i}, 1"));
    let pbyte = g.ins(format!("mul i64 {pm1}, 4"));
    let paddr = g.gep("%rk", &pbyte);
    let prev = g.ins(format!("load i32, ptr {paddr}"));
    let rem = g.ins(format!("urem i64 {i}, {step}"));
    let at_step = g.ins(format!("icmp eq i64 {rem}, 0"));
    g.emit(format!("br i1 {at_step}, label %substep, label %plain"));
    g.emit("substep:".into());
    let sub = sub_word(&mut g, &prev, true);
    let ridx = g.ins(format!("udiv i64 {i}, {step}"));
    let rp = g.ins(format!("getelementptr [11 x i32], ptr %rcon, i64 0, i64 {ridx}"));
    let rcon = g.ins(format!("load i32, ptr {rp}"));
    let t1 = g.ins(format!("xor i32 {sub}, {rcon}"));
    g.emit(format!("store i32 {t1}, ptr %tword"));
    g.emit("br label %join".into());
    g.emit("plain:".into());
    if step == 8 {
        let rem8 = g.ins(format!("urem i64 {i}, 8"));
        let at4 = g.ins(format!("icmp eq i64 {rem8}, 4"));
        g.emit(format!("br i1 {at4}, label %subonly, label %justprev"));
        g.emit("subonly:".into());
        let sub = sub_word(&mut g, &prev, false);
        g.emit(format!("store i32 {sub}, ptr %tword"));
        g.emit("br label %join".into());
    } else {
        g.emit(format!("store i32 {prev}, ptr %tword"));
        g.emit("br label %join".into());
    }
    if step == 8 {
        g.emit("justprev:".into());
        g.emit(format!("store i32 {prev}, ptr %tword"));
        g.emit("br label %join".into());
    }
    g.emit("join:".into());
    let t = g.ins("load i32, ptr %tword".into());
    let back_i = g.ins(format!("sub i64 {i}, {step}"));
    let back_off = g.ins(format!("mul i64 {back_i}, 4"));
    let back_addr = g.gep("%rk", &back_off);
    let back = g.ins(format!("load i32, ptr {back_addr}"));
    let new = g.ins(format!("xor i32 {back}, {t}"));
    let off = g.ins(format!("mul i64 {i}, 4"));
    let addr = g.gep("%rk", &off);
    g.emit(format!("store i32 {new}, ptr {addr}"));
    let ni = g.ins(format!("add i64 {i}, 1"));
    g.emit(format!("store i64 {ni}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("done:".into());
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn round_key(g: &mut Gen, rk: &str, off: &str) -> String {
    let at = g.gep(rk, off);
    g.load128(&at)
}

fn enc_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_aes_enc_expanded(ptr %rk, i64 %nr, ptr %in, ptr %out) #9 {".into());
    g.lines.push("entry:".into());
    let state0 = g.load128("%in");
    let k0 = round_key(&mut g, "%rk", "0");
    let mut state = g.ins(format!("xor <2 x i64> {state0}, {k0}"));
    g.emit("%i = alloca i64, align 8".into());
    g.emit("store i64 1, ptr %i".into());
    g.emit("%st = alloca <2 x i64>, align 16".into());
    g.emit(format!("store <2 x i64> {state}, ptr %st"));
    g.emit("br label %loop".into());
    g.emit("loop:".into());
    let i = g.ins("load i64, ptr %i".into());
    let cont = g.ins(format!("icmp ult i64 {i}, %nr"));
    g.emit(format!("br i1 {cont}, label %body, label %done"));
    g.emit("body:".into());
    let state = g.ins("load <2 x i64>, ptr %st".into());
    let off = g.ins(format!("mul i64 {i}, 16"));
    let k = round_key(&mut g, "%rk", &off);
    let next = g.call2("llvm.x86.aesni.aesenc", &state, &k);
    g.emit(format!("store <2 x i64> {next}, ptr %st"));
    let ni = g.ins(format!("add i64 {i}, 1"));
    g.emit(format!("store i64 {ni}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("done:".into());
    let state = g.ins("load <2 x i64>, ptr %st".into());
    let loff = g.ins("mul i64 %nr, 16".into());
    let lk = round_key(&mut g, "%rk", &loff);
    let state = g.call2("llvm.x86.aesni.aesenclast", &state, &lk);
    g.emit(format!("store <2 x i64> {state}, ptr %out"));
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn dec_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_aes_dec_expanded(ptr %rk, i64 %nr, ptr %in, ptr %out) #9 {".into());
    g.lines.push("entry:".into());
    let state0 = g.load128("%in");
    let loff = g.ins("mul i64 %nr, 16".into());
    let lk = round_key(&mut g, "%rk", &loff);
    let mut state = g.ins(format!("xor <2 x i64> {state0}, {lk}"));
    g.emit("%i = alloca i64, align 8".into());
    g.emit("%st = alloca <2 x i64>, align 16".into());
    g.emit(format!("store <2 x i64> {state}, ptr %st"));
    let im1 = g.ins("sub i64 %nr, 1".into());
    g.emit(format!("store i64 {im1}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("loop:".into());
    let i = g.ins("load i64, ptr %i".into());
    let cont = g.ins(format!("icmp sge i64 {i}, 1"));
    g.emit(format!("br i1 {cont}, label %body, label %done"));
    g.emit("body:".into());
    let state = g.ins("load <2 x i64>, ptr %st".into());
    let off = g.ins(format!("mul i64 {i}, 16"));
    let kr = round_key(&mut g, "%rk", &off);
    let k = g.ins(format!("call <2 x i64> @llvm.x86.aesni.aesimc(<2 x i64> {kr})"));
    let next = g.call2("llvm.x86.aesni.aesdec", &state, &k);
    g.emit(format!("store <2 x i64> {next}, ptr %st"));
    let ni = g.ins(format!("sub i64 {i}, 1"));
    g.emit(format!("store i64 {ni}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("done:".into());
    let state = g.ins("load <2 x i64>, ptr %st".into());
    let k0 = round_key(&mut g, "%rk", "0");
    let state = g.call2("llvm.x86.aesni.aesdeclast", &state, &k0);
    g.emit(format!("store <2 x i64> {state}, ptr %out"));
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn kw_fn(wrap: bool) -> String {
    let mut g = Gen::new();
    let (name, sig) = if wrap {
        ("gab_aes_kw_wrap", "define void @gab_aes_kw_wrap(ptr %key, ptr %in, ptr %out, ptr %iv) #9 {")
    } else {
        ("gab_aes_kw_unwrap", "define i32 @gab_aes_kw_unwrap(ptr %key, ptr %in, ptr %out, ptr %iv) #9 {")
    };
    let _ = name;
    g.lines.push(sig.into());
    g.lines.push("entry:".into());
    g.emit("%rk = alloca [240 x i8], align 16".into());
    g.emit("call void @gab_aes256_expand(ptr %key, ptr %rk)".into());
    g.emit("%a = alloca [8 x i8], align 8".into());
    g.emit("%r = alloca [32 x i8], align 8".into());
    g.emit("%buf = alloca [16 x i8], align 16".into());
    if wrap {
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %r, ptr %in, i64 32, i1 false)".into());
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %iv, i64 8, i1 false)".into());
    } else {
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %in, i64 8, i1 false)".into());
        let src = g.ins("getelementptr i8, ptr %in, i64 8".into());
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %r, ptr {src}, i64 32, i1 false)"));
    }
    g.emit("%j = alloca i64, align 8".into());
    g.emit("%i = alloca i64, align 8".into());
    if wrap {
        g.emit("store i64 0, ptr %j".into());
    } else {
        g.emit("store i64 5, ptr %j".into());
    }
    g.emit("br label %jloop".into());
    g.emit("jloop:".into());
    let j = g.ins("load i64, ptr %j".into());
    let cont = if wrap {
        g.ins(format!("icmp ult i64 {j}, 6"))
    } else {
        g.ins(format!("icmp sge i64 {j}, 0"))
    };
    g.emit(format!("br i1 {cont}, label %jbody, label %jdone"));
    g.emit("jbody:".into());
    if wrap {
        g.emit("store i64 1, ptr %i".into());
    } else {
        g.emit("store i64 4, ptr %i".into());
    }
    g.emit("br label %iloop".into());
    g.emit("iloop:".into());
    let i = g.ins("load i64, ptr %i".into());
    let icont = if wrap {
        g.ins(format!("icmp ule i64 {i}, 4"))
    } else {
        g.ins(format!("icmp sge i64 {i}, 1"))
    };
    g.emit(format!("br i1 {icont}, label %ibody, label %idone"));
    g.emit("ibody:".into());
    let im1 = g.ins(format!("sub i64 {i}, 1"));
    let ioff = g.ins(format!("mul i64 {im1}, 8"));
    if wrap {
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %buf, ptr %a, i64 8, i1 false)".into());
        let rd = g.gep("%r", &ioff);
        let bd = g.gep("%buf", "8");
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {bd}, ptr {rd}, i64 8, i1 false)"));
        g.emit("call void @gab_aes_enc_expanded(ptr %rk, i64 14, ptr %buf, ptr %buf)".into());
        let ab = g.ins("load i64, ptr %buf".into());
        let anum = g.ins(format!("call i64 @llvm.bswap.i64(i64 {ab})"));
        let t = {
            let j4 = g.ins(format!("mul i64 {j}, 4"));
            g.ins(format!("add i64 {j4}, {i}"))
        };
        let ax = g.ins(format!("xor i64 {anum}, {t}"));
        let stored = g.ins(format!("call i64 @llvm.bswap.i64(i64 {ax})"));
        g.emit(format!("store i64 {stored}, ptr %a"));
        let srcb = g.gep("%buf", "8");
        let dstr = g.gep("%r", &ioff);
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dstr}, ptr {srcb}, i64 8, i1 false)"));
        let ni = g.ins(format!("add i64 {i}, 1"));
        g.emit(format!("store i64 {ni}, ptr %i"));
    } else {
        let t = {
            let j4 = g.ins(format!("mul i64 {j}, 4"));
            g.ins(format!("add i64 {j4}, {i}"))
        };
        let av = g.ins("load i64, ptr %a".into());
        let anum = g.ins(format!("call i64 @llvm.bswap.i64(i64 {av})"));
        let ax = g.ins(format!("xor i64 {anum}, {t}"));
        let stored = g.ins(format!("call i64 @llvm.bswap.i64(i64 {ax})"));
        g.emit(format!("store i64 {stored}, ptr %a"));
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %buf, ptr %a, i64 8, i1 false)".into());
        let rd = g.gep("%r", &ioff);
        let bd = g.gep("%buf", "8");
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {bd}, ptr {rd}, i64 8, i1 false)"));
        g.emit("call void @gab_aes_dec_expanded(ptr %rk, i64 14, ptr %buf, ptr %buf)".into());
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %buf, i64 8, i1 false)".into());
        let srcb = g.gep("%buf", "8");
        let dstr = g.gep("%r", &ioff);
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dstr}, ptr {srcb}, i64 8, i1 false)"));
        let ni = g.ins(format!("sub i64 {i}, 1"));
        g.emit(format!("store i64 {ni}, ptr %i"));
    }
    g.emit("br label %iloop".into());
    g.emit("idone:".into());
    if wrap {
        let nj = g.ins(format!("add i64 {j}, 1"));
        g.emit(format!("store i64 {nj}, ptr %j"));
    } else {
        let nj = g.ins(format!("sub i64 {j}, 1"));
        g.emit(format!("store i64 {nj}, ptr %j"));
    }
    g.emit("br label %jloop".into());
    g.emit("jdone:".into());
    if wrap {
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %a, i64 8, i1 false)".into());
        let od = g.gep("%out", "8");
        g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {od}, ptr %r, i64 32, i1 false)"));
        g.emit("ret void".into());
    } else {
        let mut acc = "0".to_string();
        for k in 0..8 {
            let at = g.ins(format!("getelementptr i8, ptr %a, i64 {k}"));
            let byte = g.ins(format!("load i8, ptr {at}"));
            let ivp = g.ins(format!("getelementptr i8, ptr %iv, i64 {k}"));
            let ivb = g.ins(format!("load i8, ptr {ivp}"));
            let x = g.ins(format!("xor i8 {byte}, {ivb}"));
            let xw = g.ins(format!("zext i8 {x} to i64"));
            acc = g.ins(format!("or i64 {acc}, {xw}"));
        }
        let eq = g.ins(format!("icmp eq i64 {acc}, 0"));
        g.emit(format!("br i1 {eq}, label %ok, label %bad"));
        g.emit("ok:".into());
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %r, i64 32, i1 false)".into());
        g.emit("ret i32 1".into());
        g.emit("bad:".into());
        g.emit("ret i32 0".into());
    }
    g.lines.push("}".into());
    g.lines.join("\n")
}

/// XTS-AES-256 (IEEE 1619): the 64-byte key is the tweak key then the data
/// key; the tweak is the 16-byte sector number, little-endian, encrypted
/// under the tweak key and multiplied by x in GF(2^128) after each block.
/// `len` is a multiple of 16 (the operation requires it).
fn xts_fn(decrypt: bool) -> String {
    let mut g = Gen::new();
    let name = if decrypt { "gab_aes_xts_dec" } else { "gab_aes_xts_enc" };
    let crypt = if decrypt { "gab_aes_dec_expanded" } else { "gab_aes_enc_expanded" };
    g.lines.push(format!("define void @{name}(ptr %key, ptr %twk, ptr %in, ptr %out, i64 %len) #9 {{"));
    g.lines.push("entry:".into());
    g.emit("%rk1 = alloca [240 x i8], align 16".into());
    g.emit("%rk2 = alloca [240 x i8], align 16".into());
    g.emit("call void @gab_aes256_expand(ptr %key, ptr %rk1)".into());
    let key2 = g.ins("getelementptr i8, ptr %key, i64 32".into());
    g.emit(format!("call void @gab_aes256_expand(ptr {key2}, ptr %rk2)"));
    g.emit("%pp = alloca [16 x i8], align 16".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %pp, ptr %twk, i64 16, i1 false)".into());
    g.emit("call void @gab_aes_enc_expanded(ptr %rk1, i64 14, ptr %pp, ptr %pp)".into());
    g.emit("%tmp = alloca [16 x i8], align 16".into());
    g.emit("%i = alloca i64, align 8".into());
    g.emit("store i64 0, ptr %i".into());
    g.emit("br label %loop".into());
    g.emit("loop:".into());
    let i = g.ins("load i64, ptr %i".into());
    let cont = g.ins(format!("icmp ult i64 {i}, %len"));
    g.emit(format!("br i1 {cont}, label %body, label %done"));
    g.emit("body:".into());
    let blk = g.gep("%in", &i);
    let ob = g.gep("%out", &i);
    let bin = g.load128(&blk);
    let tv = g.load128("%pp");
    let x1 = g.ins(format!("xor <2 x i64> {bin}, {tv}"));
    g.emit(format!("store <2 x i64> {x1}, ptr %tmp"));
    g.emit(format!("call void @{crypt}(ptr %rk2, i64 14, ptr %tmp, ptr %tmp)"));
    let cv = g.load128("%tmp");
    let x2 = g.ins(format!("xor <2 x i64> {cv}, {tv}"));
    g.emit(format!("store <2 x i64> {x2}, ptr {ob}"));
    // pp *= alpha: shift the little-endian polynomial left by one bit; a
    // carry out of the top byte xor's 0x87 into byte 0.
    let mut carry = "0".to_string();
    for b in 0..16 {
        let at = g.ins(format!("getelementptr i8, ptr %pp, i64 {b}"));
        let byte = g.ins(format!("load i8, ptr {at}"));
        let wide = g.ins(format!("zext i8 {byte} to i64"));
        let sh1 = g.ins(format!("shl i64 {wide}, 1"));
        let shifted = g.ins(format!("or i64 {sh1}, {carry}"));
        let ncarry = g.ins(format!("lshr i64 {shifted}, 8"));
        let nb = g.ins(format!("trunc i64 {shifted} to i8"));
        g.emit(format!("store i8 {nb}, ptr {at}"));
        carry = ncarry;
    }
    let carried = g.ins(format!("icmp ne i64 {carry}, 0"));
    let red = g.ins(format!("select i1 {carried}, i64 135, i64 0"));
    let p0 = g.ins("getelementptr i8, ptr %pp, i64 0".into());
    let b0 = g.ins(format!("load i8, ptr {p0}"));
    let b0w = g.ins(format!("zext i8 {b0} to i64"));
    let bx = g.ins(format!("xor i64 {b0w}, {red}"));
    let b0n = g.ins(format!("trunc i64 {bx} to i8"));
    g.emit(format!("store i8 {b0n}, ptr {p0}"));
    let ni = g.ins(format!("add i64 {i}, 16"));
    g.emit(format!("store i64 {ni}, ptr %i"));
    g.emit("br label %loop".into());
    g.emit("done:".into());
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}
