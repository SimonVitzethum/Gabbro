//! ChaCha20-Poly1305 (RFC 8439) as generated LLVM helper text: the block
//! function unrolled, Poly1305 in 26-bit limbs over i128 accumulators.
use super::aead::Gen;
use super::cx::*;

pub fn ensure(cx: &mut Cx) {
    for (name, text) in [
        ("gab_chacha_block", chacha_block_fn()),
        ("gab_poly1305", poly1305_fn()),
        ("gab_chacha20poly_enc", aead_fn(false)),
        ("gab_chacha20poly_dec", aead_fn(true)),
    ] {
        if cx.helper_seen.insert(name.into()) {
            cx.helpers.push(text);
        }
    }
}

fn rotl(g: &mut Gen, x: &str, n: i32) -> String {
    let lo = g.ins(format!("shl i32 {x}, {n}"));
    let hi = g.ins(format!("lshr i32 {x}, {}", 32 - n));
    g.ins(format!("or i32 {lo}, {hi}"))
}

fn qr(g: &mut Gen, st: &str, idx: [usize; 4], rots: [i32; 4]) {
    let load = |g: &mut Gen, i: usize| -> String {
        let p = g.ins(format!("getelementptr [16 x i32], ptr {st}, i64 0, i64 {i}"));
        g.ins(format!("load i32, ptr {p}"))
    };
    let store = |g: &mut Gen, i: usize, v: &str| {
        let p = g.ins(format!("getelementptr [16 x i32], ptr {st}, i64 0, i64 {i}"));
        g.emit(format!("store i32 {v}, ptr {p}"));
    };
    let (a, b, c, d) = (idx[0], idx[1], idx[2], idx[3]);
    let step = |g: &mut Gen, x: usize, y: usize, z: usize, r: i32, w: usize| {
        let vx = load(g, x);
        let vy = load(g, y);
        let s = g.ins(format!("add i32 {vx}, {vy}"));
        store(g, x, &s);
        let vz = load(g, z);
        let t = g.ins(format!("xor i32 {vz}, {s}"));
        let t = rotl(g, &t, r);
        store(g, z, &t);
        let _ = w;
    };
    step(g, a, b, d, rots[0], c);
    step(g, c, d, b, rots[1], a);
    step(g, a, b, d, rots[2], c);
    step(g, c, d, b, rots[3], a);
}

fn chacha_block_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_chacha_block(ptr %st, ptr %out) {".into());
    g.lines.push("entry:".into());
    g.emit("%init = alloca [16 x i32], align 16".into());
    g.emit("%work = alloca [16 x i32], align 16".into());
    for i in 0..16 {
        let ps = g.ins(format!("getelementptr [16 x i32], ptr %st, i64 0, i64 {i}"));
        let v = g.ins(format!("load i32, ptr {ps}"));
        let pi = g.ins(format!("getelementptr [16 x i32], ptr %init, i64 0, i64 {i}"));
        g.emit(format!("store i32 {v}, ptr {pi}"));
        let pw = g.ins(format!("getelementptr [16 x i32], ptr %work, i64 0, i64 {i}"));
        g.emit(format!("store i32 {v}, ptr {pw}"));
    }
    for _ in 0..10 {
        qr(&mut g, "%work", [0, 4, 8, 12], [16, 12, 8, 7]);
        qr(&mut g, "%work", [1, 5, 9, 13], [16, 12, 8, 7]);
        qr(&mut g, "%work", [2, 6, 10, 14], [16, 12, 8, 7]);
        qr(&mut g, "%work", [3, 7, 11, 15], [16, 12, 8, 7]);
        qr(&mut g, "%work", [0, 5, 10, 15], [16, 12, 8, 7]);
        qr(&mut g, "%work", [1, 6, 11, 12], [16, 12, 8, 7]);
        qr(&mut g, "%work", [2, 7, 8, 13], [16, 12, 8, 7]);
        qr(&mut g, "%work", [3, 4, 9, 14], [16, 12, 8, 7]);
    }
    for i in 0..16 {
        let ps = g.ins(format!("getelementptr [16 x i32], ptr %work, i64 0, i64 {i}"));
        let v = g.ins(format!("load i32, ptr {ps}"));
        let pi = g.ins(format!("getelementptr [16 x i32], ptr %init, i64 0, i64 {i}"));
        let iv = g.ins(format!("load i32, ptr {pi}"));
        let s = g.ins(format!("add i32 {v}, {iv}"));
        let po = g.ins(format!("getelementptr i8, ptr %out, i64 {}", i * 4));
        g.emit(format!("store i32 {s}, ptr {po}"));
    }
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn limb(g: &mut Gen, slot: &str, i: usize) -> String {
    let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
    g.ins(format!("load i64, ptr {p}"))
}

fn put_limb(g: &mut Gen, slot: &str, i: usize, v: &str) {
    let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
    g.emit(format!("store i64 {v}, ptr {p}"));
}

fn addv(g: &mut Gen, xs: &[String]) -> String {
    let mut acc = xs[0].clone();
    for x in &xs[1..] {
        acc = g.ins(format!("add i128 {acc}, {x}"));
    }
    acc
}

fn tow_(g: &mut Gen, x: &str) -> String {
    g.ins(format!("zext i64 {x} to i128"))
}

fn poly_block(g: &mut Gen, full: &str) {
    // t0..t3 from %pbuf
    let mut t: Vec<String> = Vec::new();
    for k in 0..4 {
        let p = g.gep("%pbuf", &format!("{}", k * 4));
        t.push(g.ins(format!("load i32, ptr {p}")));
    }
    let t0 = g.ins(format!("zext i32 {} to i64", t[0]));
    let t1 = g.ins(format!("zext i32 {} to i64", t[1]));
    let t2 = g.ins(format!("zext i32 {} to i64", t[2]));
    let t3 = g.ins(format!("zext i32 {} to i64", t[3]));
    let a0 = g.ins(format!("and i64 {t0}, 67108863"));
    let a1x = g.ins(format!("lshr i64 {t0}, 26"));
    let a1y = g.ins(format!("shl i64 {t1}, 6"));
    let a1z = g.ins(format!("or i64 {a1x}, {a1y}"));
    let a1 = g.ins(format!("and i64 {a1z}, 67108863"));
    let a2x = g.ins(format!("lshr i64 {t1}, 20"));
    let a2y = g.ins(format!("shl i64 {t2}, 12"));
    let a2z = g.ins(format!("or i64 {a2x}, {a2y}"));
    let a2 = g.ins(format!("and i64 {a2z}, 67108863"));
    let a3x = g.ins(format!("lshr i64 {t2}, 14"));
    let a3y = g.ins(format!("shl i64 {t3}, 18"));
    let a3z = g.ins(format!("or i64 {a3x}, {a3y}"));
    let a3 = g.ins(format!("and i64 {a3z}, 67108863"));
    let a4base = g.ins(format!("lshr i64 {t3}, 8"));
    let a4 = {
        let bit = g.ins("select i1 %fullx, i64 16777216, i64 0".replace("%fullx", full));
        g.ins(format!("or i64 {a4base}, {bit}"))
    };
    let h: Vec<String> = (0..5).map(|i| limb(g, "%h", i)).collect();
    let r: Vec<String> = (0..5).map(|i| limb(g, "%r", i)).collect();
    let s: Vec<String> = (1..5).map(|i| {
        let v = r[i].clone();
        g.ins(format!("mul i64 {v}, 5"))
    }).collect();
    let adds = [a0, a1, a2, a3, a4];
    let hh: Vec<String> = (0..5).map(|i| g.ins(format!("add i64 {}, {}", h[i], adds[i]))).collect();
    let mul = |g: &mut Gen, a: &str, b: &str| -> String {
        let x = tow_(g, a);
        let y = tow_(g, b);
        g.ins(format!("mul i128 {x}, {y}"))
    };
    // Each row: (h index, is s = 5r, other index) from the Poly1305 reduction.
    let rows: [[(usize, bool, usize); 5]; 5] = [
        [(0, false, 0), (1, true, 3), (2, true, 2), (3, true, 1), (4, true, 0)],
        [(0, false, 1), (1, false, 0), (2, true, 3), (3, true, 2), (4, true, 1)],
        [(0, false, 2), (1, false, 1), (2, false, 0), (3, true, 3), (4, true, 2)],
        [(0, false, 3), (1, false, 2), (2, false, 1), (3, false, 0), (4, true, 3)],
        [(0, false, 4), (1, false, 3), (2, false, 2), (3, false, 1), (4, false, 0)],
    ];
    let mut d: Vec<String> = Vec::new();
    for row in &rows {
        let mut terms: Vec<String> = Vec::new();
        for &(hi, is_s, si) in row.iter() {
            let other: &String = if is_s { &s[si] } else { &r[si] };
            terms.push(mul(g, &hh[hi], other));
        }
        d.push(addv(g, &terms));
    }
    let mut out: Vec<String> = Vec::new();
    for i in 0..5 {
        let c = g.ins(format!("lshr i128 {}, 26", d[i]));
        let low = g.ins(format!("trunc i128 {} to i64", d[i]));
        let low = g.ins(format!("and i64 {low}, 67108863"));
        out.push(low);
        if i < 4 {
            d[i + 1] = g.ins(format!("add i128 {}, {c}", d[i + 1]));
        } else {
            let c5 = g.ins(format!("mul i128 {c}, 5"));
            let slot0 = limb(g, "%h", 0);
            let _ = slot0;
            out.push(c5);
        }
    }
    // out[5] is carry*5 from limb 4, folded into limb 0 through its carry.
    let h0raw = g.ins(format!("zext i64 {} to i128", out[0]));
    let h0sum = g.ins(format!("add i128 {h0raw}, {}", out[5]));
    let c = g.ins(format!("lshr i128 {h0sum}, 26"));
    let h0 = g.ins(format!("trunc i128 {h0sum} to i64"));
    let h0 = g.ins(format!("and i64 {h0}, 67108863"));
    let c64 = g.ins(format!("trunc i128 {c} to i64"));
    let h1n = g.ins(format!("add i64 {}, {c64}", out[1]));
    put_limb(g, "%h", 0, &h0);
    for i in 1..5 {
        put_limb(g, "%h", i, &out[i]);
    }
    put_limb(g, "%h", 1, &h1n);
}

fn poly_feed(g: &mut Gen, seg: &str, seglen: &str, tag: &str) {
    let loop_bb = format!("{tag}ploop");
    let body_bb = format!("{tag}pbody");
    let comp_bb = format!("{tag}pcomp");
    let done_bb = format!("{tag}pdone");
    g.emit(format!("store i64 0, ptr %pidx"));
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{loop_bb}:"));
    let idx = g.ins("load i64, ptr %pidx".into());
    let more = g.ins(format!("icmp ult i64 {idx}, {seglen}"));
    g.emit(format!("br i1 {more}, label %{body_bb}, label %{done_bb}"));
    g.emit(format!("{body_bb}:"));
    let hav = g.ins("load i64, ptr %have".into());
    let space = g.ins(format!("sub i64 16, {hav}"));
    let left = g.ins(format!("sub i64 {seglen}, {idx}"));
    let le = g.ins(format!("icmp ule i64 {space}, {left}"));
    let take = g.ins(format!("select i1 {le}, i64 {space}, i64 {left}"));
    let dst = g.gep("%pbuf", &hav);
    let src = g.gep(seg, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 {take}, i1 false)"));
    let nhav = g.ins(format!("add i64 {hav}, {take}"));
    g.emit(format!("store i64 {nhav}, ptr %have"));
    let ni = g.ins(format!("add i64 {idx}, {take}"));
    g.emit(format!("store i64 {ni}, ptr %pidx"));
    let full = g.ins(format!("icmp eq i64 {nhav}, 16"));
    g.emit(format!("br i1 {full}, label %{comp_bb}, label %{loop_bb}"));
    g.emit(format!("{comp_bb}:"));
    poly_block(g, "true");
    g.emit("call void @llvm.memset.p0.i64(ptr %pbuf, i8 0, i64 16, i1 false)".into());
    g.emit("store i64 0, ptr %have".into());
    g.emit(format!("br label %{loop_bb}"));
    g.emit(format!("{done_bb}:"));
}

fn poly1305_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_poly1305(ptr %key, ptr %d0, i64 %l0, ptr %d1, i64 %l1, ptr %d2, i64 %l2, ptr %d3, i64 %l3, ptr %d4, i64 %l4, ptr %out) {".into());
    g.lines.push("entry:".into());
    for a in ["%h = alloca [5 x i64], align 8", "%r = alloca [5 x i64], align 8", "%pbuf = alloca [16 x i8], align 16", "%have = alloca i64, align 8", "%pidx = alloca i64, align 8"] {
        g.emit(a.to_string());
    }
    g.emit("call void @llvm.memset.p0.i64(ptr %h, i8 0, i64 40, i1 false)".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %pbuf, i8 0, i64 16, i1 false)".into());
    g.emit("store i64 0, ptr %have".into());
    // clamped r limbs from key[0..16]
    let mut t: Vec<String> = Vec::new();
    for k in 0..4 {
        let p = g.gep("%key", &format!("{}", k * 4));
        let v = g.ins(format!("load i32, ptr {p}"));
        t.push(g.ins(format!("zext i32 {v} to i64")));
    }
    let r0 = g.ins(format!("and i64 {}, 67108863", t[0]));
    let r1x = g.ins(format!("lshr i64 {}, 26", t[0]));
    let r1y = g.ins(format!("shl i64 {}, 6", t[1]));
    let r1z = g.ins(format!("or i64 {r1x}, {r1y}"));
    let r1 = g.ins(format!("and i64 {r1z}, 67108611"));
    let r2x = g.ins(format!("lshr i64 {}, 20", t[1]));
    let r2y = g.ins(format!("shl i64 {}, 12", t[2]));
    let r2z = g.ins(format!("or i64 {r2x}, {r2y}"));
    let r2 = g.ins(format!("and i64 {r2z}, 67092735"));
    let r3x = g.ins(format!("lshr i64 {}, 14", t[2]));
    let r3y = g.ins(format!("shl i64 {}, 18", t[3]));
    let r3z = g.ins(format!("or i64 {r3x}, {r3y}"));
    let r3 = g.ins(format!("and i64 {r3z}, 66076671"));
    let r4x = g.ins(format!("lshr i64 {}, 8", t[3]));
    let r4 = g.ins(format!("and i64 {r4x}, 1048575"));
    for (i, v) in [r0, r1, r2, r3, r4].iter().enumerate() {
        put_limb(&mut g, "%r", i, v);
    }
    for i in 0..5 {
        poly_feed(&mut g, &format!("%d{i}"), &format!("%l{i}"), &format!("s{i}"));
    }
    // final partial block, if any bytes stand in the buffer
    let hav = g.ins("load i64, ptr %have".into());
    let any = g.ins(format!("icmp ugt i64 {hav}, 0"));
    g.emit(format!("br i1 {any}, label %plast, label %pfin"));
    g.emit("plast:".into());
    let ap = g.gep("%pbuf", &hav);
    g.emit(format!("store i8 1, ptr {ap}"));
    poly_block(&mut g, "false");
    g.emit("br label %pfin".into());
    g.emit("pfin:".into());
    // full carry propagation
    let mut h: Vec<String> = (0..5).map(|i| limb(&mut g, "%h", i)).collect();
    for i in 0..5 {
        let c = g.ins(format!("lshr i64 {}, 26", h[i]));
        let low = g.ins(format!("and i64 {}, 67108863", h[i]));
        h[i] = low;
        if i < 4 {
            h[i + 1] = g.ins(format!("add i64 {}, {c}", h[i + 1]));
        } else {
            let c5 = g.ins(format!("mul i64 {c}, 5"));
            h[0] = g.ins(format!("add i64 {}, {c5}", h[0]));
        }
    }
    // one more carry from limb 0 (the *5 fold can spill again)
    let c = g.ins(format!("lshr i64 {}, 26", h[0]));
    h[0] = g.ins(format!("and i64 {}, 67108863", h[0]));
    h[1] = g.ins(format!("add i64 {}, {c}", h[1]));
    // g = h + 5 - p; select g when it did not go negative. Limb 4 of g is not
    // masked before the subtraction: masking it would flip the sign test
    // exactly when h4 + carry reaches 2^26.
    let mut gg: Vec<String> = Vec::new();
    let mut carry = "5".to_string();
    let mut carry4 = "0".to_string();
    for i in 0..5 {
        let s = g.ins(format!("add i64 {}, {carry}", h[i]));
        let low = g.ins(format!("and i64 {s}, 67108863"));
        carry = g.ins(format!("lshr i64 {s}, 26"));
        if i == 3 {
            carry4 = carry.clone();
        }
        gg.push(low);
    }
    let g4raw = g.ins(format!("add i64 {}, {carry4}", h[4]));
    let g4 = g.ins(format!("sub i64 {g4raw}, 67108864"));
    gg[4] = g4.clone();
    let neg = g.ins(format!("icmp slt i64 {g4}, 0"));
    let mut sel: Vec<String> = Vec::new();
    for i in 0..5 {
        sel.push(g.ins(format!("select i1 {neg}, i64 {}, i64 {}", h[i], gg[i])));
    }
    // pack limbs to four words, add key[16..32], store little-endian
    let w0a = g.ins(format!("shl i64 {}, 26", sel[1]));
    let w0 = g.ins(format!("or i64 {}, {w0a}", sel[0]));
    let w1a = g.ins(format!("lshr i64 {}, 6", sel[1]));
    let w1b = g.ins(format!("shl i64 {}, 20", sel[2]));
    let w1 = g.ins(format!("or i64 {w1a}, {w1b}"));
    let w2a = g.ins(format!("lshr i64 {}, 12", sel[2]));
    let w2b = g.ins(format!("shl i64 {}, 14", sel[3]));
    let w2 = g.ins(format!("or i64 {w2a}, {w2b}"));
    let w3a = g.ins(format!("lshr i64 {}, 18", sel[3]));
    let w3b = g.ins(format!("shl i64 {}, 8", sel[4]));
    let w3 = g.ins(format!("or i64 {w3a}, {w3b}"));
    let mut carry = "0".to_string();
    for (i, w) in [w0, w1, w2, w3].iter().enumerate() {
        let sp = g.gep("%key", &format!("{}", 16 + i * 4));
        let sv = g.ins(format!("load i32, ptr {sp}"));
        let sw = g.ins(format!("zext i32 {sv} to i64"));
        let wt = g.ins(format!("trunc i64 {w} to i32"));
        let wz = g.ins(format!("zext i32 {wt} to i64"));
        let t1 = g.ins(format!("add i64 {wz}, {sw}"));
        let t2 = g.ins(format!("add i64 {t1}, {carry}"));
        let low = g.ins(format!("trunc i64 {t2} to i32"));
        carry = g.ins(format!("lshr i64 {t2}, 32"));
        let op = g.gep("%out", &format!("{}", i * 4));
        g.emit(format!("store i32 {low}, ptr {op}"));
    }
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn aead_fn(dec: bool) -> String {
    let mut g = Gen::new();
    let sig = if dec {
        "define i32 @gab_chacha20poly_dec(ptr %key, ptr %nonce, ptr %aad, i64 %alen, ptr %in, i64 %inlen, ptr %out, ptr %tag) {"
    } else {
        "define void @gab_chacha20poly_enc(ptr %key, ptr %nonce, ptr %aad, i64 %alen, ptr %plain, i64 %plen, ptr %ct, ptr %tag) {"
    };
    g.lines.push(sig.into());
    g.lines.push("entry:".into());
    for a in ["%st = alloca [16 x i32], align 16", "%st0 = alloca [16 x i32], align 16", "%ks = alloca [64 x i8], align 16", "%pk = alloca [32 x i8], align 16", "%pbuf = alloca [16 x i8], align 16", "%xbuf = alloca [16 x i8], align 16", "%pad = alloca [16 x i8], align 16", "%lenb = alloca [16 x i8], align 16", "%exp = alloca [16 x i8], align 16"] {
        g.emit(a.to_string());
    }
    g.emit("%cidx = alloca i64, align 8".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %pad, i8 0, i64 16, i1 false)".into());
    // state: constants, key words, counter 1, nonce words
    let consts: [i32; 4] = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574];
    for (i, c) in consts.iter().enumerate() {
        for st in ["%st", "%st0"] {
            let p = g.ins(format!("getelementptr [16 x i32], ptr {st}, i64 0, i64 {i}"));
            g.emit(format!("store i32 {c}, ptr {p}"));
        }
    }
    for i in 0..8 {
        let kp = g.gep("%key", &format!("{}", i * 4));
        let kw = g.ins(format!("load i32, ptr {kp}"));
        for st in ["%st", "%st0"] {
            let p = g.ins(format!("getelementptr [16 x i32], ptr {st}, i64 0, i64 {}", 4 + i));
            g.emit(format!("store i32 {kw}, ptr {p}"));
        }
    }
    for i in 0..3 {
        let np = g.gep("%nonce", &format!("{}", i * 4));
        let nw = g.ins(format!("load i32, ptr {np}"));
        for st in ["%st", "%st0"] {
            let p = g.ins(format!("getelementptr [16 x i32], ptr {st}, i64 0, i64 {}", 13 + i));
            g.emit(format!("store i32 {nw}, ptr {p}"));
        }
    }
    let c1 = g.ins("getelementptr [16 x i32], ptr %st, i64 0, i64 12".into());
    g.emit("store i32 1, ptr %c1x".replace("%c1x", &c1));
    let c0 = g.ins("getelementptr [16 x i32], ptr %st0, i64 0, i64 12".into());
    g.emit(format!("store i32 0, ptr {c0}"));
    g.emit("call void @gab_chacha_block(ptr %st0, ptr %pk)".into());
    let (in_ptr, in_len) = if dec { ("%in", "%inlen") } else { ("%plain", "%plen") };
    let dst = if dec { "%out" } else { "%ct" };
    if dec {
        // tag first: poly1305(aad||pad||ct||pad||lens)
        poly_aead_tag(&mut g, in_ptr, in_len);
        let mut acc = "0".to_string();
        for k in 0..16 {
            let ea = g.gep("%exp", &k.to_string());
            let ta = g.gep("%tag", &k.to_string());
            let eb = g.ins(format!("load i8, ptr {ea}"));
            let tb = g.ins(format!("load i8, ptr {ta}"));
            let d = g.ins(format!("xor i8 {eb}, {tb}"));
            let dw = g.ins(format!("zext i8 {d} to i64"));
            acc = g.ins(format!("or i64 {acc}, {dw}"));
        }
        let eq = g.ins(format!("icmp eq i64 {acc}, 0"));
        g.emit(format!("br i1 {eq}, label %cok, label %cbad"));
        g.emit("cok:".into());
        ctr_loop(&mut g, in_ptr, in_len, dst);
        g.emit("ret i32 1".into());
        g.emit("cbad:".into());
        g.emit("ret i32 0".into());
    } else {
        ctr_loop(&mut g, in_ptr, in_len, dst);
        poly_aead_tag(&mut g, "%ct", "%plen");
        g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %tag, ptr %exp, i64 16, i1 false)".into());
        g.emit("ret void".into());
    }
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn poly_aead_tag(g: &mut Gen, ct_ptr: &str, ct_len: &str) {
    let apad = {
        let m = g.ins("and i64 %alen, 15".into());
        let s = g.ins(format!("sub i64 16, {m}"));
        g.ins(format!("and i64 {s}, 15"))
    };
    let clen = if ct_len == "%plen" {
        g.ins("and i64 %plen, 15".into())
    } else {
        g.ins("and i64 %inlen, 15".into())
    };
    let cpad = {
        let s = g.ins(format!("sub i64 16, {clen}"));
        g.ins(format!("and i64 {s}, 15"))
    };
    // lengths are little-endian in the Poly1305 input
    g.emit("store i64 %alen, ptr %lenb".into());
    let lp = g.gep("%lenb", "8");
    g.emit(format!("store i64 {ct_len}, ptr {lp}"));
    g.emit(format!("call void @gab_poly1305(ptr %pk, ptr %aad, i64 %alen, ptr %pad, i64 {apad}, ptr {ct_ptr}, i64 {ct_len}, ptr %pad, i64 {cpad}, ptr %lenb, i64 16, ptr %exp)"));
}

fn ctr_loop(g: &mut Gen, src: &str, srclen: &str, dst: &str) {
    g.emit("store i64 0, ptr %cidx".into());
    g.emit("%blkoff = alloca i64, align 8".into());
    g.emit("store i64 0, ptr %blkoff".into());
    g.emit("br label %ctrloop".into());
    g.emit("ctrloop:".into());
    let idx = g.ins("load i64, ptr %cidx".into());
    let more = g.ins(format!("icmp ult i64 {idx}, {srclen}"));
    g.emit(format!("br i1 {more}, label %ctrbody, label %ctrdone"));
    g.emit("ctrbody:".into());
    let boff = g.ins("load i64, ptr %blkoff".into());
    let fresh = g.ins(format!("icmp eq i64 {boff}, 0"));
    g.emit(format!("br i1 {fresh}, label %ctrblk, label %ctruse"));
    g.emit("ctrblk:".into());
    g.emit("call void @gab_chacha_block(ptr %st, ptr %ks)".into());
    let cp = g.ins("getelementptr [16 x i32], ptr %st, i64 0, i64 12".into());
    let cv = g.ins(format!("load i32, ptr {cp}"));
    let nv = g.ins(format!("add i32 {cv}, 1"));
    g.emit(format!("store i32 {nv}, ptr {cp}"));
    g.emit("br label %ctruse".into());
    g.emit("ctruse:".into());
    let boff = g.ins("load i64, ptr %blkoff".into());
    g.emit("call void @llvm.memset.p0.i64(ptr %pbuf, i8 0, i64 16, i1 false)".into());
    let left = g.ins(format!("sub i64 {srclen}, {idx}"));
    let le16 = g.ins(format!("icmp ule i64 16, {left}"));
    let take = g.ins(format!("select i1 {le16}, i64 16, i64 {left}"));
    let srcp = g.gep(src, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %pbuf, ptr {srcp}, i64 {take}, i1 false)"));
    for k in 0..16 {
        let pa = g.gep("%pbuf", &k.to_string());
        let koff = g.ins(format!("add i64 {boff}, {k}"));
        let ka = g.gep("%ks", &koff);
        let pb = g.ins(format!("load i8, ptr {pa}"));
        let kb = g.ins(format!("load i8, ptr {ka}"));
        let xb = g.ins(format!("xor i8 {pb}, {kb}"));
        let xa = g.gep("%xbuf", &k.to_string());
        g.emit(format!("store i8 {xb}, ptr {xa}"));
    }
    let dstp = g.gep(dst, &idx);
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dstp}, ptr %xbuf, i64 {take}, i1 false)"));
    let nboff = g.ins(format!("add i64 {boff}, 16"));
    let is64 = g.ins(format!("icmp eq i64 {nboff}, 64"));
    let wrapped = g.ins(format!("select i1 {is64}, i64 0, i64 {nboff}"));
    g.emit(format!("store i64 {wrapped}, ptr %blkoff"));
    let ni = g.ins(format!("add i64 {idx}, {take}"));
    g.emit(format!("store i64 {ni}, ptr %cidx"));
    g.emit("br label %ctrloop".into());
    g.emit("ctrdone:".into());
}
