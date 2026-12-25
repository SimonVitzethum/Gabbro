//! X25519 (RFC 7748) as generated LLVM helper text: five 51-bit limbs over
//! i128 products, a Montgomery ladder whose steps are straight-line limb
//! arithmetic between stack slots, inversion by Fermat exponentiation in a
//! loop. Constant time in the scalar: swaps are masked selects, never branches.
use super::aead::Gen;
use super::cx::*;

pub fn ensure(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_x25519".into()) {
        cx.helpers.push(x25519_fn());
    }
}

const MASK51: i64 = (1i64 << 51) - 1;
const P51: i64 = (1i64 << 51) - 19;

fn load5(g: &mut Gen, slot: &str) -> Vec<String> {
    (0..5).map(|i| {
        let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
        g.ins(format!("load i64, ptr {p}"))
    }).collect()
}

fn store5(g: &mut Gen, slot: &str, v: &[String]) {
    for i in 0..5 {
        let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
        g.emit(format!("store i64 {}, ptr {p}", v[i]));
    }
}

fn add5(g: &mut Gen, a: &[String], b: &[String]) -> Vec<String> {
    (0..5).map(|i| g.ins(format!("add i64 {}, {}", a[i], b[i]))).collect()
}

fn sub5(g: &mut Gen, a: &[String], b: &[String]) -> Vec<String> {
    // a + 2p - b limbwise, staying positive. p in 51-bit limbs is P51 then
    // MASK51 four times, since p = 2^255 - 19.
    let adds = [2 * P51, 2 * MASK51, 2 * MASK51, 2 * MASK51, 2 * MASK51];
    (0..5).map(|i| {
        let t = g.ins(format!("add i64 {}, {}", a[i], adds[i]));
        g.ins(format!("sub i64 {t}, {}", b[i]))
    }).collect()
}

fn mul5(g: &mut Gen, a: &[String], b: &[String]) -> Vec<String> {
    let w = |g: &mut Gen, x: &str| g.ins(format!("zext i64 {x} to i128"));
    let prod = |g: &mut Gen, i: usize, j: usize| -> String {
        let x = w(g, &a[i]);
        let y = w(g, &b[j]);
        g.ins(format!("mul i128 {x}, {y}"))
    };
    // d[k] with the 19-fold for wrapped indices, products computed in order.
    let terms: [[(usize, usize, bool); 5]; 5] = [
        [(0, 0, false), (1, 4, true), (2, 3, true), (3, 2, true), (4, 1, true)],
        [(0, 1, false), (1, 0, false), (2, 4, true), (3, 3, true), (4, 2, true)],
        [(0, 2, false), (1, 1, false), (2, 0, false), (3, 4, true), (4, 3, true)],
        [(0, 3, false), (1, 2, false), (2, 1, false), (3, 0, false), (4, 4, true)],
        [(0, 4, false), (1, 3, false), (2, 2, false), (3, 1, false), (4, 0, false)],
    ];
    let mut d: Vec<String> = Vec::new();
    for row in &terms {
        let mut acc: Option<String> = None;
        for &(i, j, fold) in row.iter() {
            let mut t = prod(g, i, j);
            if fold {
                t = g.ins(format!("mul i128 {t}, 19"));
            }
            acc = Some(match acc {
                None => t,
                Some(prev) => g.ins(format!("add i128 {prev}, {t}")),
            });
        }
        d.push(acc.expect("a row"));
    }
    // carry chain
    let mut out: Vec<String> = Vec::new();
    let mut carry_in = "0".to_string();
    for i in 0..5 {
        let summed = if carry_in == "0" {
            d[i].clone()
        } else {
            g.ins(format!("add i128 {}, {carry_in}", d[i]))
        };
        let c = g.ins(format!("lshr i128 {summed}, 51"));
        let low = g.ins(format!("trunc i128 {summed} to i64"));
        let low = g.ins(format!("and i64 {low}, {MASK51}"));
        out.push(low);
        carry_in = c;
    }
    // carry from the top limb folds back times 19 into limb 0
    let c19 = g.ins(format!("mul i128 {carry_in}, 19"));
    let base = g.ins(format!("zext i64 {} to i128", out[0]));
    let s = g.ins(format!("add i128 {base}, {c19}"));
    let c = g.ins(format!("lshr i128 {s}, 51"));
    let low = g.ins(format!("trunc i128 {s} to i64"));
    out[0] = g.ins(format!("and i64 {low}, {MASK51}"));
    let c64 = g.ins(format!("trunc i128 {c} to i64"));
    out[1] = g.ins(format!("add i64 {}, {c64}", out[1]));
    out
}

fn sqr5(g: &mut Gen, a: &[String]) -> Vec<String> {
    mul5(g, a, a)
}

fn cswap(g: &mut Gen, a_slot: &str, b_slot: &str, swap: &str) {
    let mask = g.ins(format!("sub i64 0, {swap}"));
    let a = load5(g, a_slot);
    let b = load5(g, b_slot);
    let mut na = Vec::new();
    let mut nb = Vec::new();
    for i in 0..5 {
        let x = g.ins(format!("xor i64 {}, {}", a[i], b[i]));
        let t = g.ins(format!("and i64 {x}, {mask}"));
        na.push(g.ins(format!("xor i64 {}, {t}", a[i])));
        nb.push(g.ins(format!("xor i64 {}, {t}", b[i])));
    }
    store5(g, a_slot, &na);
    store5(g, b_slot, &nb);
}

fn decode_u(g: &mut Gen, src: &str, dst: &str) {
    // copy with the top bit masked, then take 51-bit limbs at their bit offsets
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 32, i1 false)"));
    let last = g.gep(dst, "31");
    let b = g.ins(format!("load i8, ptr {last}"));
    let m = g.ins(format!("and i8 {b}, 127"));
    g.emit(format!("store i8 {m}, ptr {last}"));
    let offs = [(0usize, 0i32), (6, 3), (12, 6), (19, 1), (25, 4)];
    for (i, (off, shift)) in offs.iter().enumerate() {
        let p = g.gep(dst, &format!("{off}"));
        let w = g.ins(format!("load i64, ptr {p}"));
        let v = if *shift == 0 {
            g.ins(format!("and i64 {w}, {MASK51}"))
        } else {
            let s = g.ins(format!("lshr i64 {w}, {shift}"));
            g.ins(format!("and i64 {s}, {MASK51}"))
        };
        let dp = g.ins(format!("getelementptr i64, ptr {dst}, i64 {}", 32 + i));
        g.emit(format!("store i64 {v}, ptr {dp}"));
    }
}

fn x25519_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define i32 @gab_x25519(ptr %scalar, ptr %u, ptr %out) {".into());
    g.lines.push("entry:".into());
    for a in [
        "%sc = alloca [32 x i8], align 16",
        "%uu = alloca [37 x i64], align 16",
        "%x1 = alloca [5 x i64], align 16",
        "%z1 = alloca [5 x i64], align 16",
        "%x2 = alloca [5 x i64], align 16",
        "%z2 = alloca [5 x i64], align 16",
        "%aa = alloca [5 x i64], align 16",
        "%bb = alloca [5 x i64], align 16",
        "%cc = alloca [5 x i64], align 16",
        "%dd = alloca [5 x i64], align 16",
        "%ee = alloca [5 x i64], align 16",
        "%da = alloca [5 x i64], align 16",
        "%cb = alloca [5 x i64], align 16",
        "%tm = alloca [5 x i64], align 16",
        "%res = alloca [5 x i64], align 16",
        "%base = alloca [5 x i64], align 16",
        "%exp = alloca [32 x i8], align 16",
    ] {
        g.emit(a.to_string());
    }
    g.emit("%swap = alloca i64, align 8".into());
    g.emit("%idx = alloca i64, align 8".into());
    // clamped scalar copy
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %sc, ptr %scalar, i64 32, i1 false)".into());
    let b0 = g.ins("load i8, ptr %sc".into());
    let b0 = g.ins(format!("and i8 {b0}, 248"));
    g.emit(format!("store i8 {b0}, ptr %sc"));
    let b31 = g.gep("%sc", "31");
    let b31v = g.ins(format!("load i8, ptr {b31}"));
    let b31a = g.ins(format!("and i8 {b31v}, 127"));
    let b31b = g.ins(format!("or i8 {b31a}, 64"));
    g.emit(format!("store i8 {b31b}, ptr {b31}"));
    // exponent p-2 = 2^255-21 little-endian bytes
    for i in 0..32 {
        let byte: u8 = if i == 0 { 0xeb } else if i == 31 { 0x7f } else { 0xff };
        let at = g.gep("%exp", &i.to_string());
        g.emit(format!("store i8 {byte}, ptr {at}"));
    }
    decode_u(&mut g, "%u", "%uu");
    // x2 = u limbs (stored %uu offset 32..37 as i64 elements), z2 = 1
    for i in 0..5 {
        let p = g.ins(format!("getelementptr i64, ptr %uu, i64 {}", 32 + i));
        let v = g.ins(format!("load i64, ptr {p}"));
        let dp = g.ins(format!("getelementptr i64, ptr %x2, i64 {i}"));
        g.emit(format!("store i64 {v}, ptr {dp}"));
    }
    let one = ["1".to_string(), "0".into(), "0".into(), "0".into(), "0".into()];
    let zero: Vec<String> = (0..5).map(|_| "0".to_string()).collect();
    store5(&mut g, "%x1", &one);
    store5(&mut g, "%z1", &zero);
    store5(&mut g, "%z2", &one);
    g.emit("store i64 0, ptr %swap".into());
    g.emit("store i64 254, ptr %idx".into());
    g.emit("br label %loop".into());
    g.emit("loop:".into());
    let idx = g.ins("load i64, ptr %idx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %body, label %done"));
    g.emit("body:".into());
    let byte_at = g.ins(format!("udiv i64 {idx}, 8"));
    let bit_in = g.ins(format!("urem i64 {idx}, 8"));
    let bp = g.gep("%sc", &byte_at);
    let byte = g.ins(format!("load i8, ptr {bp}"));
    let bw = g.ins(format!("zext i8 {byte} to i64"));
    let shifted = g.ins(format!("lshr i64 {bw}, {bit_in}"));
    let kbit = g.ins(format!("and i64 {shifted}, 1"));
    let prev = g.ins("load i64, ptr %swap".into());
    let swap = g.ins(format!("xor i64 {kbit}, {prev}"));
    g.emit(format!("store i64 {kbit}, ptr %swap"));
    cswap(&mut g, "%x1", "%x2", &swap);
    cswap(&mut g, "%z1", "%z2", &swap);
    // ladder step
    let x1 = load5(&mut g, "%x1");
    let z1 = load5(&mut g, "%z1");
    let x2 = load5(&mut g, "%x2");
    let z2 = load5(&mut g, "%z2");
    let a = add5(&mut g, &x1, &z1);
    let b = sub5(&mut g, &x1, &z1);
    let aa = sqr5(&mut g, &a);
    let bb = sqr5(&mut g, &b);
    let e = sub5(&mut g, &aa, &bb);
    let c = add5(&mut g, &x2, &z2);
    let d = sub5(&mut g, &x2, &z2);
    let da = mul5(&mut g, &d, &a);
    let cb = mul5(&mut g, &c, &b);
    let x3 = add5(&mut g, &da, &cb);
    let x2n = sqr5(&mut g, &x3);
    let dmb = sub5(&mut g, &da, &cb);
    let z3a = sqr5(&mut g, &dmb);
    let k121665: Vec<String> = ["121665".to_string(), "0".into(), "0".into(), "0".into(), "0".into()].to_vec();
    let e24 = mul5(&mut g, &e, &k121665);
    let asum = add5(&mut g, &aa, &e24);
    let ulimbs: Vec<String> = (0..5).map(|i| {
        let p = g.ins(format!("getelementptr i64, ptr %uu, i64 {}", 32 + i));
        g.ins(format!("load i64, ptr {p}"))
    }).collect();
    let z2n = mul5(&mut g, &z3a, &ulimbs);
    let x1n = mul5(&mut g, &aa, &bb);
    let z1n = mul5(&mut g, &e, &asum);
    store5(&mut g, "%x1", &x1n);
    store5(&mut g, "%z1", &z1n);
    store5(&mut g, "%x2", &x2n);
    store5(&mut g, "%z2", &z2n);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %idx"));
    g.emit("br label %loop".into());
    g.emit("done:".into());
    let last = g.ins("load i64, ptr %swap".into());
    cswap(&mut g, "%x1", "%x2", &last);
    cswap(&mut g, "%z1", "%z2", &last);
    // z1^(p-2) by binary exponentiation over the constant exponent bytes
    let z1v = load5(&mut g, "%z1");
    store5(&mut g, "%base", &z1v);
    store5(&mut g, "%res", &one);
    g.emit("store i64 254, ptr %idx".into());
    g.emit("br label %eloop".into());
    g.emit("eloop:".into());
    let idx = g.ins("load i64, ptr %idx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %ebody, label %edone"));
    g.emit("ebody:".into());
    let res = load5(&mut g, "%res");
    let sq = sqr5(&mut g, &res);
    store5(&mut g, "%res", &sq);
    let byte_at = g.ins(format!("udiv i64 {idx}, 8"));
    let bit_in = g.ins(format!("urem i64 {idx}, 8"));
    let bp = g.gep("%exp", &byte_at);
    let byte = g.ins(format!("load i8, ptr {bp}"));
    let bw = g.ins(format!("zext i8 {byte} to i64"));
    let shifted = g.ins(format!("lshr i64 {bw}, {bit_in}"));
    let kbit = g.ins(format!("and i64 {shifted}, 1"));
    let base = load5(&mut g, "%base");
    let prod = mul5(&mut g, &sq, &base);
    let kbool = g.ins(format!("trunc i64 {kbit} to i1"));
    let mut chosen = Vec::new();
    for i in 0..5 {
        chosen.push(g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", prod[i], sq[i])));
    }
    store5(&mut g, "%res", &chosen);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %idx"));
    g.emit("br label %eloop".into());
    g.emit("edone:".into());
    // out = x1 * z1^(p-2), packed little-endian with a final carry pass
    let x1 = load5(&mut g, "%x1");
    let inv = load5(&mut g, "%res");
    let out = mul5(&mut g, &x1, &inv);
    store5(&mut g, "%x1", &out);
    // normalize limbs fully (mul5 leaves one carry to fold)
    let mut v = load5(&mut g, "%x1");
    for i in 0..5 {
        let c = g.ins(format!("lshr i64 {}, 51", v[i]));
        let low = g.ins(format!("and i64 {}, {MASK51}", v[i]));
        v[i] = low;
        if i < 4 {
            v[i + 1] = g.ins(format!("add i64 {}, {c}", v[i + 1]));
        } else {
            v[0] = g.ins(format!("add i64 {}, {c}", v[0]));
        }
    }
    let c = g.ins(format!("lshr i64 {}, 51", v[0]));
    v[0] = g.ins(format!("and i64 {}, {MASK51}", v[0]));
    v[1] = g.ins(format!("add i64 {}, {c}", v[1]));
    let sh = |g: &mut Gen, x: &str, k: i32| g.ins(format!("shl i64 {x}, {k}"));
    let sr = |g: &mut Gen, x: &str, k: i32| g.ins(format!("lshr i64 {x}, {k}"));
    let or2 = |g: &mut Gen, a: &str, b: &str| g.ins(format!("or i64 {a}, {b}"));
    let w0x = sh(&mut g, &v[1], 51);
    let w0 = or2(&mut g, &v[0], &w0x);
    let w1x = sr(&mut g, &v[1], 13);
    let w1y = sh(&mut g, &v[2], 38);
    let w1 = or2(&mut g, &w1x, &w1y);
    let w2x = sr(&mut g, &v[2], 26);
    let w2y = sh(&mut g, &v[3], 25);
    let w2 = or2(&mut g, &w2x, &w2y);
    let w3x = sr(&mut g, &v[3], 39);
    let w3y = sh(&mut g, &v[4], 12);
    let w3 = or2(&mut g, &w3x, &w3y);
    for (i, w) in [w0, w1, w2, w3].iter().enumerate() {
        let p = g.gep("%out", &format!("{}", i * 8));
        g.emit(format!("store i64 {w}, ptr {p}"));
    }
    // zero output (a small-order input) reports failure
    let mut acc = "0".to_string();
    for i in 0..32 {
        let p = g.gep("%out", &format!("{i}"));
        let byte = g.ins(format!("load i8, ptr {p}"));
        let bw = g.ins(format!("zext i8 {byte} to i64"));
        acc = g.ins(format!("or i64 {acc}, {bw}"));
    }
    let any = g.ins(format!("icmp ne i64 {acc}, 0"));
    let ret = g.ins(format!("zext i1 {any} to i32"));
    g.emit(format!("ret i32 {ret}"));
    g.lines.push("}".into());
    g.lines.join("\n")
}
