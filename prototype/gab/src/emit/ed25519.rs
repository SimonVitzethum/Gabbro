//! Ed25519 (RFC 8032) as generated LLVM helper text: SHA-512 from
//! `sha512.rs`, Edwards25519 arithmetic on the same five 51-bit limbs as
//! X25519, scalars reduced modulo the group order by a fixed-width
//! bit loop. Secret scalars never steer a branch or an address: the
//! scalar multiplication selects masked points, the modular
//! reductions select by computed borrows. Public exponents run the
//! same square-and-multiply shape with selects over constant bits.
use super::aead::Gen;
use super::cx::*;
use super::sha512;

pub fn ensure(cx: &mut Cx) {
    if cx.helper_seen.insert("gab_ed25519".into()) {
        sha512::ensure(cx);
        cx.helpers.push(public_fn());
        cx.helpers.push(sign_fn());
        cx.helpers.push(verify_fn());
    }
}

const MASK51: i64 = (1i64 << 51) - 1;
const P51: i64 = (1i64 << 51) - 19;
// d = -121665/121666 mod p, I = 2^((p-1)/4) mod p, and the base point.
const D_LIMBS: [i64; 5] = [929955233495203, 466365720129213, 1662059464998953, 2033849074728123, 1442794654840575];
const I_LIMBS: [i64; 5] = [1718705420411056, 234908883556509, 2233514472574048, 2117202627021982, 765476049583133];
const BX_LIMBS: [i64; 5] = [1738742601995546, 1146398526822698, 2070867633025821, 562264141797630, 587772402128613];
const BY_LIMBS: [i64; 5] = [1801439850948184, 1351079888211148, 450359962737049, 900719925474099, 1801439850948198];
const BT_LIMBS: [i64; 5] = [1841354044333475, 16398895984059, 755974180946558, 900171276175154, 1821297809914039];
// The group order L = 2^252 + 27742317777372353535851937790883648493, u64 limbs.
const L_LIMBS: [u64; 4] = [6346243789798364141, 1503914060200516822, 0, 1152921504606846976];
const P2_EXP: [u8; 32] = [
    0xeb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
];
const SQRT_EXP: [u8; 32] = [
    0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x0f,
];

const PROLOGUE: &[&str] = &[
    "%h = alloca [64 x i8], align 16",
    "%asc = alloca [32 x i8], align 16",
    "%rsc = alloca [32 x i8], align 16",
    "%ksc = alloca [32 x i8], align 16",
    "%ka = alloca [32 x i8], align 16",
    "%ssc = alloca [32 x i8], align 16",
    "%mr = alloca [32 x i8], align 16",
    "%mt1 = alloca [32 x i8], align 16",
    "%mt2 = alloca [32 x i8], align 16",
    "%rm = alloca [4 x i64], align 16",
    "%bX = alloca [5 x i64], align 16", "%bY = alloca [5 x i64], align 16",
    "%bZ = alloca [5 x i64], align 16", "%bT = alloca [5 x i64], align 16",
    "%aX = alloca [5 x i64], align 16", "%aY = alloca [5 x i64], align 16",
    "%aZ = alloca [5 x i64], align 16", "%aT = alloca [5 x i64], align 16",
    "%rX = alloca [5 x i64], align 16", "%rY = alloca [5 x i64], align 16",
    "%rZ = alloca [5 x i64], align 16", "%rT = alloca [5 x i64], align 16",
    "%qX = alloca [5 x i64], align 16", "%qY = alloca [5 x i64], align 16",
    "%qZ = alloca [5 x i64], align 16", "%qT = alloca [5 x i64], align 16",
    "%q2X = alloca [5 x i64], align 16", "%q2Y = alloca [5 x i64], align 16",
    "%q2Z = alloca [5 x i64], align 16", "%q2T = alloca [5 x i64], align 16",
    "%qpX = alloca [5 x i64], align 16", "%qpY = alloca [5 x i64], align 16",
    "%qpZ = alloca [5 x i64], align 16", "%qpT = alloca [5 x i64], align 16",
    "%sX = alloca [5 x i64], align 16", "%sY = alloca [5 x i64], align 16",
    "%sZ = alloca [5 x i64], align 16", "%sT = alloca [5 x i64], align 16",
    "%dX = alloca [5 x i64], align 16", "%dY = alloca [5 x i64], align 16",
    "%dZ = alloca [5 x i64], align 16", "%dT = alloca [5 x i64], align 16",
    "%eX = alloca [5 x i64], align 16", "%eY = alloca [5 x i64], align 16",
    "%eZ = alloca [5 x i64], align 16", "%eT = alloca [5 x i64], align 16",
    "%pwR = alloca [5 x i64], align 16", "%pwB = alloca [5 x i64], align 16",
    "%pwE = alloca [32 x i8], align 16",
    "%di = alloca [5 x i64], align 16",
    "%du = alloca [37 x i64], align 16",
    "%pkb = alloca [32 x i8], align 16",
    "%renc = alloca [32 x i8], align 16",
    "%ok = alloca i64, align 8",
    "%idx = alloca i64, align 8",
    "%pidx = alloca i64, align 8",
    "%ridx = alloca i64, align 8",
    "%midx = alloca i64, align 8",
];

fn prologue(g: &mut Gen) {
    for a in PROLOGUE {
        g.emit(a.to_string());
    }
}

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

fn cregs(limbs: &[i64; 5]) -> Vec<String> {
    limbs.iter().map(|v| v.to_string()).collect()
}

fn one5() -> Vec<String> {
    vec!["1".to_string(), "0".into(), "0".into(), "0".into(), "0".into()]
}

fn zero5() -> Vec<String> {
    (0..5).map(|_| "0".to_string()).collect()
}

fn add5(g: &mut Gen, a: &[String], b: &[String]) -> Vec<String> {
    (0..5).map(|i| g.ins(format!("add i64 {}, {}", a[i], b[i]))).collect()
}

fn sub5(g: &mut Gen, a: &[String], b: &[String]) -> Vec<String> {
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

fn mul_d(g: &mut Gen, a: &[String]) -> Vec<String> {
    mul5(g, a, &cregs(&D_LIMBS))
}

/// The four 64-bit words of the packed little-endian form of `v`,
/// after full normalisation (as in the pack at the end of X25519).
fn pack_words(g: &mut Gen, v0: &[String]) -> [String; 4] {
    let mut v: Vec<String> = v0.to_vec();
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
    let a1 = sh(g, &v[1].clone(), 51);
    let w0 = or2(g, &v[0], &a1);
    let a2 = sr(g, &v[1].clone(), 13);
    let a3 = sh(g, &v[2].clone(), 38);
    let w1 = or2(g, &a2, &a3);
    let a4 = sr(g, &v[2].clone(), 26);
    let a5 = sh(g, &v[3].clone(), 25);
    let w2 = or2(g, &a4, &a5);
    let a6 = sr(g, &v[3].clone(), 39);
    let a7 = sh(g, &v[4].clone(), 12);
    let w3 = or2(g, &a6, &a7);
    [w0, w1, w2, w3]
}

fn store_words(g: &mut Gen, w: &[String; 4], dst: &str) {
    for (i, word) in w.iter().enumerate() {
        let p = g.gep(dst, &format!("{}", i * 8));
        g.emit(format!("store i64 {word}, ptr {p}"));
    }
}

/// Whether two field values are equal: the OR of the XORs of their packed
/// words, as an i64 register (0 when equal).
fn diff_words(g: &mut Gen, a: &[String], b: &[String]) -> String {
    let wa = pack_words(g, a);
    let wb = pack_words(g, b);
    let mut acc = "0".to_string();
    for i in 0..4 {
        let x = g.ins(format!("xor i64 {}, {}", wa[i], wb[i]));
        acc = g.ins(format!("or i64 {acc}, {x}"));
    }
    acc
}

fn loadp(g: &mut Gen, p: &str) -> (Vec<String>, Vec<String>, Vec<String>, Vec<String>) {
    (
        load5(g, &format!("%{p}X")),
        load5(g, &format!("%{p}Y")),
        load5(g, &format!("%{p}Z")),
        load5(g, &format!("%{p}T")),
    )
}

fn storep(g: &mut Gen, p: &str, x: Vec<String>, y: Vec<String>, z: Vec<String>, t: Vec<String>) {
    store5(g, &format!("%{p}X"), &x);
    store5(g, &format!("%{p}Y"), &y);
    store5(g, &format!("%{p}Z"), &z);
    store5(g, &format!("%{p}T"), &t);
}

fn store_base(g: &mut Gen) {
    store5(g, "%bX", &cregs(&BX_LIMBS));
    store5(g, "%bY", &cregs(&BY_LIMBS));
    store5(g, "%bZ", &one5());
    store5(g, "%bT", &cregs(&BT_LIMBS));
}

fn add_point(g: &mut Gen, o: &str, a: &str, b: &str) {
    let (x1, y1, z1, t1) = loadp(g, a);
    let (x2, y2, z2, t2) = loadp(g, b);
    let a1 = sub5(g, &y1, &x1);
    let a2 = sub5(g, &y2, &x2);
    let aa = mul5(g, &a1, &a2);
    let b1 = add5(g, &y1, &x1);
    let b2 = add5(g, &y2, &x2);
    let bb = mul5(g, &b1, &b2);
    let tt = mul5(g, &t1, &t2);
    let cc0 = mul_d(g, &tt);
    let cc = add5(g, &cc0, &cc0.clone());
    let dd0 = mul5(g, &z1, &z2);
    let dd = add5(g, &dd0, &dd0.clone());
    let e = sub5(g, &bb, &aa);
    let f = sub5(g, &dd, &cc);
    let gg = add5(g, &dd, &cc);
    let h = add5(g, &bb, &aa);
    let x = mul5(g, &e, &f);
    let y = mul5(g, &gg, &h);
    let t = mul5(g, &e, &h);
    let z = mul5(g, &f, &gg);
    storep(g, o, x, y, z, t);
}

fn dbl_point(g: &mut Gen, o: &str, a: &str) {
    let (x, y, z, _t) = loadp(g, a);
    let aa = sqr5(g, &x);
    let bb = sqr5(g, &y);
    let c0 = sqr5(g, &z);
    let cc = add5(g, &c0, &c0.clone());
    let dd = sub5(g, &zero5(), &aa);
    let xy = add5(g, &x, &y);
    let exy = sqr5(g, &xy);
    let e0 = sub5(g, &exy, &aa);
    let e = sub5(g, &e0, &bb);
    let gg = add5(g, &dd, &bb);
    let f = sub5(g, &gg, &cc);
    let h = sub5(g, &dd, &bb);
    let nx = mul5(g, &e, &f);
    let ny = mul5(g, &gg, &h);
    let nt = mul5(g, &e, &h);
    let nz = mul5(g, &f, &gg);
    storep(g, o, nx, ny, nz, nt);
}

/// Bit `idx` of the byte string in `slot`, as an i64 0 or 1. The index is
/// a loop counter over a fixed-size buffer, never a loaded value.
fn bit_of(g: &mut Gen, slot: &str, idx: &str) -> String {
    let byte_at = g.ins(format!("udiv i64 {idx}, 8"));
    let bit_in = g.ins(format!("urem i64 {idx}, 8"));
    let bp = g.gep(slot, &byte_at);
    let byte = g.ins(format!("load i8, ptr {bp}"));
    let bw = g.ins(format!("zext i8 {byte} to i64"));
    let shifted = g.ins(format!("lshr i64 {bw}, {bit_in}"));
    g.ins(format!("and i64 {shifted}, 1"))
}

/// `out^exp` for a public exponent in `exp` (32 bytes, little-endian),
/// by the same loop X25519 uses for its inversion.
fn pow5(g: &mut Gen, base_slot: &str, exp: &[u8; 32], out_slot: &str, tag: &str) {
    let base = load5(g, base_slot);
    store5(g, "%pwB", &base);
    store5(g, "%pwR", &one5());
    for i in 0..32 {
        let at = g.gep("%pwE", &i.to_string());
        g.emit(format!("store i8 {}, ptr {at}", exp[i]));
    }
    g.emit("store i64 254, ptr %pidx".into());
    g.emit(format!("br label %{tag}powloop"));
    g.emit(format!("{tag}powloop:"));
    let idx = g.ins("load i64, ptr %pidx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %{tag}powbody, label %{tag}powdone"));
    g.emit(format!("{tag}powbody:"));
    let res = load5(g, "%pwR");
    let sq = sqr5(g, &res);
    let base = load5(g, "%pwB");
    let prod = mul5(g, &sq, &base);
    let kbit = bit_of(g, "%pwE", &idx);
    let kbool = g.ins(format!("trunc i64 {kbit} to i1"));
    let mut chosen = Vec::new();
    for i in 0..5 {
        chosen.push(g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", prod[i], sq[i])));
    }
    store5(g, "%pwR", &chosen);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %pidx"));
    g.emit(format!("br label %{tag}powloop"));
    g.emit(format!("{tag}powdone:"));
    let r = load5(g, "%pwR");
    store5(g, out_slot, &r);
}

/// The packed encoding of the point in `pfx` at `dst`.
fn encode_point(g: &mut Gen, pfx: &str, dst: &str, tag: &str) {
    let (x, y, z, _t) = loadp(g, pfx);
    pow5(g, &format!("%{pfx}Z"), &P2_EXP, "%di", &format!("{tag}e"));
    let inv = load5(g, "%di");
    let ax = mul5(g, &x, &inv);
    let ay = mul5(g, &y, &inv);
    let w = pack_words(g, &ay);
    store_words(g, &w, dst);
    let sign = g.ins(format!("and i64 {}, 1", ax[0]));
    let at = g.gep(dst, "31");
    let b = g.ins(format!("load i8, ptr {at}"));
    let bw = g.ins(format!("zext i8 {b} to i64"));
    let shifted = g.ins(format!("shl i64 {sign}, 7"));
    let nb = g.ins(format!("or i64 {bw}, {shifted}"));
    let nbt = g.ins(format!("trunc i64 {nb} to i8"));
    g.emit(format!("store i8 {nbt}, ptr {at}"));
}

/// `dst <- limbs of the 32 bytes at `src` with the sign bit cleared.
fn decode_limbs(g: &mut Gen, src: &str, dst: &str) {
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %du, ptr {src}, i64 32, i1 false)"));
    let last = g.gep("%du", "31");
    let b = g.ins(format!("load i8, ptr {last}"));
    let m = g.ins(format!("and i8 {b}, 127"));
    g.emit(format!("store i8 {m}, ptr {last}"));
    let mut v: Vec<String> = Vec::new();
    let offs = [(0usize, 0i32), (6, 3), (12, 6), (19, 1), (25, 4)];
    for &(off, shift) in offs.iter() {
        let p = g.gep("%du", &format!("{off}"));
        let word = g.ins(format!("load i64, ptr {p}"));
        let limb = if shift == 0 {
            g.ins(format!("and i64 {word}, {MASK51}"))
        } else {
            let s = g.ins(format!("lshr i64 {word}, {shift}"));
            g.ins(format!("and i64 {s}, {MASK51}"))
        };
        v.push(limb);
    }
    store5(g, dst, &v);
}

/// Whether the packed words `w` (a value below 2^255) are at least p:
/// value + 19 reaches 2^255 exactly then.
fn ge_p(g: &mut Gen, w: &[String; 4]) -> String {
    let mut carry = "19".to_string();
    let mut top = "0".to_string();
    for i in 0..4 {
        let z = g.ins(format!("zext i64 {} to i128", w[i]));
        let c = g.ins(format!("zext i64 {carry} to i128"));
        let s = g.ins(format!("add i128 {z}, {c}"));
        let nc = g.ins(format!("lshr i128 {s}, 64"));
        carry = g.ins(format!("trunc i128 {nc} to i64"));
        if i == 3 {
            top = g.ins(format!("icmp uge i128 {s}, 9223372036854775808"));
        }
    }
    let any = g.ins(format!("icmp ne i64 {carry}, 0"));
    g.ins(format!("or i1 {top}, {any}"))
}

/// Folds `ok` with `cond` (an i1): ok := ok && cond.
fn ok_and(g: &mut Gen, cond: &str) {
    let c = g.ins(format!("zext i1 {cond} to i64"));
    let cur = g.ins("load i64, ptr %ok".into());
    let both = g.ins(format!("and i64 {cur}, {c}"));
    g.emit(format!("store i64 {both}, ptr %ok"));
}

/// Decodes the point encoded at `src` into the slots of `pfx`, folding
/// every refusal (non-canonical y, y with no square root) into `%ok`.
fn decode_point(g: &mut Gen, src: &str, pfx: &str, tag: &str) {
    decode_limbs(g, src, "%dX");
    let y = load5(g, "%dX");
    let ywords = pack_words(g, &y);
    let gep = ge_p(g, &ywords);
    let not_ge = g.ins(format!("xor i1 {gep}, true"));
    ok_and(g, &not_ge);
    let last = g.gep(src, "31");
    let sb = g.ins(format!("load i8, ptr {last}"));
    let sbw = g.ins(format!("zext i8 {sb} to i64"));
    let sign = g.ins(format!("lshr i64 {sbw}, 7"));
    let yy = sqr5(g, &y);
    let num = sub5(g, &yy, &one5());
    let dyy = mul_d(g, &yy);
    let den = add5(g, &dyy, &one5());
    store5(g, "%di", &den);
    let denw = pack_words(g, &den);
    let mut acc = "0".to_string();
    for word in &denw {
        acc = g.ins(format!("or i64 {acc}, {word}"));
    }
    let den_nz = g.ins(format!("icmp ne i64 {acc}, 0"));
    ok_and(g, &den_nz);
    pow5(g, "%di", &P2_EXP, "%di", &format!("{tag}a"));
    let inv = load5(g, "%di");
    let xx = mul5(g, &num, &inv);
    // x = xx^((p+3)/8), corrected by I when needed
    store5(g, "%di", &xx);
    pow5(g, "%di", &SQRT_EXP, "%dX", &format!("{tag}b"));
    let x = load5(g, "%dX");
    let x2 = mul5(g, &x, &cregs(&I_LIMBS));
    let xq = sqr5(g, &x);
    let d1 = diff_words(g, &xq, &xx);
    let x2q = sqr5(g, &x2);
    let d2 = diff_words(g, &x2q, &xx);
    let eq1 = g.ins(format!("icmp eq i64 {d1}, 0"));
    let eq2 = g.ins(format!("icmp eq i64 {d2}, 0"));
    let either = g.ins(format!("or i1 {eq1}, {eq2}"));
    ok_and(g, &either);
    let mut xf: Vec<String> = Vec::new();
    for i in 0..5 {
        xf.push(g.ins(format!("select i1 {eq1}, i64 {}, i64 {}", x[i], x2[i])));
    }
    let par = g.ins(format!("and i64 {}, 1", xf[0]));
    let flip = g.ins(format!("xor i64 {par}, {sign}"));
    let neg = sub5(g, &zero5(), &xf);
    let fbool = g.ins(format!("trunc i64 {flip} to i1"));
    let mut xo: Vec<String> = Vec::new();
    for i in 0..5 {
        xo.push(g.ins(format!("select i1 {fbool}, i64 {}, i64 {}", neg[i], xf[i])));
    }
    let t = mul5(g, &xo, &y);
    storep(g, pfx, xo, y.clone(), one5(), t);
}

/// out = scalar (32 bytes at `slot`) times the point in `pin`, by a
/// fixed 256-step double-and-add with masked selects.
fn scalarmul(g: &mut Gen, out: &str, slot: &str, pin: &str, tag: &str) {
    storep(g, "q", zero5(), one5(), one5(), zero5());
    g.emit("store i64 255, ptr %idx".into());
    g.emit(format!("br label %{tag}smloop"));
    g.emit(format!("{tag}smloop:"));
    let idx = g.ins("load i64, ptr %idx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %{tag}smbody, label %{tag}smdone"));
    g.emit(format!("{tag}smbody:"));
    dbl_point(g, "q2", "q");
    add_point(g, "qp", "q2", pin);
    let kbit = bit_of(g, slot, &idx);
    let kbool = g.ins(format!("trunc i64 {kbit} to i1"));
    let (qx, qy, qz, qt) = loadp(g, "qp");
    let (rx, ry, rz, rt) = loadp(g, "q2");
    let selx: Vec<String> = (0..5).map(|i| g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", qx[i], rx[i]))).collect();
    let sely: Vec<String> = (0..5).map(|i| g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", qy[i], ry[i]))).collect();
    let selz: Vec<String> = (0..5).map(|i| g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", qz[i], rz[i]))).collect();
    let selt: Vec<String> = (0..5).map(|i| g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", qt[i], rt[i]))).collect();
    storep(g, "q", selx, sely, selz, selt);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %idx"));
    g.emit(format!("br label %{tag}smloop"));
    g.emit(format!("{tag}smdone:"));
    let (x, y, z, t) = loadp(g, "q");
    storep(g, out, x, y, z, t);
}

fn load64(g: &mut Gen, slot: &str) -> Vec<String> {
    (0..4).map(|i| {
        let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
        g.ins(format!("load i64, ptr {p}"))
    }).collect()
}

fn store64(g: &mut Gen, slot: &str, v: &[String]) {
    for i in 0..4 {
        let p = g.ins(format!("getelementptr i64, ptr {slot}, i64 {i}"));
        g.emit(format!("store i64 {}, ptr {p}", v[i]));
    }
}

/// (a - L) limbwise on i128 registers: the difference limbs and whether
/// a >= L (no final borrow).
fn sub_l(g: &mut Gen, a: &[String]) -> (Vec<String>, String) {
    let mut borrow = "0".to_string();
    let mut diff = Vec::new();
    for i in 0..4 {
        let li = format!("{}", L_LIMBS[i] as i128);
        let t0 = g.ins(format!("sub i128 {}, {li}", a[i]));
        let t = g.ins(format!("sub i128 {t0}, {borrow}"));
        let lt = g.ins(format!("icmp slt i128 {t}, 0"));
        borrow = g.ins(format!("zext i1 {lt} to i128"));
        diff.push(g.ins(format!("trunc i128 {t} to i64")));
    }
    let ge = g.ins(format!("icmp eq i128 {borrow}, 0"));
    (diff, ge)
}

/// dst = (a + b) mod L for a, b < L, slots of 32 bytes.
fn addmod(g: &mut Gen, a: &str, b: &str, dst: &str) {
    let la = load64(g, a);
    let lb = load64(g, b);
    let mut carry = "0".to_string();
    let mut sum: Vec<String> = Vec::new();
    for i in 0..4 {
        let za = g.ins(format!("zext i64 {} to i128", la[i]));
        let zb = g.ins(format!("zext i64 {} to i128", lb[i]));
        let t = g.ins(format!("add i128 {za}, {zb}"));
        let s = g.ins(format!("add i128 {t}, {carry}"));
        carry = g.ins(format!("lshr i128 {s}, 64"));
        sum.push(s);
    }
    // The borrow chain works on limbs, not on the wide sums: a limb sum
    // of 2^64 or more must first be truncated, or its borrow is lost.
    let sum64: Vec<String> = sum.iter().map(|s| g.ins(format!("trunc i128 {s} to i64"))).collect();
    let sum128: Vec<String> = sum64.iter().map(|s| g.ins(format!("zext i64 {s} to i128"))).collect();
    let (diff, ge) = sub_l(g, &sum128);
    let out: Vec<String> = (0..4)
        .map(|i| g.ins(format!("select i1 {ge}, i64 {}, i64 {}", diff[i], sum64[i])))
        .collect();
    store64(g, dst, &out);
}

/// dst = the 64 bytes at `src` reduced modulo L.
fn reduce512(g: &mut Gen, src: &str, dst: &str, tag: &str) {
    for i in 0..4 {
        let p = g.ins(format!("getelementptr i64, ptr %rm, i64 {i}"));
        g.emit(format!("store i64 0, ptr {p}"));
    }
    g.emit("store i64 511, ptr %ridx".into());
    g.emit(format!("br label %{tag}rdloop"));
    g.emit(format!("{tag}rdloop:"));
    let idx = g.ins("load i64, ptr %ridx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %{tag}rdbody, label %{tag}rddone"));
    g.emit(format!("{tag}rdbody:"));
    let mut carry = bit_of(g, src, &idx);
    for i in 0..4 {
        let p = g.ins(format!("getelementptr i64, ptr %rm, i64 {i}"));
        let lb = g.ins(format!("load i64, ptr {p}"));
        let nc = g.ins(format!("lshr i64 {lb}, 63"));
        let sh = g.ins(format!("shl i64 {lb}, 1"));
        let nv = g.ins(format!("or i64 {sh}, {carry}"));
        g.emit(format!("store i64 {nv}, ptr {p}"));
        carry = nc;
    }
    let p0 = g.ins("getelementptr i64, ptr %rm, i64 0".into());
    let _ = p0;
    let rem = load64(g, "%rm");
    let rem128: Vec<String> = rem.iter().map(|r| g.ins(format!("zext i64 {r} to i128"))).collect();
    let (diff, ge) = sub_l(g, &rem128);
    let out: Vec<String> = (0..4)
        .map(|i| g.ins(format!("select i1 {ge}, i64 {}, i64 {}", diff[i], rem[i])))
        .collect();
    store64(g, "%rm", &out);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %ridx"));
    g.emit(format!("br label %{tag}rdloop"));
    g.emit(format!("{tag}rddone:"));
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr %rm, i64 32, i1 false)"));
}

/// dst = a * b mod L for 32-byte scalars, double-and-add over the bits
/// of b with masked selects. a and b must be below L (callers reduce).
fn mulmod(g: &mut Gen, a: &str, b: &str, dst: &str, tag: &str) {
    store64(g, "%mr", &["0".to_string(), "0".into(), "0".into(), "0".into()]);
    g.emit("store i64 255, ptr %midx".into());
    g.emit(format!("br label %{tag}mmloop"));
    g.emit(format!("{tag}mmloop:"));
    let idx = g.ins("load i64, ptr %midx".into());
    let cont = g.ins(format!("icmp sge i64 {idx}, 0"));
    g.emit(format!("br i1 {cont}, label %{tag}mmbody, label %{tag}mmdone"));
    g.emit(format!("{tag}mmbody:"));
    addmod(g, "%mr", "%mr", "%mt1");
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %mr, ptr %mt1, i64 32, i1 false)".into());
    addmod(g, "%mr", a, "%mt1");
    let kbit = bit_of(g, b, &idx);
    let kbool = g.ins(format!("trunc i64 {kbit} to i1"));
    let cand = load64(g, "%mt1");
    let cur = load64(g, "%mr");
    let out: Vec<String> = (0..4)
        .map(|i| g.ins(format!("select i1 {kbool}, i64 {}, i64 {}", cand[i], cur[i])))
        .collect();
    store64(g, "%mr", &out);
    let ni = g.ins(format!("sub i64 {idx}, 1"));
    g.emit(format!("store i64 {ni}, ptr %midx"));
    g.emit(format!("br label %{tag}mmloop"));
    g.emit(format!("{tag}mmdone:"));
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr %mr, i64 32, i1 false)"));
}

/// Whether the 32 bytes at `slot` are at least L.
fn ge_l(g: &mut Gen, slot: &str) -> String {
    let v = load64(g, slot);
    let v128: Vec<String> = v.iter().map(|r| g.ins(format!("zext i64 {r} to i128"))).collect();
    let (_d, ge) = sub_l(g, &v128);
    ge
}

fn clamp(g: &mut Gen, slot: &str) {
    let b0 = g.ins(format!("load i8, ptr {slot}"));
    let b0 = g.ins(format!("and i8 {b0}, 248"));
    g.emit(format!("store i8 {b0}, ptr {slot}"));
    let at = g.gep(slot, "31");
    let b31 = g.ins(format!("load i8, ptr {at}"));
    let b31a = g.ins(format!("and i8 {b31}, 127"));
    let b31b = g.ins(format!("or i8 {b31a}, 64"));
    g.emit(format!("store i8 {b31b}, ptr {at}"));
}

fn public_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_ed25519_public(ptr %seed, ptr %out) {".into());
    g.lines.push("entry:".into());
    prologue(&mut g);
    store_base(&mut g);
    g.emit("call void @gab_sha512(ptr %seed, i64 32, ptr %h)".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %asc, ptr %h, i64 32, i1 false)".into());
    clamp(&mut g, "%asc");
    scalarmul(&mut g, "a", "%asc", "b", "p1");
    encode_point(&mut g, "a", "%out", "p1");
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn sign_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define void @gab_ed25519_sign(ptr %seed, ptr %msg, i64 %len, ptr %out) {".into());
    g.lines.push("entry:".into());
    prologue(&mut g);
    store_base(&mut g);
    g.emit("call void @gab_sha512(ptr %seed, i64 32, ptr %h)".into());
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %asc, ptr %h, i64 32, i1 false)".into());
    clamp(&mut g, "%asc");
    scalarmul(&mut g, "a", "%asc", "b", "s1");
    encode_point(&mut g, "a", "%pkb", "s1");
    let h32 = g.ins("getelementptr i8, ptr %h, i64 32".into());
    g.emit(format!("call void @gab_sha512_2(ptr {h32}, i64 32, ptr %msg, i64 %len, ptr %h)"));
    reduce512(&mut g, "%h", "%rsc", "s1");
    scalarmul(&mut g, "r", "%rsc", "b", "s2");
    encode_point(&mut g, "r", "%renc", "s2");
    g.emit("call void @gab_sha512_3(ptr %renc, i64 32, ptr %pkb, i64 32, ptr %msg, i64 %len, ptr %h)".into());
    reduce512(&mut g, "%h", "%ksc", "s2");
    mulmod(&mut g, "%ksc", "%asc", "%ka", "s1");
    addmod(&mut g, "%rsc", "%ka", "%ssc");
    g.emit("call void @llvm.memcpy.p0.p0.i64(ptr %out, ptr %renc, i64 32, i1 false)".into());
    let o32 = g.ins("getelementptr i8, ptr %out, i64 32".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {o32}, ptr %ssc, i64 32, i1 false)"));
    g.emit("ret void".into());
    g.lines.push("}".into());
    g.lines.join("\n")
}

fn verify_fn() -> String {
    let mut g = Gen::new();
    g.lines.push("define i32 @gab_ed25519_verify(ptr %pub, ptr %msg, i64 %len, ptr %sig) {".into());
    g.lines.push("entry:".into());
    prologue(&mut g);
    store_base(&mut g);
    g.emit("store i64 1, ptr %ok".into());
    let s32 = g.ins("getelementptr i8, ptr %sig, i64 32".into());
    g.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr %ssc, ptr {s32}, i64 32, i1 false)"));
    let sge = ge_l(&mut g, "%ssc");
    let sge64 = g.ins(format!("zext i1 {sge} to i64"));
    let inv = g.ins(format!("sub i64 1, {sge64}"));
    let cur = g.ins("load i64, ptr %ok".into());
    let nv = g.ins(format!("and i64 {cur}, {inv}"));
    g.emit(format!("store i64 {nv}, ptr %ok"));
    decode_point(&mut g, "%pub", "a", "v1");
    decode_point(&mut g, "%sig", "d", "v2");
    g.emit("call void @gab_sha512_3(ptr %sig, i64 32, ptr %pub, i64 32, ptr %msg, i64 %len, ptr %h)".into());
    reduce512(&mut g, "%h", "%ksc", "v1");
    scalarmul(&mut g, "s", "%ssc", "b", "v1");
    scalarmul(&mut g, "e", "%ksc", "a", "v2");
    add_point(&mut g, "e", "e", "d");
    let (sx, sy, sz, _st) = loadp(&mut g, "s");
    let (ex, ey, ez, _et) = loadp(&mut g, "e");
    let l1 = mul5(&mut g, &sx, &ez);
    let r1 = mul5(&mut g, &ex, &sz);
    let l2 = mul5(&mut g, &sy, &ez);
    let r2 = mul5(&mut g, &ey, &sz);
    let d1 = diff_words(&mut g, &l1, &r1);
    let d2 = diff_words(&mut g, &l2, &r2);
    let acc = g.ins(format!("or i64 {d1}, {d2}"));
    let eq = g.ins(format!("icmp eq i64 {acc}, 0"));
    ok_and(&mut g, &eq);
    let okv = g.ins("load i64, ptr %ok".into());
    let ret = g.ins(format!("trunc i64 {okv} to i32"));
    g.emit(format!("ret i32 {ret}"));
    g.lines.push("}".into());
    g.lines.join("\n")
}
