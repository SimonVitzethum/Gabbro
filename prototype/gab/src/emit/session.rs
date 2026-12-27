//! Sealers, openers, session secrets and the agreement (SYNTAX.md 13.3).
//! Layouts: a sealer is key, start nonce, counter and byte count in one
//! 80-byte buffer; a session secret is its 32 bytes, a side byte, a count
//! and 32 label slots for the used-label rule.
use super::call::bind_of;
use super::chacha;
use super::crypto::*;
use super::cx::*;
use super::expr::*;
use super::gcm;
use super::ops::recv_value;
use super::sha256;
use super::types::*;
use super::val::*;
use super::x25519;
use crate::vc::prog::*;
use std::sync::Arc;
pub fn op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, owner: &str, name: &str) -> R<Val> {
    match (owner, name) {
        ("Sealer", "generate") => sealer_generate(f, e, c, ty),
        ("Sealer", "seal") => seal_op(f, e, c, ty),
        ("Sealer", "free") => free_op(f, e, c, ty),
        ("Opener", "import") => opener_import(f, e, c, ty),
        ("Opener", "open") => open_op(f, e, c, ty),
        ("Opener", "wrap") => opener_wrap(f, e, c, ty),
        ("Opener", "unwrap") => opener_unwrap(f, e, c, ty),
        ("Opener", "free") => free_op(f, e, c, ty),
        ("session_secret", "derive") => super::agree::derive_op(f, e, c, ty, Mode::Derive),
        ("session_secret", "mac_key") => super::agree::derive_op(f, e, c, ty, Mode::MacKey),
        ("session_secret", "export") => super::agree::derive_op(f, e, c, ty, Mode::Export),
        ("session_secret", "directions") => super::agree::directions_op(f, e, c, ty),
        ("session_secret", "extract") => super::agree::extract_secret(f, e, c, ty),
        ("session_secret", "sealer") => super::agree::secret_sealer(f, e, c, ty, true),
        ("session_secret", "opener") => super::agree::secret_sealer(f, e, c, ty, false),
        ("session_secret", "free") => free_op(f, e, c, ty),
        ("traffic_keys", "directions") => super::agree::traffic_directions(f, e, c, ty),
        _ => Err(notr(&format!("operation {owner}.{name}"), e.l)),
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Derive,
    MacKey,
    Export,
}
pub struct Alg {
    pub keylen: usize,
    pub noncelen: usize,
    pub taglen: usize,
    pub id: i32,
    pub most: i64,
    pub name: String,
}
pub fn alg_of(f: &FnCtx, c: &Call, line: i64) -> R<Alg> {
    let a_ty = bind_of(f, c).get("A").cloned().ok_or_else(|| notr("sealing algorithm", line))?;
    let name = show(&plain(&a_ty));
    let get = |k: &str| -> R<usize> {
        array_len(&f.cx.p, &format!("{name}.{k}")).ok_or_else(|| notr(&format!("algorithm constant {name}.{k}"), line)).map(|v| v as usize)
    };
    let id = match name.as_str() {
        "Aes128Gcm" => 1,
        "Aes256Gcm" => 2,
        "ChaCha20Poly1305" => 3,
        _ => return Err(notr(&format!("sealing algorithm {name}"), line)),
    };
    let most = array_len(&f.cx.p, &format!("{name}.MOST")).unwrap_or(0) as i64 * 0 + match id {
        3 => 1i64 << 62,
        _ => 1i64 << 38,
    };
    Ok(Alg { keylen: get("KEY")?, noncelen: get("NONCE")?, taglen: get("TAG")?, id, most, name })
}
fn free_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let p = opaque_ptr(f, &rv, e.l)?;
    f.emit(format!("call void @gab_free(ptr {p})"));
    Ok(Val::new(ty.clone(), "0".into()))
}

fn gep8(f: &mut FnCtx, base: &str, off: &str) -> String {
    f.ins(&format!("getelementptr i8, ptr {base}, i64 {off}"))
}

fn buf_at(f: &mut FnCtx, buf: &str, off: i64) -> String {
    f.ins(&format!("getelementptr i8, ptr {buf}, i64 {off}"))
}

fn load_i64_at(f: &mut FnCtx, buf: &str, off: i64) -> String {
    let p = buf_at(f, buf, off);
    f.ins(&format!("load i64, ptr {p}"))
}

fn store_i64_at(f: &mut FnCtx, buf: &str, off: i64, v: &str) {
    let p = buf_at(f, buf, off);
    f.emit(format!("store i64 {v}, ptr {p}"));
}

pub fn make_tuple(f: &mut FnCtx, ty: &Ty, parts: &[(Ty, String)]) -> R<String> {
    let slot = temp(f, ty)?;
    let lt = f.cx.llty(ty)?;
    for (i, (pty, pv)) in parts.iter().enumerate() {
        let p = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 {i}"));
        store_value(f, pty, &p, pv);
    }
    Ok(slot)
}

pub fn tup_parts(ty: &Ty) -> Vec<(String, Ty)> {
    match &*plain(ty) {
        Tk::Tup(v) => v.iter().map(|(n, t)| (n.to_string(), t.clone())).collect(),
        _ => vec![],
    }
}

fn kw_iv(f: &mut FnCtx, _purpose: &str) -> R<String> {
    // The RFC 3394 default IV: the purpose stands in the key's type, and the
    // checker refuses a key of another purpose at every use.
    temp_with(f, &[0xa6u8; 8])
}

pub fn key_wrap(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    super::aead::ensure(f.cx);
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let oex = arg_named(c, "other", 0).ok_or_else(|| notr("key.wrap other", e.l))?;
    let ov = value(f, oex)?;
    let op = opaque_ptr(f, &ov, e.l)?;
    let inner = temp_bytes(f, 32)?;
    copy_to(f, &inner, "0", &op, "32");
    let iv = kw_iv(f, &purpose_of(f, c, &ov.ty))?;
    let out = temp_bytes(f, 40)?;
    f.emit(format!("call void @gab_aes_kw_wrap(ptr {kp}, ptr {inner}, ptr {out}, ptr {iv})"));
    let slot = result_array(f, ty, 40)?;
    copy_to(f, &slot, "0", &out, "40");
    Ok(Val::new(ty.clone(), slot))
}

pub fn key_unwrap(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    super::aead::ensure(f.cx);
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let bex = arg_named(c, "bytes", 0).ok_or_else(|| notr("key.unwrap bytes", e.l))?;
    let (_, bp, _) = slice_arg(f, bex, e.l)?;
    let iv = kw_iv(f, &purpose_of(f, c, ty))?;
    let raw = temp_bytes(f, 32)?;
    let ok = f.ins(&format!("call i32 @gab_aes_kw_unwrap(ptr {kp}, ptr {bp}, ptr {raw}, ptr {iv})"));
    let eq = f.ins(&format!("icmp ne i32 {ok}, 0"));
    let mat = mix_purpose(f, &raw, &purpose_of(f, c, ty))?;
    let kv = key_value(f, ty, &mat)?;
    let (et, ev, flag) = fail_attach(f, &eq, "Forged", e.l)?;
    let mut out = Val::new(ty.clone(), kv.v.clone());
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn opener_wrap(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    super::aead::ensure(f.cx);
    let alg = alg_of(f, c, e.l)?;
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let bex = arg_named(c, "by", 0).ok_or_else(|| notr("Opener.wrap by", e.l))?;
    let bv = value(f, bex)?;
    let kp = opaque_ptr(f, &bv, e.l)?;
    let inner = temp_bytes(f, 32)?;
    copy_to(f, &inner, "0", &bp, "32");
    let iv = kw_iv(f, &alg.name)?;
    let total = alg.keylen + 8;
    let out = temp_bytes(f, total)?;
    f.emit(format!("call void @gab_aes_kw_wrap(ptr {kp}, ptr {inner}, ptr {out}, ptr {iv})"));
    let slot = result_array(f, ty, total)?;
    copy_to(f, &slot, "0", &out, &total.to_string());
    Ok(Val::new(ty.clone(), slot))
}

fn opener_unwrap(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    super::aead::ensure(f.cx);
    let alg = alg_of(f, c, e.l)?;
    let bex = arg_named(c, "by", 0).ok_or_else(|| notr("Opener.unwrap by", e.l))?;
    let bv = value(f, bex)?;
    let kp = opaque_ptr(f, &bv, e.l)?;
    let xex = arg_named(c, "bytes", 1).ok_or_else(|| notr("Opener.unwrap bytes", e.l))?;
    let (_, xp, _) = slice_arg(f, xex, e.l)?;
    let iv = kw_iv(f, &alg.name)?;
    let raw = temp_bytes(f, 32)?;
    let ok = f.ins(&format!("call i32 @gab_aes_kw_unwrap(ptr {kp}, ptr {xp}, ptr {raw}, ptr {iv})"));
    let eq = f.ins(&format!("icmp ne i32 {ok}, 0"));
    let buf = f.ins("call ptr @gab_alloc_must(i64 80)");
    copy_to(f, &buf, "0", &raw, &alg.keylen.to_string());
    let ap = buf_at(f, &buf, 72);
    f.emit(format!("store i8 {}, ptr {ap}", alg.id));
    let ov = wrap_ptr(f, ty, &buf)?;
    let (et, ev, flag) = fail_attach(f, &eq, "Forged", e.l)?;
    let mut out = Val::new(ty.clone(), ov.v.clone());
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

pub fn alloc_sealer_buf(f: &mut FnCtx, alg: &Alg, key: &str, start: &str) -> R<String> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 80)");
    copy_to(f, &buf, "0", key, &alg.keylen.to_string());
    copy_to(f, &buf, "32", start, &alg.noncelen.to_string());
    store_i64_at(f, &buf, 56, "0");
    store_i64_at(f, &buf, 64, "0");
    let ap = buf_at(f, &buf, 72);
    f.emit(format!("store i8 {}, ptr {ap}", alg.id));
    Ok(buf)
}

pub fn alloc_opener_buf(f: &mut FnCtx, alg: &Alg, key: &str) -> R<String> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 80)");
    copy_to(f, &buf, "0", key, &alg.keylen.to_string());
    let ap = buf_at(f, &buf, 72);
    f.emit(format!("store i8 {}, ptr {ap}", alg.id));
    Ok(buf)
}

fn sealer_generate(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    let parts = tup_parts(ty);
    let (sty, oty) = (parts[0].1.clone(), parts[1].1.clone());
    let key = temp_bytes(f, 32)?;
    f.emit(format!("call i64 @gab_random(ptr {key}, i64 {})", alg.keylen));
    let start = temp_bytes(f, alg.noncelen.max(1))?;
    let sbuf = alloc_sealer_buf(f, &alg, &key, &start)?;
    let sv = wrap_ptr(f, &sty, &sbuf)?;
    let obuf = alloc_opener_buf(f, &alg, &key)?;
    let ovv = wrap_ptr(f, &oty, &obuf)?;
    let slot = make_tuple(f, ty, &[(sty, sv.v.clone()), (oty, ovv.v.clone())])?;
    Ok(Val::new(ty.clone(), slot))
}

fn opener_import(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    let (_, p, n) = slice_arg(f, &c.a[0].1, e.l)?;
    let key = temp_bytes(f, 32)?;
    let le = f.ins(&format!("icmp ule i64 {n}, 32"));
    let take = f.ins(&format!("select i1 {le}, i64 {n}, i64 32"));
    copy_to(f, &key, "0", &p, &take);
    let buf = alloc_opener_buf(f, &alg, &key)?;
    wrap_ptr(f, ty, &buf)
}

pub fn nonce_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    let sex = arg_named(c, "start", 0).ok_or_else(|| notr("nonce start", e.l))?;
    let (_, sp, _) = slice_arg(f, sex, e.l)?;
    let nex = arg_named(c, "number", 1).ok_or_else(|| notr("nonce number", e.l))?;
    let nv = value(f, nex)?;
    let slot = result_array(f, ty, alg.noncelen)?;
    for i in 0..alg.noncelen {
        let at = gep8(f, &sp, &i.to_string());
        let sb = f.ins(&format!("load i8, ptr {at}"));
        let nb = if i + 8 < alg.noncelen {
            "0".to_string()
        } else {
            let shift = 8 * (alg.noncelen - 1 - i);
            let num = if shift == 0 {
                nv.v.clone()
            } else {
                let shifted = f.ins(&format!("lshr i64 {}, {shift}", nv.v));
                shifted
            };
            let t = f.ins(&format!("trunc i64 {num} to i8"));
            t
        };
        let xb = f.ins(&format!("xor i8 {sb}, {nb}"));
        let op = gep8(f, &slot, &i.to_string());
        f.emit(format!("store i8 {xb}, ptr {op}"));
    }
    Ok(Val::new(ty.clone(), slot))
}

fn aead_crypt(f: &mut FnCtx, alg: &Alg, decrypt: bool, key: &str, nonce: &str, aad: (&str, &str), inp: (&str, &str), outp: &str, tag: &str, line: i64) -> R<String> {
    if f.cx.is_ptx() {
        return Err(notr("sealed text on nvptx64", line));
    }
    let klen = alg.keylen.to_string();
    Ok(match (alg.id, decrypt) {
        (1 | 2, false) => {
            gcm::ensure(f.cx);
            f.emit(format!("call void @gab_aes_gcm_enc(ptr {key}, i64 {klen}, ptr {nonce}, ptr {}, i64 {}, ptr {}, i64 {}, ptr {outp}, ptr {tag})", aad.0, aad.1, inp.0, inp.1));
            "1".into()
        }
        (1 | 2, true) => {
            gcm::ensure(f.cx);
            f.ins(&format!("call i32 @gab_aes_gcm_dec(ptr {key}, i64 {klen}, ptr {nonce}, ptr {}, i64 {}, ptr {}, i64 {}, ptr {outp}, ptr {tag})", aad.0, aad.1, inp.0, inp.1))
        }
        (_, false) => {
            chacha::ensure(f.cx);
            f.emit(format!("call void @gab_chacha20poly_enc(ptr {key}, ptr {nonce}, ptr {}, i64 {}, ptr {}, i64 {}, ptr {outp}, ptr {tag})", aad.0, aad.1, inp.0, inp.1));
            "1".into()
        }
        (_, true) => {
            chacha::ensure(f.cx);
            f.ins(&format!("call i32 @gab_chacha20poly_dec(ptr {key}, ptr {nonce}, ptr {}, i64 {}, ptr {}, i64 {}, ptr {outp}, ptr {tag})", aad.0, aad.1, inp.0, inp.1))
        }
    })
}

fn seal_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    if alg.id == 3 {
        chacha::ensure(f.cx);
    } else {
        gcm::ensure(f.cx);
    }
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let dex = arg_named(c, "data", 0).ok_or_else(|| notr("seal data", e.l))?;
    let tex = arg_named(c, "text", 1).ok_or_else(|| notr("seal text", e.l))?;
    let sex = arg_named(c, "sealed", 2).ok_or_else(|| notr("seal sealed", e.l))?;
    let (_, dp, dl) = slice_arg(f, dex, e.l)?;
    let (_, tp, tl) = slice_arg(f, tex, e.l)?;
    let (_, sep, _) = slice_arg(f, sex, e.l)?;
    let parts = tup_parts(ty);
    let slot = temp(f, ty)?;
    let tagt = parts[1].1.clone();
    let tagbuf = temp(f, &tagt)?;
    let counter = load_i64_at(f, &bp, 56);
    let bytes = load_i64_at(f, &bp, 64);
    let tot = f.ins(&format!("add i64 {bytes}, {tl}"));
    let ov1 = f.ins(&format!("icmp ugt i64 {tot}, {}", alg.most));
    let ov2 = f.ins(&format!("icmp eq i64 {counter}, -1"));
    let exh = f.ins(&format!("or i1 {ov1}, {ov2}"));
    let ok_bb = f.new_bb("sealok");
    let bad_bb = f.new_bb("sealbad");
    let join_bb = f.new_bb("sealjoin");
    f.cbr(&exh, &bad_bb, &ok_bb);
    f.start_bb(&ok_bb);
    let nonce = temp_bytes(f, alg.noncelen.max(1))?;
    for i in 0..alg.noncelen {
        let sat = gep8(f, &bp, &format!("{}", 32 + i));
        let sb = f.ins(&format!("load i8, ptr {sat}"));
        let nb = if i + 8 < alg.noncelen {
            "0".to_string()
        } else {
            let shift = 8 * (alg.noncelen - 1 - i);
            let num = if shift == 0 { counter.clone() } else { f.ins(&format!("lshr i64 {counter}, {shift}")) };
            f.ins(&format!("trunc i64 {num} to i8"))
        };
        let xb = f.ins(&format!("xor i8 {sb}, {nb}"));
        let nat = gep8(f, &nonce, &i.to_string());
        f.emit(format!("store i8 {xb}, ptr {nat}"));
    }
    let _ = aead_crypt(f, &alg, false, &bp, &nonce, (&dp, &dl), (&tp, &tl), &sep, &tagbuf, e.l)?;
    let nc = f.ins(&format!("add i64 {counter}, 1"));
    store_i64_at(f, &bp, 56, &nc);
    store_i64_at(f, &bp, 64, &tot);
    let lt = f.cx.llty(ty)?;
    let n0 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 0"));
    f.emit(format!("store i64 {counter}, ptr {n0}"));
    let t1 = f.ins(&format!("getelementptr {lt}, ptr {slot}, i64 0, i32 1"));
    copy_to(f, &t1, "0", &tagbuf, &alg.taglen.to_string());
    f.br(&join_bb);
    f.start_bb(&bad_bb);
    f.br(&join_bb);
    f.start_bb(&join_bb);
    let loaded = load_value(f, ty, &slot)?;
    let neg = f.ins(&format!("xor i1 {exh}, true"));
    let (et, ev, flag) = fail_attach(f, &neg, "Exhausted", e.l)?;
    let mut out = Val::new(ty.clone(), loaded);
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

fn open_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let nex = arg_named(c, "nonce", 0).ok_or_else(|| notr("open nonce", e.l))?;
    let dex = arg_named(c, "data", 1).ok_or_else(|| notr("open data", e.l))?;
    let sex = arg_named(c, "sealed", 2).ok_or_else(|| notr("open sealed", e.l))?;
    let tex = arg_named(c, "tag", 3).ok_or_else(|| notr("open tag", e.l))?;
    let oex = arg_named(c, "text", 4).ok_or_else(|| notr("open text", e.l))?;
    let (_, np, _) = slice_arg(f, nex, e.l)?;
    let (_, dp, dl) = slice_arg(f, dex, e.l)?;
    let (_, sep, sl) = slice_arg(f, sex, e.l)?;
    let (_, tgp, _) = slice_arg(f, tex, e.l)?;
    let (_, outp, _) = slice_arg(f, oex, e.l)?;
    let r = aead_crypt(f, &alg, true, &bp, &np, (&dp, &dl), (&sep, &sl), &outp, &tgp, e.l)?;
    let eq = f.ins(&format!("icmp ne i32 {r}, 0"));
    forged_fail(f, ty, &eq, e.l)
}

pub fn label_used(f: &mut FnCtx, buf: &str, label: (&str, &str)) -> R<String> {
    let found = temp(f, &named8())?;
    f.emit(format!("store i8 0, ptr {found}"));
    let count = load_i64_at(f, buf, 40);
    let i_slot = f.alloca(&i64ty(), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let head = f.new_bb("ulhead");
    let body = f.new_bb("ulbody");
    let cmp = f.new_bb("ulcmp");
    let next = f.new_bb("ulnext");
    let fbb = f.new_bb("ulfond");
    let done = f.new_bb("uldone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {count}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let eoff = f.ins(&format!("mul i64 {i}, 264"));
    let eoff = f.ins(&format!("add i64 {eoff}, 64"));
    let ep = gep8(f, buf, &eoff);
    let elen2 = f.ins(&format!("load i64, ptr {ep}"));
    let eql = f.ins(&format!("icmp eq i64 {elen2}, {}", label.1));
    f.cbr(&eql, &cmp, &next);
    f.start_bb(&cmp);
    let srcp = f.ins(&format!("add i64 {eoff}, 8"));
    let ent = gep8(f, buf, &srcp);
    let r = f.ins(&format!("call i32 @memcmp(ptr {ent}, ptr {}, i64 {})", label.0, label.1));
    let is0 = f.ins(&format!("icmp eq i32 {r}, 0"));
    f.cbr(&is0, &fbb, &next);
    f.start_bb(&fbb);
    f.emit(format!("store i8 1, ptr {found}"));
    f.emit(format!("store i64 {count}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&next);
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let full = f.ins(&format!("icmp uge i64 {count}, 32"));
    let fb = f.ins(&format!("load i8, ptr {found}"));
    let bz = f.ins(&format!("icmp ne i8 {fb}, 0"));
    let any = f.ins(&format!("or i1 {bz}, {full}"));
    let byte = f.ins(&format!("select i1 {any}, i8 1, i8 0"));
    f.emit(format!("store i8 {byte}, ptr {found}"));
    Ok(found)
}

fn named8() -> Ty {
    Arc::new(Tk::N("i8".into(), vec![], None, None))
}

pub fn mark_used(f: &mut FnCtx, buf: &str, label: (&str, &str)) -> R<()> {
    let count = load_i64_at(f, buf, 40);
    let eoff = f.ins(&format!("mul i64 {count}, 264"));
    let eoff = f.ins(&format!("add i64 {eoff}, 64"));
    let ep = gep8(f, buf, &eoff);
    f.emit(format!("store i64 {}, ptr {ep}", label.1));
    let doff = f.ins(&format!("add i64 {eoff}, 8"));
    copy_to(f, buf, &doff, label.0, label.1);
    let nc = f.ins(&format!("add i64 {count}, 1"));
    store_i64_at(f, buf, 40, &nc);
    Ok(())
}

pub fn ok_of_used(f: &mut FnCtx, found: &str) -> R<String> {
    let b = f.ins(&format!("load i8, ptr {found}"));
    let z = f.ins(&format!("icmp eq i8 {b}, 0"));
    Ok(z)
}

pub fn session_alloc(f: &mut FnCtx, scrub: &str, side: u8, ty: &Ty) -> R<Val> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 8704)");
    copy_to(f, &buf, "0", scrub, "32");
    let sp = buf_at(f, &buf, 32);
    f.emit(format!("store i8 {side}, ptr {sp}"));
    store_i64_at(f, &buf, 40, "0");
    wrap_ptr(f, ty, &buf)
}

pub fn side_of(ty: &Ty) -> u8 {
    let p = plain(ty);
    let a = targs(&p);
    let s = a.first().map(|x| show(&plain(x))).unwrap_or_default();
    match s.trim_start_matches('.') {
        "answered" => 1,
        "mine" => 2,
        "theirs" => 3,
        _ => 0,
    }
}

pub fn side_name_of(f: &FnCtx, c: &Call, ty: &Ty) -> String {
    if let Some(s) = bind_of(f, c).get("S") {
        return show(&plain(s)).trim_start_matches('.').to_string();
    }
    targs(&plain(ty)).first().map(|x| show(&plain(x)).trim_start_matches('.').to_string()).unwrap_or_default()
}
