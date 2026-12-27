//! The operations of SYNTAX.md 13: hash, HKDF, keys and their tags. A key stands
//! in emitted code as one allocated 32-byte buffer behind a `{ ptr }` value; the
//! layout is this compiler's own and is read only here.
use super::call::bind_of;
use super::cx::*;
use super::ed25519;
use super::expr::*;
use super::ops::recv_value;
use super::sha256;
use super::types::*;
use super::val::*;
use crate::vc::prog::*;
use std::sync::Arc;

pub fn op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, owner: &str, name: &str) -> R<Val> {
    // A builtin operation has no emitted instance to instantiate its result
    // type: `Opener.wrap` stands in the typed program as `[A.KEY + 8]u8` with
    // `A` free, and only the call's bindings decide it. Substitute them here
    // so every result below carries the concrete type (`[40]u8`) instead of a
    // generic length the caller cannot materialise.
    let concrete = f.cx.subst(ty, &bind_of(f, c));
    let ty = &concrete;
    match (owner, name) {
        ("crypto", "hash") => hash_op(f, e, c, ty),
        ("crypto", "extract") => extract_op(f, e, c, ty),
        ("crypto", "expand") => expand_op(f, e, c, ty),
        ("key", "free") => key_free(f, e, c, ty),
        ("key", "generate") => key_generate(f, e, c, ty),
        ("key", "import") => key_import(f, e, c, ty),
        ("key", "derive") => key_derive(f, e, c, ty),
        ("key", "tag") => key_tag(f, e, c, ty, 16),
        ("key", "tag_raw") => key_tag(f, e, c, ty, 32),
        ("key", "verify") => key_verify(f, e, c, ty),
        ("key", "verify_raw") => key_verify(f, e, c, ty),
        ("key", "sign") => key_sign(f, e, c, ty),
        ("key", "sign_raw") => key_sign(f, e, c, ty),
        ("key", "public") => key_public(f, e, c, ty),
        ("key", "public_raw") => key_public(f, e, c, ty),
        ("key", "import_sector") => key_import_sector(f, e, c, ty),
        ("key", "seal_sector") => sector_op(f, e, c, ty, false),
        ("key", "open_sector") => sector_op(f, e, c, ty, true),
        ("crypto", "verify_signature") => sig_verify(f, e, c, ty),
        ("key", "finish") => super::agree::finish_op(f, e, c, ty),
        ("key", "wrap") => super::session::key_wrap(f, e, c, ty),
        ("key", "unwrap") => super::session::key_unwrap(f, e, c, ty),
        ("crypto", "nonce") => super::session::nonce_op(f, e, c, ty),
        ("crypto", "exchange_begin") => super::agree::exchange_begin(f, e, c, ty),
        ("crypto", "exchange_answer") => super::agree::exchange_answer(f, e, c, ty),
        ("Sealer" | "Opener" | "session_secret" | "traffic_keys", _) => super::session::op(f, e, c, ty, owner, name),
        _ => Err(notr(&format!("operation {owner}.{name}"), e.l)),
    }
}

fn named(name: &str) -> Ty {
    Arc::new(Tk::N(name.into(), vec![], None, None))
}

pub fn i64ty() -> Ty {
    named("i64")
}

pub fn result_array(f: &mut FnCtx, ty: &Ty, n: usize) -> R<String> {
    if n == 0 {
        let t = Arc::new(Tk::A("1".into(), named("u8")));
        return temp(f, &t);
    }
    // The type as the call stands may still carry a symbolic length the caller
    // cannot count out (`[A.KEY + 8]u8` at `Opener.wrap`); the caller here knows
    // the length it computed, so a byte array of that length stands in for it.
    let t = f.subst(ty);
    match temp(f, &t) {
        Ok(s) => Ok(s),
        Err(_) => match &*plain(&t) {
            Tk::A(_, x) if ntype(x) == "u8" => temp_bytes(f, n),
            _ => temp(f, ty),
        },
    }
}

pub fn temp_bytes(f: &mut FnCtx, n: usize) -> R<String> {
    let t = Arc::new(Tk::A(Arc::<str>::from(n.max(1).to_string()), named("u8")));
    temp(f, &t)
}

fn put_bytes(f: &mut FnCtx, at: &str, off: i64, bytes: &[u8]) {
    for (i, b) in bytes.iter().enumerate() {
        let p = f.ins(&format!("getelementptr i8, ptr {at}, i64 {}", off + i as i64));
        f.emit(format!("store i8 {b}, ptr {p}"));
    }
}

pub fn temp_with(f: &mut FnCtx, bytes: &[u8]) -> R<String> {
    let slot = temp_bytes(f, bytes.len())?;
    put_bytes(f, &slot, 0, bytes);
    Ok(slot)
}

pub fn copy_to(f: &mut FnCtx, dst: &str, doff: &str, src: &str, len: &str) {
    let d = f.ins(&format!("getelementptr i8, ptr {dst}, i64 {doff}"));
    f.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {d}, ptr {src}, i64 {len}, i1 false)"));
}

pub fn slice_arg(f: &mut FnCtx, ex: &Ex, line: i64) -> R<(Ty, String, String)> {
    let v = value(f, ex)?;
    slice_of(f, &v, line)
}

pub fn arg_named<'a>(c: &'a Call, name: &str, idx: usize) -> Option<&'a Ex> {
    c.a.iter().find(|(n, _)| n.as_deref() == Some(name)).map(|(_, x)| x).or_else(|| c.a.get(idx).map(|(_, x)| x))
}

/// The buffer behind an opaque `{ ptr }` value: a pointer to its slot, by value or
/// behind a borrow, holding the buffer pointer in its one field.
pub fn opaque_ptr(f: &mut FnCtx, v: &Val, line: i64) -> R<String> {
    let t = plain(&v.ty);
    let place = if matches!(&*t, Tk::R(..)) {
        deref_place(f, v, line)?.1
    } else {
        v.v.clone()
    };
    let loaded = f.ins(&format!("load {{ ptr }}, ptr {place}"));
    Ok(f.ins(&format!("extractvalue {{ ptr }} {loaded}, 0")))
}

pub fn wrap_ptr(f: &mut FnCtx, ty: &Ty, buf: &str) -> R<Val> {
    let slot = temp(f, ty)?;
    let one = f.ins(&format!("insertvalue {{ ptr }} undef, ptr {buf}, 0"));
    f.emit(format!("store {{ ptr }} {one}, ptr {slot}"));
    Ok(Val::new(ty.clone(), slot))
}

pub fn purpose_of(f: &FnCtx, c: &Call, ty: &Ty) -> String {
    if let Some(p) = bind_of(f, c).get("P") {
        return show(&plain(p)).trim_start_matches('.').to_string();
    }
    targs(&plain(ty)).first().map(|a| show(&plain(a)).trim_start_matches('.').to_string()).unwrap_or_default()
}

/// A key holds its bytes as they are for every purpose: the purpose stands in
/// the type, misuse across purposes is refused by the checker, and wrapping
/// binds the purpose into the key wrap IV (session.rs). Transforming the
/// bytes here would change an imported exchange key out of the scalar its
/// importer meant to give.
pub fn mix_purpose(_f: &mut FnCtx, raw: &str, _purpose: &str) -> R<String> {
    Ok(raw.to_string())
}

pub fn key_value(f: &mut FnCtx, ty: &Ty, material: &str) -> R<Val> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 32)");
    copy_to(f, &buf, "0", material, "32");
    wrap_ptr(f, ty, &buf)
}

fn hash_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    sha256::ensure_base(f.cx);
    let (_, p, n) = slice_arg(f, &c.a[0].1, e.l)?;
    let slot = result_array(f, ty, 32)?;
    f.emit(format!("call void @gab_sha256(ptr {p}, i64 {n}, ptr {slot})"));
    Ok(Val::new(ty.clone(), slot))
}

pub fn hmac_to(f: &mut FnCtx, key: &str, klen: &str, d1: (&str, &str), d2: (&str, &str)) -> R<String> {
    sha256::ensure_hmac(f.cx);
    let out = temp_bytes(f, 32)?;
    f.emit(format!("call void @gab_hmac_sha256(ptr {key}, i64 {klen}, ptr {}, i64 {}, ptr {}, i64 {}, ptr {out})", d1.0, d1.1, d2.0, d2.1));
    Ok(out)
}

fn extract_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, sp, sn) = slice_arg(f, &c.a[0].1, e.l)?;
    let (_, ip, il) = slice_arg(f, &c.a[1].1, e.l)?;
    let key = temp_bytes(f, 64)?;
    let over = f.ins(&format!("icmp ugt i64 {sn}, 64"));
    let head = f.new_bb("exhead");
    let hash_bb = f.new_bb("exhash");
    let done_bb = f.new_bb("exdone");
    f.cbr(&over, &hash_bb, &done_bb);
    f.start_bb(&hash_bb);
    let kh = temp_bytes(f, 32)?;
    f.emit(format!("call void @gab_sha256(ptr {sp}, i64 {sn}, ptr {kh})"));
    copy_to(f, &key, "0", &kh, "32");
    f.br(&done_bb);
    f.start_bb(&done_bb);
    let short = f.ins(&format!("icmp ule i64 {sn}, 64"));
    let take = f.ins(&format!("select i1 {short}, i64 {sn}, i64 0"));
    copy_to(f, &key, "0", &sp, &take);
    let _ = head;
    let out = hmac_to(f, &key, "64", (&ip, &il), (&key, "0"))?;
    let slot = result_array(f, ty, 32)?;
    copy_to(f, &slot, "0", &out, "32");
    Ok(Val::new(ty.clone(), slot))
}

/// HKDF-Expand (RFC 5869) into `out`, `out_len` bytes, one block at a time.
pub fn expand_to(f: &mut FnCtx, secret: &str, info: &str, info_len: &str, out_len: usize, out: &str) -> R<()> {
    sha256::ensure_hmac3(f.cx);
    let prev = temp_bytes(f, 32)?;
    let blk = temp_bytes(f, 32)?;
    let ctrb = temp_bytes(f, 1)?;
    let i_slot = f.alloca(&i64ty(), false)?;
    f.emit(format!("store i64 1, ptr {i_slot}"));
    let done_slot = f.alloca(&i64ty(), false)?;
    f.emit(format!("store i64 0, ptr {done_slot}"));
    let head = f.new_bb("hkhead");
    let body = f.new_bb("hkbody");
    let done = f.new_bb("hkdone");
    f.br(&head);
    f.start_bb(&head);
    let done_n = f.ins(&format!("load i64, ptr {done_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {done_n}, {out_len}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cb = f.ins(&format!("trunc i64 {i} to i8"));
    f.emit(format!("store i8 {cb}, ptr {ctrb}"));
    let one = f.ins(&format!("icmp eq i64 {i}, 1"));
    let prevlen = f.ins(&format!("select i1 {one}, i64 0, i64 32"));
    f.emit(format!("call void @gab_hmac_sha256_3(ptr {secret}, i64 32, ptr {prev}, i64 {prevlen}, ptr {info}, i64 {info_len}, ptr {ctrb}, i64 1, ptr {blk})"));
    let left = f.ins(&format!("sub i64 {out_len}, {done_n}"));
    let take_le = f.ins(&format!("icmp ule i64 32, {left}"));
    let take = f.ins(&format!("select i1 {take_le}, i64 32, i64 {left}"));
    copy_to(f, out, &done_n, &blk, &take);
    copy_to(f, &prev, "0", &blk, "32");
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    let nd = f.ins(&format!("add i64 {done_n}, {take}"));
    f.emit(format!("store i64 {nd}, ptr {done_slot}"));
    f.br(&head);
    f.start_bb(&done);
    Ok(())
}

fn expand_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, sp, _) = slice_arg(f, &c.a[0].1, e.l)?;
    let (_, lp, ll) = slice_arg(f, &c.a[1].1, e.l)?;
    let (_, xp, xl) = slice_arg(f, &c.a[2].1, e.l)?;
    let info = temp_bytes(f, 4096)?;
    copy_to(f, &info, "0", &lp, &ll);
    let ilen = f.ins(&format!("add i64 {ll}, {xl}"));
    copy_to(f, &info, &ll, &xp, &xl);
    let slot = result_array(f, ty, 32)?;
    expand_to(f, &sp, &info, &ilen, 32, &slot)?;
    Ok(Val::new(ty.clone(), slot))
}

/// HKDF-Expand-Label (RFC 8446 section 7.1) with `prefix` before the label.
pub fn expand_label_to(
    f: &mut FnCtx,
    secret: &str,
    prefix: &str,
    label: (&str, &str),
    context: (&str, &str),
    out_len: usize,
    out: &str,
) -> R<()> {
    let info = temp_bytes(f, 4096)?;
    let pfx = temp_with(f, prefix.as_bytes())?;
    let hi = (out_len >> 8) as u8;
    let lo = (out_len & 0xff) as u8;
    put_bytes(f, &info, 0, &[hi, lo]);
    let lab_len = f.ins(&format!("add i64 {}, {}", prefix.len(), label.1));
    let lab_byte = f.ins(&format!("trunc i64 {lab_len} to i8"));
    let p2 = f.ins(&format!("getelementptr i8, ptr {info}, i64 2"));
    f.emit(format!("store i8 {lab_byte}, ptr {p2}"));
    copy_to(f, &info, "3", &pfx, &prefix.len().to_string());
    let loff = f.ins(&format!("add i64 3, {}", prefix.len()));
    copy_to(f, &info, &loff, label.0, label.1);
    let cpos = f.ins(&format!("add i64 {loff}, {}", label.1));
    let ctx_byte = f.ins(&format!("trunc i64 {} to i8", context.1));
    let cp = f.ins(&format!("getelementptr i8, ptr {info}, i64 {cpos}"));
    f.emit(format!("store i8 {ctx_byte}, ptr {cp}"));
    let coff = f.ins(&format!("add i64 {cpos}, 1"));
    copy_to(f, &info, &coff, context.0, context.1);
    let ilen = f.ins(&format!("add i64 {coff}, {}", context.1));
    expand_to(f, secret, &info, &ilen, out_len, out)
}

pub fn forged_fail(f: &mut FnCtx, ty: &Ty, eq: &str, line: i64) -> R<Val> {
    fail_named(f, ty, eq, "Forged", line)
}

pub fn fail_named(f: &mut FnCtx, ty: &Ty, eq: &str, err: &str, line: i64) -> R<Val> {
    let (et, ev, flag) = fail_attach(f, eq, err, line)?;
    let mut out = Val::new(ty.clone(), "0".into());
    out.fail = Some((et, ev));
    out.fail_flag = Some(flag);
    Ok(out)
}

pub fn fail_attach(f: &mut FnCtx, eq: &str, err: &str, line: i64) -> R<(Ty, String, String)> {
    let di = f.cx.p.core(err)
        .or_else(|| f.cx.p.decls_all().iter().position(|d| &*d.name == err && &*d.kind == "record"))
        .ok_or_else(|| notr(err, line))?;
    let et = Arc::new(Tk::N(err.into(), vec![], Some(di), None));
    let ev = temp(f, &et)?;
    let flag = temp(f, &named("i8"))?;
    let byte = f.ins(&format!("select i1 {eq}, i8 0, i8 1"));
    f.emit(format!("store i8 {byte}, ptr {flag}"));
    Ok((et, ev, flag))
}

fn key_free(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let p = opaque_ptr(f, &rv, e.l)?;
    f.emit(format!("call void @gab_free(ptr {p})"));
    Ok(Val::new(ty.clone(), "0".into()))
}

fn key_generate(f: &mut FnCtx, _e: &Ex, _c: &Call, ty: &Ty) -> R<Val> {
    let raw = temp_bytes(f, 32)?;
    f.emit(format!("call i64 @gab_random(ptr {raw}, i64 32)"));
    key_value(f, ty, &raw)
}

fn key_import(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, p, n) = slice_arg(f, &c.a[0].1, e.l)?;
    let raw = temp_bytes(f, 32)?;
    let le = f.ins(&format!("icmp ule i64 {n}, 32"));
    let take = f.ins(&format!("select i1 {le}, i64 {n}, i64 32"));
    copy_to(f, &raw, "0", &p, &take);
    let purpose = purpose_of(f, c, ty);
    let mat = mix_purpose(f, &raw, &purpose)?;
    key_value(f, ty, &mat)
}

/// A sector key holds both 256-bit keys (tweak then data) in one 64-byte
/// buffer, where an ordinary key's buffer holds 32.
pub fn key_value64(f: &mut FnCtx, ty: &Ty, material: &str) -> R<Val> {
    let buf = f.ins("call ptr @gab_alloc_must(i64 64)");
    copy_to(f, &buf, "0", material, "64");
    wrap_ptr(f, ty, &buf)
}

fn key_import_sector(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let (_, p, n) = slice_arg(f, &c.a[0].1, e.l)?;
    let raw = temp_bytes(f, 64)?;
    f.emit(format!("call void @llvm.memset.p0.i64(ptr {raw}, i8 0, i64 64, i1 false)"));
    let le = f.ins(&format!("icmp ule i64 {n}, 64"));
    let take = f.ins(&format!("select i1 {le}, i64 {n}, i64 64"));
    copy_to(f, &raw, "0", &p, &take);
    key_value64(f, ty, &raw)
}

/// XTS-AES-256 with the sector number as the tweak (SYNTAX.md 13.3). The
/// byte length is a multiple of 16 by the operation's requires; the helper
/// reads whole blocks only.
fn sector_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, decrypt: bool) -> R<Val> {
    super::aead::ensure(f.cx);
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let numex = arg_named(c, "number", 0).ok_or_else(|| notr("sector number", e.l))?;
    let nv = value(f, numex)?;
    let twk = temp_bytes(f, 16)?;
    {
        let lt = f.cx.llty(&plain(&nv.ty)).unwrap_or_else(|_| "i128".into());
        if lt == "i128" {
            f.emit(format!("store i128 {}, ptr {twk}", nv.v));
        } else {
            let lo = f.ins(&format!("trunc {lt} {} to i64", nv.v));
            f.emit(format!("store i64 {lo}, ptr {twk}"));
            let hi_p = f.ins(&format!("getelementptr i8, ptr {twk}, i64 8"));
            f.emit(format!("store i64 0, ptr {hi_p}"));
        }
    }
    // seal: (text, sealed out); open: (sealed, text out).
    let (inex, outex) = if decrypt {
        (arg_named(c, "sealed", 1), arg_named(c, "text", 2))
    } else {
        (arg_named(c, "text", 1), arg_named(c, "sealed", 2))
    };
    let iex = inex.ok_or_else(|| notr("sector input", e.l))?;
    let oex = outex.ok_or_else(|| notr("sector output", e.l))?;
    let (_, ip, il) = slice_arg(f, iex, e.l)?;
    let (_, op, _) = slice_arg(f, oex, e.l)?;
    let helper = if decrypt { "gab_aes_xts_dec" } else { "gab_aes_xts_enc" };
    f.emit(format!("call void @{helper}(ptr {kp}, ptr {twk}, ptr {ip}, ptr {op}, i64 {il})"));
    Ok(Val::new(ty.clone(), "0".into()))
}

fn key_derive(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let ctx = arg_named(c, "context", 0).ok_or_else(|| notr("key.derive context", e.l))?;
    let (cp, cl) = tag_context_prefix(f, ctx, e.l)?;
    let empty = temp_bytes(f, 1)?;
    let raw = hmac_to(f, &kp, "32", (&cp, &cl), (&empty, "0"))?;
    let purpose = purpose_of(f, c, ty);
    let mat = mix_purpose(f, &raw, &purpose)?;
    key_value(f, ty, &mat)
}

/// The prefix a tag context puts before its data: nothing when raw, else its name
/// with a length byte (SYNTAX.md 13.3). Only a declared context is read.
fn tag_context_prefix(f: &mut FnCtx, ex: &Ex, line: i64) -> R<(String, String)> {
    let K::Id(name) = &ex.k else {
        return Err(notr("tag context", line));
    };
    let here = f.cx.p.d(f.info.decl).m;
    let find = |m: Option<usize>| {
        f.cx.p.decls_all().iter().position(|d| &*d.kind == "declare" && d.name.as_ref() == name.as_ref() && m.map_or(true, |mm| d.m == mm))
    };
    let Some(di) = find(Some(here)).or_else(|| find(None)) else {
        return Err(notr("tag context", line));
    };
    let text = f.cx.p.d(di).uses.first().cloned().unwrap_or_default();
    let raw = crate::base::rx::rx(r"raw:\s*true").cap(&text).is_some();
    if raw {
        let z = temp_bytes(f, 1)?;
        return Ok((z, "0".into()));
    }
    let dname = f.cx.p.d(di).name.to_string();
    let buf = temp_bytes(f, dname.len() + 1)?;
    let p0 = f.ins(&format!("getelementptr i8, ptr {buf}, i64 0"));
    f.emit(format!("store i8 {}, ptr {p0}", dname.len() as u8));
    put_bytes(f, &buf, 1, dname.as_bytes());
    Ok((buf, (dname.len() + 1).to_string()))
}

fn key_tag(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, keep: usize) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let ctx = arg_named(c, "context", 0).ok_or_else(|| notr("tag context", e.l))?;
    let (cp, cl) = tag_context_prefix(f, ctx, e.l)?;
    let dex = arg_named(c, "data", 1).ok_or_else(|| notr("tag data", e.l))?;
    let (_, dp, dl) = slice_arg(f, dex, e.l)?;
    let mac = hmac_to(f, &kp, "32", (&cp, &cl), (&dp, &dl))?;
    let slot = result_array(f, ty, keep)?;
    copy_to(f, &slot, "0", &mac, &keep.to_string());
    Ok(Val::new(ty.clone(), slot))
}

fn key_verify(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let ctx = arg_named(c, "context", 0).ok_or_else(|| notr("tag context", e.l))?;
    let (cp, cl) = tag_context_prefix(f, ctx, e.l)?;
    let dex = arg_named(c, "data", 1).ok_or_else(|| notr("tag data", e.l))?;
    let (_, dp, dl) = slice_arg(f, dex, e.l)?;
    let tex = arg_named(c, "tag", 2).ok_or_else(|| notr("tag value", e.l))?;
    let (_, tp, tl) = slice_arg(f, tex, e.l)?;
    let mac = hmac_to(f, &kp, "32", (&cp, &cl), (&dp, &dl))?;
    let acc = f.alloca(&i64ty(), false)?;
    f.emit(format!("store i64 0, ptr {acc}"));
    let badlen = f.ins(&format!("icmp ugt i64 {tl}, 32"));
    let b1 = f.ins(&format!("select i1 {badlen}, i64 1, i64 0"));
    f.emit(format!("store i64 {b1}, ptr {acc}"));
    let i_slot = f.alloca(&i64ty(), false)?;
    f.emit(format!("store i64 0, ptr {i_slot}"));
    let cmp_len = f.ins(&format!("select i1 {badlen}, i64 32, i64 {tl}"));
    let head = f.new_bb("taghead");
    let body = f.new_bb("tagbody");
    let done = f.new_bb("tagdone");
    f.br(&head);
    f.start_bb(&head);
    let i = f.ins(&format!("load i64, ptr {i_slot}"));
    let cont = f.ins(&format!("icmp ult i64 {i}, {cmp_len}"));
    f.cbr(&cont, &body, &done);
    f.start_bb(&body);
    let mp = f.ins(&format!("getelementptr i8, ptr {mac}, i64 {i}"));
    let gp = f.ins(&format!("getelementptr i8, ptr {tp}, i64 {i}"));
    let mb = f.ins(&format!("load i8, ptr {mp}"));
    let gb = f.ins(&format!("load i8, ptr {gp}"));
    let x = f.ins(&format!("xor i8 {mb}, {gb}"));
    let xw = f.ins(&format!("zext i8 {x} to i64"));
    let cur = f.ins(&format!("load i64, ptr {acc}"));
    let nx = f.ins(&format!("or i64 {cur}, {xw}"));
    f.emit(format!("store i64 {nx}, ptr {acc}"));
    let ni = f.ins(&format!("add i64 {i}, 1"));
    f.emit(format!("store i64 {ni}, ptr {i_slot}"));
    f.br(&head);
    f.start_bb(&done);
    let accv = f.ins(&format!("load i64, ptr {acc}"));
    let eq = f.ins(&format!("icmp eq i64 {accv}, 0"));
    forged_fail(f, ty, &eq, e.l)
}


/// The message a signature covers: the context prefix before the data,
/// copied together (nothing before it for a raw context).
fn joined_msg(f: &mut FnCtx, ctx: &Ex, dex: &Ex, line: i64) -> R<(String, String)> {
    let (cp, cl) = tag_context_prefix(f, ctx, line)?;
    let (_, dp, dl) = slice_arg(f, dex, line)?;
    let raw_total = f.ins(&format!("add i64 {cl}, {dl}"));
    // A sum past every address space stays the refused size, as in alloc_size.
    let total = super::ops::alloc_size(f, &raw_total, 1);
    let buf = f.ins(&format!("call ptr @gab_alloc_must(i64 {total})"));
    copy_to(f, &buf, "0", &cp, &cl);
    copy_to(f, &buf, &cl, &dp, &dl);
    Ok((buf, total))
}

fn key_sign(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    let ctx = arg_named(c, "context", 0).ok_or_else(|| notr("sign context", e.l))?;
    let dex = arg_named(c, "data", 1).ok_or_else(|| notr("sign data", e.l))?;
    let (mp, ml) = joined_msg(f, ctx, dex, e.l)?;
    ed25519::ensure(f.cx);
    let slot = result_array(f, ty, 64)?;
    f.emit(format!("call void @gab_ed25519_sign(ptr {kp}, ptr {mp}, i64 {ml}, ptr {slot})"));
    f.emit(format!("call void @gab_free(ptr {mp})"));
    Ok(Val::new(ty.clone(), slot))
}

fn key_public(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let kp = opaque_ptr(f, &rv, e.l)?;
    ed25519::ensure(f.cx);
    let slot = result_array(f, ty, 32)?;
    f.emit(format!("call void @gab_ed25519_public(ptr {kp}, ptr {slot})"));
    Ok(Val::new(ty.clone(), slot))
}

fn sig_verify(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let pubex = &c.a[0].1;
    let (_, pp, _) = slice_arg(f, pubex, e.l)?;
    let ctx = arg_named(c, "context", 1).ok_or_else(|| notr("verify context", e.l))?;
    let dex = arg_named(c, "data", 2).ok_or_else(|| notr("verify data", e.l))?;
    let sigex = arg_named(c, "signature", 3).ok_or_else(|| notr("verify signature", e.l))?;
    let (_, gp, _) = slice_arg(f, sigex, e.l)?;
    let (mp, ml) = joined_msg(f, ctx, dex, e.l)?;
    ed25519::ensure(f.cx);
    let ok = f.ins(&format!("call i32 @gab_ed25519_verify(ptr {pp}, ptr {mp}, i64 {ml}, ptr {gp})"));
    f.emit(format!("call void @gab_free(ptr {mp})"));
    let eq = f.ins(&format!("icmp eq i32 {ok}, 1"));
    forged_fail(f, ty, &eq, e.l)
}
