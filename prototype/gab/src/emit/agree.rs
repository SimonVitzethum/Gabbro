//! Session secrets derived from an agreement, and the agreement itself
//! (SYNTAX.md 13.3): derive, mac_key, export, directions, extract, sealer
//! and opener derivation, traffic keys, X25519 exchange and finish.
use super::call::bind_of;
use super::crypto::*;
use super::cx::*;
use super::expr::*;
use super::ops::recv_value;
use super::session::{alg_of, alloc_opener_buf, alloc_sealer_buf, label_used, make_tuple, mark_used, ok_of_used, session_alloc, side_name_of, side_of, tup_parts, Mode};
use super::sha256;
use super::types::*;
use super::val::*;
use super::x25519;
use crate::vc::prog::*;
use std::sync::Arc;

pub fn derive_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, mode: Mode) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let lex = arg_named(c, "label", 0).ok_or_else(|| notr("derive label", e.l))?;
    let (_, lp, ll) = slice_arg(f, lex, e.l)?;
    let (xp, xl) = if mode == Mode::MacKey {
        let z = temp_bytes(f, 1)?;
        (z, "0".to_string())
    } else {
        let cex = arg_named(c, "context", 1).ok_or_else(|| notr("derive context", e.l))?;
        let (_, p, n) = slice_arg(f, cex, e.l)?;
        (p, n)
    };
    let found = label_used(f, &bp, (&lp, &ll))?;
    let ok = ok_of_used(f, &found)?;
    mark_used(f, &bp, (&lp, &ll))?;
    let out = temp_bytes(f, 32)?;
    expand_label_to(f, &bp, "tls13 ", (&lp, &ll), (&xp, &xl), 32, &out)?;
    match mode {
        Mode::Derive => {
            let side = side_of(ty);
            let nv = session_alloc(f, &out, side, ty)?;
            let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
            let mut v = Val::new(ty.clone(), nv.v.clone());
            v.fail = Some((et, ev));
            v.fail_flag = Some(flag);
            Ok(v)
        }
        Mode::MacKey => {
            let kv = key_value(f, ty, &out)?;
            let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
            let mut v = Val::new(ty.clone(), kv.v.clone());
            v.fail = Some((et, ev));
            v.fail_flag = Some(flag);
            Ok(v)
        }
        Mode::Export => {
            let slot = result_array(f, ty, 32)?;
            copy_to(f, &slot, "0", &out, "32");
            let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
            let mut v = Val::new(ty.clone(), slot);
            v.fail = Some((et, ev));
            v.fail_flag = Some(flag);
            Ok(v)
        }
    }
}

pub fn directions_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let lex = arg_named(c, "label", 0).ok_or_else(|| notr("directions label", e.l))?;
    let (_, lp, ll) = slice_arg(f, lex, e.l)?;
    let cex = arg_named(c, "context", 1).ok_or_else(|| notr("directions context", e.l))?;
    let (_, xp, xl) = slice_arg(f, cex, e.l)?;
    let side = side_name_of(f, c, &rv.ty);
    let (mine_suf, theirs_suf): (&str, &str) = if side == "answered" { (" theirs", " mine") } else { (" mine", " theirs") };
    let found = label_used(f, &bp, (&lp, &ll))?;
    let ok = ok_of_used(f, &found)?;
    mark_used(f, &bp, (&lp, &ll))?;
    let parts = tup_parts(ty);
    let mine_out = temp_bytes(f, 32)?;
    let lab_mine = label_with_suffix(f, &lp, &ll, mine_suf)?;
    expand_label_to(f, &bp, "tls13 ", (&lab_mine.0, &lab_mine.1), (&xp, &xl), 32, &mine_out)?;
    let theirs_out = temp_bytes(f, 32)?;
    let lab_theirs = label_with_suffix(f, &lp, &ll, theirs_suf)?;
    expand_label_to(f, &bp, "tls13 ", (&lab_theirs.0, &lab_theirs.1), (&xp, &xl), 32, &theirs_out)?;
    let mv = session_alloc(f, &mine_out, 2, &parts[0].1)?;
    let tv = session_alloc(f, &theirs_out, 3, &parts[1].1)?;
    let slot = make_tuple(f, ty, &[(parts[0].1.clone(), mv.v.clone()), (parts[1].1.clone(), tv.v.clone())])?;
    let loaded = load_value(f, ty, &slot)?;
    let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
    let mut v = Val::new(ty.clone(), loaded);
    v.fail = Some((et, ev));
    v.fail_flag = Some(flag);
    Ok(v)
}

fn label_with_suffix(f: &mut FnCtx, lp: &str, ll: &str, suffix: &str) -> R<(String, String)> {
    let buf = temp_bytes(f, 4096)?;
    copy_to(f, &buf, "0", lp, ll);
    let sfx = temp_with(f, suffix.as_bytes())?;
    copy_to(f, &buf, ll, &sfx, &suffix.len().to_string());
    let total = f.ins(&format!("add i64 {ll}, {}", suffix.len()));
    Ok((buf, total))
}

pub fn traffic_directions(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let K::Id(tname) = &c.recv.as_ref().map(|r| &r.k).unwrap_or(&c.a[0].1.k) else {
        return Err(notr("traffic_keys receiver", e.l));
    };
    let here = f.cx.p.d(f.info.decl).m;
    let find = |m: Option<usize>| f.cx.p.decls_all().iter().position(|d| &*d.kind == "declare" && d.name.as_ref() == tname.as_ref() && m.map_or(true, |mm| d.m == mm));
    let Some(di) = find(Some(here)).or_else(|| find(None)) else {
        return Err(notr("traffic_keys receiver", e.l));
    };
    let text = f.cx.p.d(di).uses.first().cloned().unwrap_or_default();
    let grab = |key: &str| -> Option<String> {
        let pat = format!(r#"{key}:\s*"([^"]*)""#);
        crate::base::rx::rx(&pat).cap(&text).map(|cap| cap.g(1).to_string())
    };
    let began = grab("began").ok_or_else(|| notr("traffic_keys began", e.l))?;
    let answered = grab("answered").ok_or_else(|| notr("traffic_keys answered", e.l))?;
    let prefix = grab("prefix").unwrap_or_else(|| "tls13 ".to_string());
    let sex = arg_named(c, "s", 0).ok_or_else(|| notr("traffic s", e.l))?;
    let sv = value(f, sex)?;
    let bp = opaque_ptr(f, &sv, e.l)?;
    let cex = arg_named(c, "context", 1).ok_or_else(|| notr("traffic context", e.l))?;
    let (_, xp, xl) = slice_arg(f, cex, e.l)?;
    let side = side_name_of(f, c, &sv.ty);
    let (mine_label, theirs_label) = if side == "answered" { (answered.clone(), began.clone()) } else { (began.clone(), answered.clone()) };
    let lt1 = temp_with(f, mine_label.as_bytes())?;
    let lt2 = temp_with(f, theirs_label.as_bytes())?;
    let f1 = label_used(f, &bp, (&lt1, &mine_label.len().to_string()))?;
    let ok1 = ok_of_used(f, &f1)?;
    mark_used(f, &bp, (&lt1, &mine_label.len().to_string()))?;
    let f2 = label_used(f, &bp, (&lt2, &theirs_label.len().to_string()))?;
    let ok2 = ok_of_used(f, &f2)?;
    mark_used(f, &bp, (&lt2, &theirs_label.len().to_string()))?;
    let ok = f.ins(&format!("and i1 {ok1}, {ok2}"));
    let parts = tup_parts(ty);
    let mine_out = temp_bytes(f, 32)?;
    expand_label_to(f, &bp, &prefix, (&lt1, &mine_label.len().to_string()), (&xp, &xl), 32, &mine_out)?;
    let theirs_out = temp_bytes(f, 32)?;
    expand_label_to(f, &bp, &prefix, (&lt2, &theirs_label.len().to_string()), (&xp, &xl), 32, &theirs_out)?;
    let mv = session_alloc(f, &mine_out, 2, &parts[0].1)?;
    let tv = session_alloc(f, &theirs_out, 3, &parts[1].1)?;
    let slot = make_tuple(f, ty, &[(parts[0].1.clone(), mv.v.clone()), (parts[1].1.clone(), tv.v.clone())])?;
    let loaded = load_value(f, ty, &slot)?;
    let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
    let mut v = Val::new(ty.clone(), loaded);
    v.fail = Some((et, ev));
    v.fail_flag = Some(flag);
    Ok(v)
}

pub fn extract_secret(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let iex = arg_named(c, "input", 0).ok_or_else(|| notr("extract input", e.l))?;
    let (_, ip, il) = slice_arg(f, iex, e.l)?;
    let empty = temp_bytes(f, 1)?;
    let secret = hmac_to(f, &bp, "32", (&ip, &il), (&empty, "0"))?;
    let side = side_of(ty);
    session_alloc(f, &secret, side, ty)
}

pub fn secret_sealer(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty, sealing: bool) -> R<Val> {
    let alg = alg_of(f, c, e.l)?;
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let klabel = temp_with(f, b"key")?;
    let ilabel = temp_with(f, b"iv")?;
    let empty = temp_bytes(f, 1)?;
    let f1 = label_used(f, &bp, (&klabel, "3"))?;
    let ok1 = ok_of_used(f, &f1)?;
    mark_used(f, &bp, (&klabel, "3"))?;
    let f2 = label_used(f, &bp, (&ilabel, "2"))?;
    let ok2 = ok_of_used(f, &f2)?;
    mark_used(f, &bp, (&ilabel, "2"))?;
    let ok = f.ins(&format!("and i1 {ok1}, {ok2}"));
    let keyout = temp_bytes(f, 32)?;
    expand_label_to(f, &bp, "tls13 ", (&klabel, "3"), (&empty, "0"), alg.keylen, &keyout)?;
    let ivout = temp_bytes(f, alg.noncelen.max(1))?;
    expand_label_to(f, &bp, "tls13 ", (&ilabel, "2"), (&empty, "0"), alg.noncelen, &ivout)?;
    let parts = tup_parts(ty);
    let (first_ty, start_ty) = (parts[0].1.clone(), parts[1].1.clone());
    let fv = if sealing {
        let buf = alloc_sealer_buf(f, &alg, &keyout, &ivout)?;
        wrap_ptr(f, &first_ty, &buf)?
    } else {
        let buf = alloc_opener_buf(f, &alg, &keyout)?;
        wrap_ptr(f, &first_ty, &buf)?
    };
    let slot = make_tuple(f, ty, &[(first_ty.clone(), fv.v.clone()), (start_ty.clone(), ivout.clone())])?;
    let loaded = load_value(f, ty, &slot)?;
    let (et, ev, flag) = fail_attach(f, &ok, "Used", e.l)?;
    let mut v = Val::new(ty.clone(), loaded);
    v.fail = Some((et, ev));
    v.fail_flag = Some(flag);
    Ok(v)
}

fn salt_key(f: &mut FnCtx, sp: &str, sn: &str) -> R<String> {
    sha256::ensure_base(f.cx);
    let key = temp_bytes(f, 64)?;
    let over = f.ins(&format!("icmp ugt i64 {sn}, 64"));
    let hb = f.new_bb("skhash");
    let db = f.new_bb("skdone");
    f.cbr(&over, &hb, &db);
    f.start_bb(&hb);
    let kh = temp_bytes(f, 32)?;
    f.emit(format!("call void @gab_sha256(ptr {sp}, i64 {sn}, ptr {kh})"));
    copy_to(f, &key, "0", &kh, "32");
    f.br(&db);
    f.start_bb(&db);
    let le = f.ins(&format!("icmp ule i64 {sn}, 64"));
    let take = f.ins(&format!("select i1 {le}, i64 {sn}, i64 0"));
    copy_to(f, &key, "0", sp, &take);
    Ok(key)
}

fn agreed_secret(f: &mut FnCtx, sp: &str, sn: &str, before: (&str, &str), common: &str, behind: (&str, &str)) -> R<String> {
    sha256::ensure_hmac3(f.cx);
    let key = salt_key(f, sp, sn)?;
    let out = temp_bytes(f, 32)?;
    f.emit(format!("call void @gab_hmac_sha256_3(ptr {key}, i64 64, ptr {}, i64 {}, ptr {common}, i64 32, ptr {}, i64 {}, ptr {out})", before.0, before.1, behind.0, behind.1));
    Ok(out)
}

pub fn exchange_begin(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    let _ = (e, c);
    x25519::ensure(f.cx);
    let scalar = temp_bytes(f, 32)?;
    f.emit(format!("call i64 @gab_random(ptr {scalar}, i64 32)"));
    let base = temp_with(f, &[9u8][..].iter().chain(std::iter::repeat(&0u8).take(31)).cloned().collect::<Vec<u8>>())?;
    let public = temp_bytes(f, 32)?;
    f.emit(format!("call i32 @gab_x25519(ptr {scalar}, ptr {base}, ptr {public})"));
    let parts = tup_parts(ty);
    let kv = key_value(f, &parts[0].1, &scalar)?;
    let slot = make_tuple(f, ty, &[(parts[0].1.clone(), kv.v.clone()), (parts[1].1.clone(), public.clone())])?;
    Ok(Val::new(ty.clone(), slot))
}

pub fn exchange_answer(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    x25519::ensure(f.cx);
    let tex = arg_named(c, "theirs", 0).ok_or_else(|| notr("exchange theirs", e.l))?;
    let sex = arg_named(c, "salt", 1).ok_or_else(|| notr("exchange salt", e.l))?;
    let bex = arg_named(c, "before", 2).ok_or_else(|| notr("exchange before", e.l))?;
    let aex = arg_named(c, "behind", 3).ok_or_else(|| notr("exchange behind", e.l))?;
    let (_, tp, _) = slice_arg(f, tex, e.l)?;
    let (_, sp, sn) = slice_arg(f, sex, e.l)?;
    let (_, bp2, bl) = slice_arg(f, bex, e.l)?;
    let (_, ap2, al) = slice_arg(f, aex, e.l)?;
    let scalar = temp_bytes(f, 32)?;
    f.emit(format!("call i64 @gab_random(ptr {scalar}, i64 32)"));
    let common = temp_bytes(f, 32)?;
    let ok = f.ins(&format!("call i32 @gab_x25519(ptr {scalar}, ptr {tp}, ptr {common})"));
    let eq = f.ins(&format!("icmp ne i32 {ok}, 0"));
    let base = temp_with(f, &[9u8][..].iter().chain(std::iter::repeat(&0u8).take(31)).cloned().collect::<Vec<u8>>())?;
    let public = temp_bytes(f, 32)?;
    f.emit(format!("call i32 @gab_x25519(ptr {scalar}, ptr {base}, ptr {public})"));
    let secret = agreed_secret(f, &sp, &sn, (&bp2, &bl), &common, (&ap2, &al))?;
    let parts = tup_parts(ty);
    let sv = session_alloc(f, &secret, 1, &parts[0].1)?;
    let slot = make_tuple(f, ty, &[(parts[0].1.clone(), sv.v.clone()), (parts[1].1.clone(), public.clone())])?;
    let loaded = load_value(f, ty, &slot)?;
    let (et, ev, flag) = fail_attach(f, &eq, "Forged", e.l)?;
    let mut v = Val::new(ty.clone(), loaded);
    v.fail = Some((et, ev));
    v.fail_flag = Some(flag);
    Ok(v)
}

pub fn finish_op(f: &mut FnCtx, e: &Ex, c: &Call, ty: &Ty) -> R<Val> {
    x25519::ensure(f.cx);
    let rv = recv_value(f, c, e.l)?;
    let bp = opaque_ptr(f, &rv, e.l)?;
    let tex = arg_named(c, "theirs", 0).ok_or_else(|| notr("finish theirs", e.l))?;
    let sex = arg_named(c, "salt", 1).ok_or_else(|| notr("finish salt", e.l))?;
    let bex = arg_named(c, "before", 2).ok_or_else(|| notr("finish before", e.l))?;
    let aex = arg_named(c, "behind", 3).ok_or_else(|| notr("finish behind", e.l))?;
    let (_, tp, _) = slice_arg(f, tex, e.l)?;
    let (_, sp, sn) = slice_arg(f, sex, e.l)?;
    let (_, bp2, bl) = slice_arg(f, bex, e.l)?;
    let (_, ap2, al) = slice_arg(f, aex, e.l)?;
    let common = temp_bytes(f, 32)?;
    let ok = f.ins(&format!("call i32 @gab_x25519(ptr {bp}, ptr {tp}, ptr {common})"));
    f.emit(format!("call void @gab_free(ptr {bp})"));
    let eq = f.ins(&format!("icmp ne i32 {ok}, 0"));
    let secret = agreed_secret(f, &sp, &sn, (&bp2, &bl), &common, (&ap2, &al))?;
    let sv = session_alloc(f, &secret, 0, ty)?;
    let (et, ev, flag) = fail_attach(f, &eq, "Forged", e.l)?;
    let mut v = Val::new(ty.clone(), sv.v.clone());
    v.fail = Some((et, ev));
    v.fail_flag = Some(flag);
    Ok(v)
}
