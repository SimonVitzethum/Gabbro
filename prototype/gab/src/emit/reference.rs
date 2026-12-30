//! An independent reference interpreter for kernels, written from chapter 19 of
//! SYNTAX.md only. It shares nothing with the emit lowering (`ops.rs`/`val.rs`):
//! the typed program is compiled here to this module's own instruction sequences
//! and run group by group, lane by lane, pausing every lane at the next barrier
//! or collective, whose result is then computed from its definition over the
//! present lanes (pairwise trees "in pairs, in the order of the lanes", scans
//! as prefix sums, rank as lanes before with the same bucket, and so on). The
//! only shared inputs are the typed program itself, type sizes and field layout
//! (`emit::types`, layout only) and the seeded case bytes.
//!
//! What it does not cover returns `Err` ("no reference") and the kernel counts
//! as untested, never as equal: locks/`with`, dynamic dispatch, operations
//! on types wider than 128 bits, `defer else`, and any form this file has
//! not met yet — each is named in the error. Matches with bindings and
//! closures (with captures) are covered; a bare combining function is
//! resolved by name.
use super::case::{KernelCase, ParamShape};
use super::cx::{ty_of, FnInfo};
use super::types::*;
use crate::vc::prog::*;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone)]
enum Val {
    I(i128),
    F(f64),
    Buf(usize, usize),
    Slice { buf: usize, off: usize, len: usize, elem: Ty },
    View { buf: usize, off: usize, extents: Vec<u64>, strides: Vec<u64>, elem: Ty },
    Offsets { buf: usize, blocks: u64 },
    Appender { buf: usize, cap: u64 },
    Rank { count: i128, bucket: i128 },
    Func { decl: usize },
    Closure { decl: usize, key: String, env: Vec<(String, Val)> },
    Lane { nums: Arc<LaneNums>, which: u8 },

}

#[derive(Clone)]
struct LaneNums {
    index: i128,
    row: i128,
    column: i128,
    plane: i128,
    group_index: i128,
    group_lane: i128,
    group_first: i128,
    group_present: i128,
    group_size: i128,
    group_row: i128,
    group_column: i128,
    group_plane: i128,
    plane_groups: i128,
    sub_index: i128,
    sub_lane: i128,
    sub_first: i128,
    sub_present: i128,
    sub_size: i128,
}

#[derive(Clone, Debug, PartialEq)]
enum CollectKind {
    Barrier,
    Reduce(String),
    Fold(usize),
    Scan(String, bool),
    GridScan(String, bool),
    Broadcast,
    Shuffle,
    Rotate,
    RankBy,
    Ballot,
    Same,
    AddApprox,
}

#[derive(Clone)]
enum Instr {
    Const(Val),
    LoadLocal(String),
    StoreLocal(String),
    LoadHidden(String),
    StoreHidden(String),
    MarkScope,
    PopScope,
    Pop,
    PushDefer(Arc<Vec<Instr>>),
    BinOp(String, Ty),
    CmpOp(String, Ty),
    UnOp(String, Ty),
    Convert(Ty),
    Select,
    LoadElem(Ty),
    StoreElem(Ty),
    LoadField(usize, Ty),
    StoreField(usize, Ty),
    LaneField(String, Ty),
    RankField(bool),
    LenOf(Ty),
    ExtentAt(usize),
    ExtentAtDyn,
    MakeRecord(usize),
    MakeClosure(usize, String, Vec<String>),
    CallClosure(usize),
    MakeArray(Ty, usize),
    SlicePart(Ty),
    ViewPart(usize),
    ViewFlat(usize),
    JumpIfFalse(usize),
    JumpIfTrue(usize),
    Jump(usize),
    JumpIfFail(usize),
    FailPropagate,
    CallHelper(usize, Vec<String>, String, Vec<(String, i128)>),
    ReturnVal,
    ReturnUnit,
    EndFrame,
    Collect(CollectKind, Ty, bool),
    Barrier(bool),
    GroupMemory(Ty, u64, usize),
    CopyStart,
    CopyWait,
    AtomicLoad(Ty),
    AtomicStore(Ty),
    AtomicAdd(Ty),
    AppenderReserve(bool),
    SlicePlace,
    MatrixSize(&'static str),
    MatrixLoadOr(Ty, u64, u64),
    MatrixMultiplyAdd(Ty, Ty, Ty, u64, u64, u64),
    MatrixStore(Ty, u64, u64),
    MatrixRound(Ty, Ty, u64, u64),
    FailExit,
    NoRef(String),
}

fn deref_ty_pub(t: &Ty) -> Ty {
    let mut x = plain(t);
    while let Tk::R(_, y) = &*x {
        x = plain(y);
    }
    x
}

fn slice_elem_ty(t: &Ty) -> Ty {
    match &*plain(&deref_ty_pub(t)) {
        Tk::S(x) => x.clone(),
        Tk::A(_, x) => x.clone(),
        _ => Arc::new(Tk::Any),
    }
}

fn tname(t: &Ty) -> String {
    ntype(&plain(t)).to_string()
}

fn width_of(p: &Prog, t: &Ty) -> Option<u32> {
    let pt = plain(t);
    let n = ntype(&pt).to_string();
    if n == "bool" {
        return Some(1);
    }
    if is_float(&n) {
        return Some(match n.as_str() {
            "f16" | "bf16" | "f8" => 16,
            "f32" => 32,
            _ => 64,
        });
    }
    if n == "usize" || n == "isize" || n == "int" {
        return Some(64);
    }
    if is_int(&n) {
        return Some(width(&n) as u32);
    }
    if let Some(di) = tdecl(&pt) {
        if let Some(at) = &p.d(di).ty {
            return width_of(p, &at);
        }
    }
    None
}

fn signed_of(t: &Ty) -> bool {
    let n = tname(t);
    n.starts_with('i') || n == "isize"
}

fn mask_width(v: i128, w: u32, signed: bool) -> i128 {
    if w >= 128 {
        return v;
    }
    if w == 0 {
        return 0;
    }
    let m: u128 = (1u128 << w) - 1;
    let u = (v as u128) & m;
    if signed && (u >> (w - 1)) & 1 == 1 {
        u as i128 - (1i128 << w)
    } else {
        u as i128
    }
}

fn unwrap_ty(t: &Ty) -> Ty {
    let mut cur = plain(t);
    loop {
        let n = ntype(&cur).to_string();
        if n == "atomic" {
            if let Some(i) = atomic_inner(&cur) {
                cur = plain(&i);
                continue;
            }
        }
        if matches!(n.as_str(), "secret" | "le" | "be" | "inverted" | "smooth" | "flat" | "exposed" | "register" | "flushed" | "cleared") && !targs(&cur).is_empty() {
            cur = plain(&targs(&cur)[0]);
            continue;
        }
        return cur;
    }
}

fn elem_size(p: &Prog, t: &Ty) -> Option<usize> {
    size_align(p, &unwrap_ty(t), 0).map(|x| x.0 as usize)
}

fn field_layout(p: &Prog, t: &Ty) -> Option<Vec<(String, Ty, usize)>> {
    let fields = field_types(p, t)?;
    let mut out = vec![];
    let mut off = 0usize;
    for (n, ft) in fields {
        let (sz, al) = size_align(p, &plain(&ft), 0)?;
        let al = (al.max(1)) as usize;
        off = off.div_ceil(al) * al;
        out.push((n, ft, off));
        off += sz as usize;
    }
    Some(out)
}

/// The layout of one union case in the reference's own buffers: the tag (an
/// i32 at 0) and the payload parts behind it, each at its aligned offset.
fn union_case_layout(p: &Prog, ty: &Ty, case_idx: usize) -> Option<(Vec<(usize, Ty)>, usize)> {
    let cases = case_types(p, &deref_ty_pub(&plain(ty)))?;
    let parts = &cases.get(case_idx)?.1;
    let mut maxal = 1usize;
    for (_, ft) in parts {
        maxal = maxal.max(size_align(p, &plain(ft), 0).map(|x| x.1 as usize).unwrap_or(1));
    }
    // A nullable optional of a held value has no tag: its payload is the
    // value itself at offset 0, and the buffer is the value's own size.
    let nullable = nullable_optional(ty);
    let base = if nullable { 0 } else { 4usize.div_ceil(maxal) * maxal };
    let mut off = base;
    let mut out = vec![];
    for (_, ft) in parts {
        let (sz, al) = size_align(p, &plain(ft), 0)?;
        let al = (al as usize).max(1);
        off = off.div_ceil(al) * al;
        out.push((off, ft.clone()));
        off += sz as usize;
    }
    if nullable {
        let total = size_align(p, &plain(ty), 0).map(|x| x.0 as usize).unwrap_or(off).max(off);
        return Some((out, total));
    }
    Some((out, off.max(4)))
}

fn const_bindings(p: &Prog, c: &Call) -> Vec<(String, i128)> {
    let mut out = vec![];
    for (k, v) in &c.b {
        let pt = plain(v);
        if let Tk::C(s) = &*pt {
            if let Ok(n) = s.parse::<i128>() {
                out.push((k.to_string(), n));
            } else if let Some(n) = const_of(p, s) {
                out.push((k.to_string(), n));
            }
        }
    }
    out
}

fn bind_key(c: &Call) -> String {
    let mut parts: Vec<String> = c.b.iter().map(|(k, v)| format!("{k}={}", show(v))).collect();
    parts.sort();
    parts.join(",")
}

/// The rounding mode named among a call's arguments, `.nearest` where none stands.
fn float_mode_of(c: &Call) -> String {
    for (_, ae) in c.a.iter() {
        let n = match &ae.k {
            K::Dot(n) | K::Id(n) => Some(n.to_string()),
            _ => None,
        };
        if let Some(n) = n {
            if matches!(n.as_str(), "nearest" | "up" | "down" | "toward_zero" | "zero") {
                return if n == "zero" { "toward_zero".into() } else { n };
            }
        }
    }
    "nearest".to_string()
}

fn bind_of(c: &Call) -> HashMap<String, Ty> {
    c.b.iter().map(|(k, v)| (k.to_string(), v.clone())).collect()
}

fn kind_name(k: &K) -> &'static str {
    match k {
        K::Lit(..) => "Lit",
        K::Id(_) => "Id",
        K::Dot(_) => "Dot",
        K::Uninit => "Uninit",
        K::Arr(_) => "Arr",
        K::Rep(..) => "Rep",
        K::Un(..) => "Un",
        K::As(..) => "As",
        K::Bin(..) => "Bin",
        K::Rng(..) => "Rng",
        K::Gen(..) => "Gen",
        K::Fld(..) => "Fld",
        K::Idx(..) => "Idx",
        K::Idxn(..) => "Idxn",
        K::Quant(..) => "Quant",
        K::Sum(..) => "Sum",
        K::Orelse(..) => "Orelse",
        K::Try(_) => "Try",
        K::Lend(..) => "Lend",
        K::Call(_) => "Call",
    }
}

struct Compiler<'a> {
    p: &'a Prog,
    counter: usize,
    loops: Vec<LoopCtxC>,
    /// The declaration whose body is being lowered (for closure resolution).
    decl: usize,
}

struct LoopCtxC {
    breaks: Vec<usize>,
    continues: Vec<usize>,
    label: Option<String>,
}

type CResult<T> = Result<T, String>;
const I64TY: fn() -> Ty = || Arc::new(Tk::N("i64".into(), vec![], None, None));

impl<'a> Compiler<'a> {
    fn fresh(&mut self, tag: &str) -> String {
        self.counter += 1;
        format!("${tag}{}", self.counter)
    }

    fn expr(&mut self, out: &mut Vec<Instr>, e: &Ex) -> CResult<()> {
        match &e.k {
            K::Lit(kind, s, _) => {
                let ty = ty_of(&e.ty);
                let n = tname(&ty);
                if n == "bool" || &**kind == "bool" || &**kind == "true" || &**kind == "false" {
                    out.push(Instr::Const(Val::I(if &**s == "true" { 1 } else { 0 })));
                } else if is_agg(&plain(&ty)) || n == "tile" {
                    // A tile or aggregate literal (`let mut total: tile = 0.0`): a zeroed buffer.
                    let sz = size_align(self.p, &plain(&ty), 0).map(|x| x.0 as usize).unwrap_or(8);
                    out.push(Instr::MakeRecord(sz));
                } else if is_float(&n) {
                    let v: f64 = s.parse().unwrap_or(0.0);
                    out.push(Instr::Const(Val::F(if n == "f32" { v as f32 as f64 } else { v })));
                } else if &**kind == "CHAR" {
                    out.push(Instr::Const(Val::I(s.parse().unwrap_or(0))));
                } else if &**kind == "STRING" {
                    out.push(Instr::NoRef("string literal in kernel".to_string()));
                } else {
                    out.push(Instr::Const(Val::I(s.replace('_', "").parse().unwrap_or(0))));
                }
                Ok(())
            }
            K::Id(name) => {
                out.push(Instr::LoadLocal(name.to_string()));
                Ok(())
            }
            K::Uninit => {
                let ty = plain(&ty_of(&e.ty));
                let g = tdecl(&ty);
                let tname = match &*ty {
                    Tk::N(n, ..) => n.to_string(),
                    Tk::C(s) | Tk::X(_, s) | Tk::G(s) => s.to_string(),
                    _ => String::new(),
                };
                let _ = tname;
                let entry = self.p.fnvalues_all().iter().find(|x| g == Some(x.0)).map(|x| x.1)
                    .or_else(|| {
                        // A named function type (`type Step = fn(..)`): its
                        // literal instances are fn declarations of the same
                        // name in the same module.
                        let (nm, md) = match g {
                            Some(gi) => (self.p.d(gi).name.to_string(), self.p.d(gi).m),
                            None => (String::new(), usize::MAX),
                        };
                        if !nm.is_empty() {
                            let mut hits = self
                                .p
                                .fnvalues_all()
                                .iter()
                                .filter(|x| &*self.p.d(x.0).name == nm.as_str() && self.p.d(x.0).m == md);
                            if let (Some(x), None) = (hits.next(), hits.next()) {
                                return Some(x.1);
                            }
                        }
                        None
                    })
                    .or_else(|| {
                        // The literal's type here is the bare `function`: its
                        // fnvalues row is the one at this line in this module,
                        // when unique.
                        let md = self.p.d(self.decl).m;
                        let mut hits = self.p.fnvalues_all().iter().filter(|x| x.3 == e.l && x.4 == md);
                        match (hits.next(), hits.next()) {
                            (Some(x), None) => Some(x.1),
                            _ => None,
                        }
                    });
                match entry {
                    Some(entry) => {
                        let decl = self.p.d(entry).clone_decl();
                        let Some(body) = decl.body.clone() else {
                            out.push(Instr::NoRef("closure body".to_string()));
                            return Ok(());
                        };
                        let params: Vec<String> = self.p.d(entry).sig.as_ref().map(|s| s.0.iter().map(|x| x.0.to_string()).collect()).unwrap_or_default();
                        // Captures ride the closure declaration's signature
                        // after its explicit parameters (vc appends them):
                        // capture every signature name that resolves locally
                        // at creation; the rest are supplied at the call.
                        let _ = &body;
                        out.push(Instr::MakeClosure(entry, show(&ty), params));
                        Ok(())
                    }
                    None => {
                        out.push(Instr::NoRef("uninit value".to_string()));
                        Ok(())
                    }
                }
            }
            K::Un(op, a) => {
                if op.starts_with('&') {
                    self.expr(out, a)?;
                } else if &**op == "*" {
                    self.place(out, a)?;
                    out.push(Instr::Const(Val::I(0)));
                    out.push(Instr::LoadElem(ty_of(&e.ty)));
                } else {
                    self.expr(out, a)?;
                    out.push(Instr::UnOp(op.to_string(), ty_of(&e.ty)));
                }
                Ok(())
            }
            K::As(a, _) => {
                self.expr(out, a)?;
                out.push(Instr::Convert(ty_of(&e.ty)));
                Ok(())
            }
            K::Gen(a, _) => self.expr(out, a),
            K::Try(a) => {
                self.expr(out, a)?;
                out.push(Instr::FailPropagate);
                Ok(())
            }
            K::Bin(op, a, b) => self.binary(out, op, a, b, e),
            K::Fld(a, name) => self.field(out, a, name, e),
            K::Idx(a, x) => match &x.k {
                K::Rng(range_op, lo, hi) => {
                    self.expr(out, a)?;
                    self.expr(out, lo)?;
                    self.expr(out, hi)?;
                    out.push(Instr::Const(Val::I(if &**range_op == "..<" { 0 } else { 1 })));
                    let elem_ty = slice_elem_ty(&ty_of(&a.ty));
                    out.push(Instr::SlicePart(elem_ty));
                    Ok(())
                }
                _ => {
                    // `.extents[i]` on a view, by constant index where possible.
                    if let K::Fld(_, fname) = &a.k {
                        if &**fname == "extents" {
                            if let K::Lit(_, s, _) = &x.k {
                                let i: usize = s.replace('_', "").parse().unwrap_or(0);
                                self.expr(out, a)?;
                                out.push(Instr::ExtentAt(i));
                                return Ok(());
                            }
                            self.expr(out, a)?;
                            self.expr(out, x)?;
                            out.push(Instr::ExtentAtDyn);
                            return Ok(());
                        }
                    }
                    self.place(out, a)?;
                    self.expr(out, x)?;
                    out.push(Instr::LoadElem(ty_of(&e.ty)));
                    Ok(())
                }
            },
            K::Idxn(a, idxs) => {
                let all_ranges = idxs.iter().all(|x| matches!(&x.k, K::Rng(..)));
                // A tile element `t[i, j]`: flat index i*cols + j over the
                // tile buffer, then the ordinary element load.
                if !all_ranges && idxs.len() == 2 && tname(&deref_ty_pub(&plain(&ty_of(&a.ty)))) == "tile" {
                    let cols = tile_dims(self.p, &plain(&ty_of(&a.ty))).1;
                    self.expr(out, a)?;
                    self.expr(out, &idxs[0])?;
                    out.push(Instr::Const(Val::I(cols as i128)));
                    out.push(Instr::BinOp("*".to_string(), I64TY()));
                    self.expr(out, &idxs[1])?;
                    out.push(Instr::BinOp("+".to_string(), I64TY()));
                    out.push(Instr::LoadElem(ty_of(&e.ty)));
                    return Ok(());
                }
                self.expr(out, a)?;
                for ix in idxs {
                    if let K::Rng(_, lo, hi) = &ix.k {
                        self.expr(out, lo)?;
                        if all_ranges {
                            self.expr(out, hi)?;
                        }
                    } else {
                        self.expr(out, ix)?;
                    }
                }
                if all_ranges {
                    out.push(Instr::ViewPart(idxs.len()));
                } else {
                    out.push(Instr::ViewFlat(idxs.len()));
                    out.push(Instr::LoadElem(ty_of(&e.ty)));
                }
                Ok(())
            }
            K::Arr(elems) => {
                let ty = ty_of(&e.ty);
                let et = match &*plain(&ty) {
                    Tk::A(_, x) => x.clone(),
                    _ => Arc::new(Tk::Any),
                };
                for el in elems {
                    self.expr(out, el)?;
                }
                out.push(Instr::MakeArray(et, elems.len()));
                Ok(())
            }
            K::Rep(a, cnt) => {
                let ty = ty_of(&e.ty);
                let et = match &*plain(&ty) {
                    Tk::A(_, x) => x.clone(),
                    _ => ty.clone(),
                };
                let mut seen = vec![];
                let n = const_int(self.p, cnt, &mut seen).unwrap_or(0) as usize;
                self.expr(out, a)?;
                let h = self.fresh("rep");
                out.push(Instr::StoreHidden(h.clone()));
                for _ in 0..n {
                    out.push(Instr::LoadHidden(h.clone()));
                }
                out.push(Instr::MakeArray(et, n));
                Ok(())
            }
            K::Lend(a, _, _) => self.expr(out, a),
            K::Call(c) => self.call(out, c, e),
            K::Dot(name) => {
                let ty = ty_of(&e.ty);
                if case_types(self.p, &deref_ty_pub(&plain(&ty))).map_or(false, |cs| cs.iter().any(|(n, _)| n == &**name)) {
                    self.union_ctor(out, name, &Vec::new(), &ty)
                } else {
                    out.push(Instr::NoRef(format!("dot case .{name}")));
                    Ok(())
                }
            }
            K::Orelse(a, b) => {
                self.expr(out, a)?;
                self.expr(out, b)?;
                out.push(Instr::Pop);
                Ok(())
            }
            _ => {
                out.push(Instr::NoRef(format!("expression form {}", kind_name(&e.k))));
                Ok(())
            }
        }
    }

    fn binary(&mut self, out: &mut Vec<Instr>, op: &str, a: &Ex, b: &Ex, e: &Ex) -> CResult<()> {
        let ty = ty_of(&e.ty);
        match op {
            "&&" | "||" => {
                let h = self.fresh("b");
                self.expr(out, a)?;
                out.push(Instr::StoreHidden(h.clone()));
                out.push(Instr::LoadHidden(h.clone()));
                let j = out.len();
                out.push(if op == "&&" { Instr::JumpIfFalse(0) } else { Instr::JumpIfTrue(0) });
                self.expr(out, b)?;
                let jend = out.len();
                out.push(Instr::Jump(0));
                let short = out.len();
                out.push(Instr::Const(Val::I(if op == "&&" { 0 } else { 1 })));
                out[j] = if op == "&&" { Instr::JumpIfFalse(short) } else { Instr::JumpIfTrue(short) };
                let end = out.len();
                out[jend] = Instr::Jump(end);
                Ok(())
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                self.expr(out, a)?;
                self.expr(out, b)?;
                out.push(Instr::CmpOp(op.to_string(), ty_of(&a.ty)));
                let _ = ty;
                Ok(())
            }
            _ => {
                self.expr(out, a)?;
                self.expr(out, b)?;
                out.push(Instr::BinOp(op.to_string(), ty_of(&a.ty)));
                Ok(())
            }
        }
    }

    fn field(&mut self, out: &mut Vec<Instr>, a: &Ex, name: &str, e: &Ex) -> CResult<()> {
        let aty = ty_of(&a.ty);
        let bt = tname(&deref_ty_pub(&plain(&aty)));
        if matches!(bt.as_str(), "lane_id" | "group_id" | "grid_id" | "subgroup_id") {
            self.expr(out, a)?;
            out.push(Instr::LaneField(name.to_string(), ty_of(&e.ty)));
            return Ok(());
        }
        if bt == "rank" {
            self.expr(out, a)?;
            out.push(Instr::RankField(name == "bucket"));
            return Ok(());
        }
        if name == "extents" && bt == "view" {
            // The view handle itself; ExtentAt/ExtentAtDyn read it back where used.
            self.expr(out, a)?;
            return Ok(());
        }
        if name == "len" || name == "count" {
            let has_field = field_types(self.p, &deref_ty_pub(&plain(&aty))).map_or(false, |fs| fs.iter().any(|x| x.0 == name));
            if !has_field {
                // Array lengths are compile-time here.
                let at = plain(&aty);
                let inner = match &*at {
                    Tk::R(_, x) => plain(x),
                    _ => at.clone(),
                };
                if let Tk::A(ns, _) = &*inner {
                    if let Some(n) = array_len(self.p, ns) {
                        out.push(Instr::Const(Val::I(n as i128)));
                        return Ok(());
                    }
                }
                self.expr(out, a)?;
                out.push(Instr::LenOf(ty_of(&e.ty)));
                return Ok(());
            }
        }
        // Record field load through the buffer.
        self.expr(out, a)?;
        let layout = field_layout(self.p, &deref_ty_pub(&plain(&aty))).ok_or_else(|| format!("record layout for {bt}"))?;
        let (_, fty, off) = layout.iter().find(|(n, _, _)| n.as_str() == name).ok_or_else(|| format!("field {name}"))?;
        out.push(Instr::LoadField(*off, fty.clone()));
        Ok(())
    }

    fn place(&mut self, out: &mut Vec<Instr>, e: &Ex) -> CResult<()> {
        match &e.k {
            K::Id(name) => {
                out.push(Instr::LoadLocal(name.to_string()));
                // A scalar local place is its value plus a dummy zero index for
                // LoadElem/StoreElem uniformity is wrong for scalars; callers that
                // store through an Id handle scalars in stmt() directly.
                Ok(())
            }
            K::Idx(a, x) => match &x.k {
                K::Rng(_, _, _) => self.expr(out, e),
                _ => {
                    self.place(out, a)?;
                    self.expr(out, x)?;
                    Ok(())
                }
            },
            K::Idxn(a, idxs) => {
                if !idxs.iter().all(|x| matches!(&x.k, K::Rng(..))) && idxs.len() == 2 && tname(&deref_ty_pub(&plain(&ty_of(&a.ty)))) == "tile" {
                    let cols = tile_dims(self.p, &plain(&ty_of(&a.ty))).1;
                    self.expr(out, a)?;
                    self.expr(out, &idxs[0])?;
                    out.push(Instr::Const(Val::I(cols as i128)));
                    out.push(Instr::BinOp("*".to_string(), I64TY()));
                    self.expr(out, &idxs[1])?;
                    out.push(Instr::BinOp("+".to_string(), I64TY()));
                    return Ok(());
                }
                self.expr(out, a)?;
                for ix in idxs {
                    self.expr(out, ix)?;
                }
                if idxs.iter().all(|x| matches!(&x.k, K::Rng(..))) {
                    out.push(Instr::NoRef("view part as place".to_string()));
                } else {
                    out.push(Instr::ViewFlat(idxs.len()));
                }
                Ok(())
            }
            K::Fld(a, name) => {
                let aty = ty_of(&a.ty);
                if &**name == "len" || &**name == "count" {
                    self.expr(out, e)?;
                    return Ok(());
                }
                self.expr(out, a)?;
                Ok(())
            }
            K::Un(op, a) if &**op == "*" => {
                self.expr(out, a)?;
                out.push(Instr::Const(Val::I(0)));
                Ok(())
            }
            K::Lend(a, _, _) => self.place(out, a),
            K::Gen(a, _) | K::As(a, _) => self.place(out, a),
            _ => self.expr(out, e),
        }
    }

    /// A union constructor `.case(args)`: a fresh buffer with the case's tag
    /// code (its place among the cases) and its payload parts at their offsets.
    fn union_ctor(&mut self, out: &mut Vec<Instr>, case_name: &str, args: &Args, ty: &Ty) -> CResult<()> {
        let deref = deref_ty_pub(&plain(ty));
        let cases = match case_types(self.p, &deref) {
            Some(c) => c,
            None => {
                out.push(Instr::NoRef(format!("dot case .{case_name} of a non-union")));
                return Ok(());
            }
        };
        let Some(idx) = cases.iter().position(|(n, _)| n == case_name) else {
            out.push(Instr::NoRef(format!("unknown case .{case_name}")));
            return Ok(());
        };
        let Some((parts, total)) = union_case_layout(self.p, &deref, idx) else {
            out.push(Instr::NoRef("union layout".to_string()));
            return Ok(());
        };
        out.push(Instr::MakeRecord(total));
        let rec = self.fresh("union");
        out.push(Instr::StoreHidden(rec.clone()));
        if !nullable_optional(&deref) {
            out.push(Instr::LoadHidden(rec.clone()));
            out.push(Instr::Const(Val::I(idx as i128)));
            out.push(Instr::StoreField(0, Arc::new(Tk::N("i32".into(), vec![], None, None))));
        }
        let case_parts = &cases[idx].1;
        for (pi, (off, fty)) in parts.iter().enumerate() {
            let ae = args
                .iter()
                .find(|(n, _)| n.as_ref().map(|x| &**x) == Some(case_parts[pi].0.as_str()))
                .map(|x| x.1.clone())
                .or_else(|| args.get(pi).map(|x| x.1.clone()));
            out.push(Instr::LoadHidden(rec.clone()));
            match ae {
                Some(ae) => {
                    self.expr(out, &ae)?;
                    out.push(Instr::StoreField(*off, fty.clone()));
                }
                None => {
                    out.push(Instr::Const(Val::I(0)));
                    out.push(Instr::StoreField(*off, fty.clone()));
                }
            }
        }
        out.push(Instr::LoadHidden(rec));
        Ok(())
    }

    fn call(&mut self, out: &mut Vec<Instr>, c: &Call, e: &Ex) -> CResult<()> {
        let ty = ty_of(&e.ty);
        // Matrix module ops sit under a Gen wrapper in the typed program.
        {
            let mut fexpr = &c.f;
            while matches!(&fexpr.k, K::Gen(_, _)) {
                fexpr = match &fexpr.k {
                    K::Gen(x, _) => x,
                    _ => break,
                };
            }
            if let K::Fld(base, op) = &fexpr.k {
                if let K::Id(m) = &base.k {
                    if &**m == "matrix" && matches!(&**op, "rows" | "columns" | "inner") {
                        let key: &'static str = match &**op {
                            "rows" => "rows",
                            "columns" => "columns",
                            _ => "inner",
                        };
                        out.push(Instr::MatrixSize(key));
                        return Ok(());
                    }
                }
            }
        }
        if let K::Dot(case_name) = &c.f.k {
            return self.union_ctor(out, case_name, &c.a, &ty);
        }
        if c.fun.is_none() {
            if let K::Id(fname) = &c.f.k {
                let is_record = self.p.decls_all().iter().any(|d| &*d.kind == "record" && &*d.name == &**fname);
                if !is_record {
                    for (_, ae) in &c.a {
                        let ae = ae.clone();
                        self.expr(out, &ae)?;
                    }
                    out.push(Instr::LoadLocal(fname.to_string()));
                    out.push(Instr::CallClosure(c.a.len()));
                    return Ok(());
                }
            }
        }
        if let Some(di) = c.fun {
            // A call through a generic function parameter carries the stub
            // declaration of its function type (no body): the callee is the
            // local holding the closure value.
            if self.p.d(di).body.is_none() {
                if let K::Id(fname) = &c.f.k {
                    if &**fname == &*self.p.d(di).name {
                        // A bodyless builtin under its own name (select, fma): handled below.
                    } else {
                    let fname = fname.to_string();
                    for (_, ae) in &c.a {
                        let ae = ae.clone();
                        self.expr(out, &ae)?;
                    }
                    out.push(Instr::LoadLocal(fname));
                    out.push(Instr::CallClosure(c.a.len()));
                    return Ok(());
                    }
                }
            }
            let (owner_raw, name_raw) = self.p.d(di).known();
            let owner = if owner_raw.is_empty() { self.p.m(self.p.d(di).m).name.rsplit('.').next().unwrap_or("").to_string() } else { owner_raw.to_string() };
            let name = name_raw.to_string();
            let arg = |out: &mut Vec<Instr>, this: &mut Self, i: usize| -> CResult<()> {
                match c.a.get(i) {
                    Some((_, ae)) => this.expr(out, ae),
                    None => {
                        out.push(Instr::NoRef(format!("missing argument {i} for {owner}.{name}")));
                        Ok(())
                    }
                }
            };
            let subgroup_scope = owner == "subgroup_id";
            match (owner.as_str(), name.as_str()) {
                ("group_id", "barrier") => {
                    out.push(Instr::Barrier(false));
                    return Ok(());
                }
                ("subgroup_id", "barrier") => {
                    out.push(Instr::Barrier(true));
                    return Ok(());
                }
                ("grid_id", "barrier") => {
                    // Blocks run one after another here, so the grid order the
                    // barrier waits for is the order of execution itself.
                    out.push(Instr::Barrier(false));
                    return Ok(());
                }
                ("group_id", "memory") | ("subgroup_id", "memory") => {
                    let bind = bind_of(c);
                    let et = bind.get("T").cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    let n = bind.get("N").and_then(|t| const_of(self.p, &show(t))).unwrap_or(0) as u64;
                    let site = out.len();
                    out.push(Instr::GroupMemory(et, n, site + 1000));
                    return Ok(());
                }
                ("group_id", "copy_start") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    out.push(Instr::CopyStart);
                    return Ok(());
                }
                ("copying", "wait") => {
                    out.push(Instr::CopyWait);
                    return Ok(());
                }
                ("group_id", "add") | ("group_id", "min") | ("group_id", "max") | ("subgroup_id", "add") | ("subgroup_id", "multiply") | ("subgroup_id", "min") | ("subgroup_id", "max") => {
                    arg(out, self, 0)?;
                    let mode = match name.as_str() {
                        "add" => "add",
                        "multiply" => "multiply",
                        "min" => "min",
                        _ => "max",
                    };
                    out.push(Instr::Collect(CollectKind::Reduce(mode.to_string()), ty.clone(), subgroup_scope));
                    return Ok(());
                }
                ("subgroup_id", "add_approx") => {
                    arg(out, self, 0)?;
                    out.push(Instr::Collect(CollectKind::AddApprox, ty.clone(), true));
                    return Ok(());
                }
                ("group_id", "any") | ("group_id", "all") | ("subgroup_id", "any") | ("subgroup_id", "all") | ("subgroup_id", "and") | ("subgroup_id", "or") | ("subgroup_id", "xor") => {
                    arg(out, self, 0)?;
                    let mode = match name.as_str() {
                        "any" | "or" => "or",
                        "all" | "and" => "and",
                        _ => "xor",
                    };
                    out.push(Instr::Collect(CollectKind::Reduce(mode.to_string()), ty.clone(), subgroup_scope));
                    return Ok(());
                }
                ("group_id", "scan_add") | ("group_id", "scan_min") | ("group_id", "scan_max") | ("subgroup_id", "scan_add") | ("subgroup_id", "scan_min") | ("subgroup_id", "scan_max") => {
                    arg(out, self, 0)?;
                    let mode = match name.as_str() {
                        "scan_min" => "min",
                        "scan_max" => "max",
                        _ => "add",
                    };
                    let incl = c.a.iter().any(|x| matches!(&x.1.k, K::Dot(n) if n.contains("incl")));
                    out.push(Instr::Collect(CollectKind::Scan(mode.to_string(), incl), ty.clone(), subgroup_scope));
                    return Ok(());
                }
                ("grid_id", "scan_add") | ("grid_id", "scan_min") | ("grid_id", "scan_max") => {
                    arg(out, self, 0)?;
                    let mode = match name.as_str() {
                        "scan_min" => "min",
                        "scan_max" => "max",
                        _ => "add",
                    };
                    let incl = c.a.iter().any(|x| matches!(&x.1.k, K::Dot(n) if n.contains("incl")));
                    out.push(Instr::Collect(CollectKind::GridScan(mode.to_string(), incl), ty.clone(), false));
                    return Ok(());
                }
                ("group_id", "broadcast") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    out.push(Instr::Collect(CollectKind::Broadcast, ty.clone(), false));
                    return Ok(());
                }
                ("subgroup_id", "broadcast") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    out.push(Instr::Collect(CollectKind::Broadcast, ty.clone(), true));
                    return Ok(());
                }
                ("subgroup_id", "shuffle") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    out.push(Instr::Collect(CollectKind::Shuffle, ty.clone(), true));
                    return Ok(());
                }
                ("subgroup_id", "rotate") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    out.push(Instr::Collect(CollectKind::Rotate, ty.clone(), true));
                    return Ok(());
                }
                ("group_id", "fold") | ("subgroup_id", "fold") => {
                    arg(out, self, 0)?;
                    let bind = bind_of(c);
                    let fname = bind.get("F").map(|t| show(&plain(t))).unwrap_or_default();
                    match self.p.decls_all().iter().position(|d| &*d.kind == "fn" && &*d.name == fname.as_str() && d.sig.is_some()) {
                        Some(fdi) => out.push(Instr::Collect(CollectKind::Fold(fdi), ty.clone(), subgroup_scope)),
                        None => out.push(Instr::NoRef("fold combine function".to_string())),
                    }
                    return Ok(());
                }
                ("group_id", "rank_by") => {
                    arg(out, self, 0)?;
                    out.push(Instr::Collect(CollectKind::RankBy, ty.clone(), false));
                    return Ok(());
                }
                ("subgroup_id", "ballot") => {
                    arg(out, self, 0)?;
                    out.push(Instr::Collect(CollectKind::Ballot, ty.clone(), true));
                    return Ok(());
                }
                ("subgroup_id", "same") => {
                    arg(out, self, 0)?;
                    out.push(Instr::Collect(CollectKind::Same, ty.clone(), true));
                    return Ok(());
                }
                ("atomic", "load") => {
                    if let Some(r) = &c.recv {
                        self.place(out, r)?;
                    }
                    out.push(Instr::AtomicLoad(ty.clone()));
                    return Ok(());
                }
                ("atomic", "store") => {
                    let ety = c.recv.as_ref().map(|r| unwrap_ty(&ty_of(&r.ty))).unwrap_or_else(|| ty.clone());
                    if let Some(r) = &c.recv {
                        self.place(out, r)?;
                    }
                    arg(out, self, 0)?;
                    out.push(Instr::AtomicStore(ety));
                    return Ok(());
                }
                ("atomic", "add") => {
                    let ety = c.recv.as_ref().map(|r| unwrap_ty(&ty_of(&r.ty))).unwrap_or_else(|| ty.clone());
                    if let Some(r) = &c.recv {
                        self.place(out, r)?;
                    }
                    arg(out, self, 0)?;
                    out.push(Instr::AtomicAdd(ety));
                    return Ok(());
                }
                ("appender", "reserve") | ("appender", "reserve_in_order") => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                        arg(out, self, 0)?;
                    } else {
                        arg(out, self, 0)?;
                        arg(out, self, 1)?;
                    }
                    out.push(Instr::AppenderReserve(name == "reserve_in_order"));
                    return Ok(());
                }
                ("slice", "place") => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    }
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    arg(out, self, 2)?;
                    out.push(Instr::SlicePlace);
                    return Ok(());
                }
                ("matrix", "load_or") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    let tty = plain(&ty);
                    let (rows, cols) = tile_dims(self.p, &tty);
                    let elem = targs(&deref_ty_pub(&tty)).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    out.push(Instr::MatrixLoadOr(elem, rows, cols));
                    return Ok(());
                }
                ("matrix", "multiply_add_approx") | ("matrix", "multiply_add") => {
                    for i in 0..3 {
                        arg(out, self, i)?;
                    }
                    let aty = ty_of(&c.a[0].1.ty);
                    let bty = ty_of(&c.a[1].1.ty);
                    let cty = ty_of(&c.a[2].1.ty);
                    let (ar, ak) = tile_dims(self.p, &plain(&aty));
                    let (_, bc) = tile_dims(self.p, &plain(&bty));
                    let aelem = targs(&deref_ty_pub(&plain(&aty))).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    let belem = targs(&deref_ty_pub(&plain(&bty))).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    let celem = targs(&deref_ty_pub(&plain(&cty))).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    out.push(Instr::MatrixMultiplyAdd(aelem, belem, celem, ar, ak, bc));
                    return Ok(());
                }
                ("matrix", "store") => {
                    arg(out, self, 0)?;
                    arg(out, self, 1)?;
                    let tty = plain(&ty_of(&c.a[1].1.ty));
                    let (rows, cols) = tile_dims(self.p, &tty);
                    let elem = targs(&deref_ty_pub(&tty)).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                    out.push(Instr::MatrixStore(elem, rows, cols));
                    return Ok(());
                }
                _ => {}
            }
            match name.as_str() {
                "select" => {
                    for i in 0..3 {
                        arg(out, self, i)?;
                    }
                    out.push(Instr::Select);
                    return Ok(());
                }
                "fma" => {
                    let mode = float_mode_of(c);
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                        for i in 0..2 {
                            arg(out, self, i)?;
                        }
                    } else {
                        for i in 0..3 {
                            arg(out, self, i)?;
                        }
                    }
                    out.push(Instr::BinOp(if mode == "nearest" { "fma".to_string() } else { format!("fma:{mode}") }, ty.clone()));
                    return Ok(());
                }
                "sqrt" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp(format!("sqrt:{}", float_mode_of(c)), ty.clone()));
                    return Ok(());
                }
                "add" | "sub" | "mul" | "div" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                        arg(out, self, 0)?;
                    } else {
                        arg(out, self, 0)?;
                        arg(out, self, 1)?;
                    }
                    out.push(Instr::BinOp(format!("{name}:{}", float_mode_of(c)), ty.clone()));
                    return Ok(());
                }
                "copy_sign" | "pow" | "power" | "remainder" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                        arg(out, self, 0)?;
                    } else {
                        arg(out, self, 0)?;
                        arg(out, self, 1)?;
                    }
                    out.push(Instr::BinOp(name.to_string(), ty.clone()));
                    return Ok(());
                }
                "round_to_int" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp(format!("round_to_int:{}", float_mode_of(c)), ty.clone()));
                    return Ok(());
                }
                "to_integer" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp(format!("to_integer:{}", float_mode_of(c)), ty.clone()));
                    return Ok(());
                }
                "is_nan" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp("is_nan".to_string(), ty.clone()));
                    return Ok(());
                }
                "reciprocal" | "reciprocal_sqrt" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp(name.to_string(), ty.clone()));
                    return Ok(());
                }
                "sin" | "cos" | "exp" | "log" | "log2" | "tan" | "exp2" | "tanh" | "arc_sine" | "arc_cosine" | "arc_tangent" | "log10" | "exp_less_one" | "log_one_plus" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp(name.to_string(), ty.clone()));
                    return Ok(());
                }
                "largest" | "smallest_normal" | "infinity" | "negative_infinity" | "nan" => {
                    let tn = tname(&plain(&ty));
                    let v = match name.as_str() {
                        "infinity" => f64::INFINITY,
                        "negative_infinity" => f64::NEG_INFINITY,
                        "nan" => f64::NAN,
                        "largest" => match tn.as_str() {
                            "f16" => 65504.0,
                            "bf16" => 3.38953139e38,
                            "f32" => 3.40282347e38,
                            _ => f64::MAX,
                        },
                        _ => match tn.as_str() {
                            "f16" => 6.103515625e-5,
                            "bf16" => 1.17549435e-38,
                            "f32" => 1.17549435e-38,
                            _ => 2.2250738585072014e-308,
                        },
                    };
                    out.push(Instr::Const(Val::F(v)));
                    return Ok(());
                }
                "saturate" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp("saturate".to_string(), ty.clone()));
                    return Ok(());
                }
                "min" | "max" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    }
                    arg(out, self, 0)?;
                    out.push(Instr::BinOp(name.to_string(), ty.clone()));
                    return Ok(());
                }
                "abs" => {
                    if let Some(r) = &c.recv {
                        self.expr(out, r)?;
                    } else {
                        arg(out, self, 0)?;
                    }
                    out.push(Instr::UnOp("abs".to_string(), ty.clone()));
                    return Ok(());
                }
                "round_to" => {
                    let mode = float_mode_of(c);
                    if mode != "nearest" && tname(&ty) != "tile" {
                        if let Some(r) = &c.recv {
                            self.expr(out, r)?;
                        } else {
                            arg(out, self, 0)?;
                        }
                        out.push(Instr::UnOp(format!("round_to:{mode}"), ty.clone()));
                        return Ok(());
                    }
                    arg(out, self, 0)?;
                    if tname(&ty) == "tile" {
                        let (rr, cc) = tile_dims(self.p, &plain(&ty));
                        let elem = targs(&plain(&ty)).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                        let src_ty = plain(&ty_of(&c.a[0].1.ty));
                        let selem = targs(&src_ty).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
                        out.push(Instr::MatrixRound(selem, elem, rr, cc));
                    } else {
                        out.push(Instr::Convert(ty.clone()));
                    }
                    return Ok(());
                }
                _ => {}
            }
            // Ordinary helper call: emit arguments in signature order.
            let sig = self.p.d(di).sig.clone();
            let Some(sig) = sig else {
                out.push(Instr::NoRef(format!("call to bodyless {owner}.{name}")));
                return Ok(());
            };
            let mut unnamed = c.a.iter().filter(|(n, _)| n.is_none()).map(|x| x.1.clone()).peekable();
            let mut param_names: Vec<String> = vec![];
            for (pi, (pname, _)) in sig.0.iter().enumerate() {
                param_names.push(pname.to_string());
                if pi == 0 {
                    if let Some(r) = &c.recv {
                        if unnamed.peek().is_none() || sig.0.len() == c.a.len() + 1 {
                            self.expr(out, r)?;
                            continue;
                        }
                    }
                }
                let found = c.a.iter().find(|(n, _)| n.as_ref().map(|x| &**x) == Some(&**pname));
                match found {
                    Some((_, ae)) => {
                        let ae = ae.clone();
                        self.expr(out, &ae)?;
                    }
                    None => match unnamed.next() {
                        Some(ae) => {
                            let ae = ae.clone();
                            self.expr(out, &ae)?;
                        }
                        None => {
                            out.push(Instr::NoRef(format!("missing argument {pname}")));
                        }
                    },
                }
            }
            out.push(Instr::CallHelper(di, param_names, bind_key(c), const_bindings(self.p, c)));
            return Ok(());
        }
        match &c.f.k {
            K::Id(name) => {
                if let Some(di) = self.p.decls_all().iter().position(|d| &*d.kind == "record" && &*d.name == &**name) {
                    let fields = field_types(self.p, &ty).unwrap_or_default();
                    let sz = size_align(self.p, &plain(&ty), 0).map(|x| x.0 as usize).unwrap_or(8);
                    out.push(Instr::MakeRecord(sz));
                    let rec = self.fresh("rec");
                    out.push(Instr::StoreHidden(rec.clone()));
                    let layout = field_layout(self.p, &plain(&ty)).unwrap_or_default();
                    for (fi, (fname, fty)) in fields.iter().enumerate() {
                        let off = layout.get(fi).map(|x| x.2).unwrap_or(0);
                        out.push(Instr::LoadHidden(rec.clone()));
                        let ae = c.a.iter().find(|(n, _)| n.as_ref().map(|x| &**x) == Some(fname.as_str())).map(|x| x.1.clone()).or_else(|| c.a.get(fi).map(|x| x.1.clone()));
                        match ae {
                            Some(ae) => {
                                self.expr(out, &ae)?;
                                out.push(Instr::StoreField(off, fty.clone()));
                            }
                            None => {
                                out.push(Instr::Const(Val::I(0)));
                                out.push(Instr::StoreField(off, fty.clone()));
                            }
                        }
                    }
                    out.push(Instr::LoadHidden(rec));
                    let _ = di;
                    return Ok(());
                }
                out.push(Instr::NoRef(format!("call to {name}")));
                Ok(())
            }
            K::Gen(inner, _) => {
                let c2 = Call { f: inner.clone(), a: c.a.clone(), fun: c.fun, ctor: c.ctor, recv: c.recv.clone(), drv: c.drv.clone(), failt: c.failt.clone(), never: c.never, b: c.b.clone() };
                self.call(out, &c2, e)
            }
            _ => {
                out.push(Instr::NoRef(format!("call shape {}", kind_name(&c.f.k))));
                Ok(())
            }
        }
    }

    fn stmt_end(&mut self, out: &mut Vec<Instr>, end: &End) -> CResult<()> {
        match end {
            End::Block(_, handler) => {
                let jf = out.len();
                out.push(Instr::JumpIfFail(0));
                let jend = out.len();
                out.push(Instr::Jump(0));
                let hpos = out.len();
                out[jf] = Instr::JumpIfFail(hpos);
                out.push(Instr::MarkScope);
                self.block(out, handler)?;
                out.push(Instr::PopScope);
                let endpos = out.len();
                out[jend] = Instr::Jump(endpos);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Store the value on the stack under a binding (a match part, a let).
    fn store_bd(&mut self, out: &mut Vec<Instr>, bd: &Bd) -> CResult<()> {
        match bd {
            Bd::V(name) => {
                out.push(Instr::StoreLocal(name.to_string()));
                Ok(())
            }
            Bd::Skip => {
                out.push(Instr::Pop);
                Ok(())
            }
            Bd::Tup(names) => {
                let h = self.fresh("tup");
                out.push(Instr::StoreHidden(h.clone()));
                for (i, n) in names.iter().enumerate() {
                    out.push(Instr::LoadHidden(h.clone()));
                    out.push(Instr::LoadField(i * 8, Arc::new(Tk::Any)));
                    self.store_bd(out, n)?;
                }
                Ok(())
            }
        }
    }

    fn stmt(&mut self, out: &mut Vec<Instr>, s: &S) -> CResult<()> {
        match &s.k {
            Sk::Let(bd, let_ty, v, end) => {
                if let Some(v) = v {
                    // An aggregate-typed let of a numeric literal (`let mut total: tile = 0.0`)
                    // materializes as a zeroed buffer, not a scalar.
                    let agg_zero = if matches!(&v.k, K::Lit(..)) {
                        let_ty.as_ref().filter(|lt| {
                            let pt = plain(lt);
                            tname(&pt) == "tile" || is_agg(&pt)
                        })
                    } else {
                        None
                    };
                    if let Some(lt) = agg_zero {
                        let sz = if tname(lt) == "tile" {
                            let (r, c) = tile_dims(self.p, lt);
                            let esz = targs(&plain(lt)).first().and_then(|e| elem_size(self.p, e)).unwrap_or(8);
                            (r * c) as usize * esz
                        } else {
                            size_align(self.p, &plain(lt), 0).map(|x| x.0 as usize).unwrap_or(8)
                        };
                        out.push(Instr::MakeRecord(sz));
                    } else {
                        self.expr(out, v)?;
                    }
                    self.stmt_end(out, end)?;
                    match bd {
                        Bd::V(name) => out.push(Instr::StoreLocal(name.to_string())),
                        Bd::Skip => out.push(Instr::Pop),
                        Bd::Tup(names) => {
                            let h = self.fresh("tup");
                            out.push(Instr::StoreHidden(h.clone()));
                            for (i, n) in names.iter().enumerate() {
                                out.push(Instr::LoadHidden(h.clone()));
                                out.push(Instr::LoadField(i * 8, Arc::new(Tk::Any)));
                                match n {
                                    Bd::V(name) => out.push(Instr::StoreLocal(name.to_string())),
                                    Bd::Skip => out.push(Instr::Pop),
                                    Bd::Tup(_) => out.push(Instr::NoRef("nested tuple destructure".to_string())),
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            Sk::Assign(place, op, v, end) => {
                let base_op = op.trim_end_matches('=').to_string();
                if let K::Id(name) = &place.k {
                    if base_op.is_empty() {
                        self.expr(out, v)?;
                        self.stmt_end(out, end)?;
                    } else {
                        out.push(Instr::LoadLocal(name.to_string()));
                        self.expr(out, v)?;
                        out.push(Instr::BinOp(base_op.clone(), ty_of(&place.ty)));
                        self.stmt_end(out, end)?;
                    }
                    out.push(Instr::StoreLocal(name.to_string()));
                    return Ok(());
                }
                if base_op.is_empty() {
                    self.place(out, place)?;
                    self.expr(out, v)?;
                    self.stmt_end(out, end)?;
                    self.store_place(out, place)?;
                    return Ok(());
                }
                // The place is evaluated once, before the value: what it is made of is kept for the store.
                self.place(out, place)?;
                let parts = if matches!(place.k, K::Fld(..)) { 1 } else { 2 };
                let kept: Vec<_> = (0..parts).map(|_| self.fresh("place")).collect();
                for h in kept.iter().rev() { out.push(Instr::StoreHidden(h.clone())); }
                for h in &kept { out.push(Instr::LoadHidden(h.clone())); }
                self.load_place(out, place)?;
                self.expr(out, v)?;
                out.push(Instr::BinOp(base_op.clone(), ty_of(&place.ty)));
                self.stmt_end(out, end)?;
                let h = self.fresh("assign");
                out.push(Instr::StoreHidden(h.clone()));
                for h in &kept { out.push(Instr::LoadHidden(h.clone())); }
                out.push(Instr::LoadHidden(h));
                self.store_place(out, place)?;
                Ok(())
            }
            Sk::Expr(x, end) => {
                self.expr(out, x)?;
                self.stmt_end(out, end)?;
                out.push(Instr::Pop);
                Ok(())
            }
            Sk::Assert(x) => {
                self.expr(out, x)?;
                let jf = out.len();
                out.push(Instr::JumpIfFalse(0));
                let jend = out.len();
                out.push(Instr::Jump(0));
                let fpos = out.len();
                out[jf] = Instr::JumpIfFalse(fpos + 1);
                out.push(Instr::FailExit);
                let end = out.len();
                out[jend] = Instr::Jump(end);
                Ok(())
            }
            Sk::Defer(bb, on_err) => {
                if *on_err {
                    out.push(Instr::NoRef("defer else".to_string()));
                } else {
                    let mut body = vec![];
                    self.block(&mut body, bb)?;
                    body.push(Instr::EndFrame);
                    out.push(Instr::PushDefer(Arc::new(body)));
                }
                Ok(())
            }
            Sk::Block(bb) => {
                out.push(Instr::MarkScope);
                self.block(out, bb)?;
                out.push(Instr::PopScope);
                Ok(())
            }
            Sk::If(cond, then, els) => {
                self.expr(out, cond)?;
                let jf = out.len();
                out.push(Instr::JumpIfFalse(0));
                out.push(Instr::MarkScope);
                self.block(out, then)?;
                out.push(Instr::PopScope);
                let jend = out.len();
                out.push(Instr::Jump(0));
                let epos = out.len();
                out[jf] = Instr::JumpIfFalse(epos);
                if let Some(e) = els {
                    out.push(Instr::MarkScope);
                    self.block(out, e)?;
                    out.push(Instr::PopScope);
                }
                let end = out.len();
                out[jend] = Instr::Jump(end);
                Ok(())
            }
            Sk::When(cond, then, els) => {
                self.expr(out, cond)?;
                let jf = out.len();
                out.push(Instr::JumpIfFalse(0));
                out.push(Instr::MarkScope);
                self.block(out, then)?;
                out.push(Instr::PopScope);
                let jend = out.len();
                out.push(Instr::Jump(0));
                let epos = out.len();
                out[jf] = Instr::JumpIfFalse(epos);
                if let Some(e) = els {
                    out.push(Instr::MarkScope);
                    self.block(out, e)?;
                    out.push(Instr::PopScope);
                }
                let end = out.len();
                out[jend] = Instr::Jump(end);
                Ok(())
            }
            Sk::Return(v, _end, _err, _parts) => {
                if let Some(v) = v {
                    self.expr(out, v)?;
                    out.push(Instr::ReturnVal);
                } else {
                    out.push(Instr::ReturnUnit);
                }
                Ok(())
            }
            Sk::Loop(l) => self.loop_stmt(out, l),
            Sk::Break(label) => {
                if label.is_some() {
                    out.push(Instr::NoRef("labelled break".to_string()));
                } else if let Some(ctx) = self.loops.last_mut() {
                    let j = out.len();
                    out.push(Instr::Jump(0));
                    ctx.breaks.push(j);
                } else {
                    out.push(Instr::NoRef("break outside loop".to_string()));
                }
                Ok(())
            }
            Sk::Continue(label) => {
                if label.is_some() {
                    out.push(Instr::NoRef("labelled continue".to_string()));
                } else if let Some(ctx) = self.loops.last_mut() {
                    let j = out.len();
                    out.push(Instr::Jump(0));
                    ctx.continues.push(j);
                } else {
                    out.push(Instr::NoRef("continue outside loop".to_string()));
                }
                Ok(())
            }
            Sk::Match(scrut, arms) => {
                self.expr(out, scrut)?;
                let hid = self.fresh("scrut");
                out.push(Instr::StoreHidden(hid.clone()));
                let sty = deref_ty_pub(&plain(&ty_of(&scrut.ty)));
                let cases = case_types(self.p, &sty);
                let mut done_jumps: Vec<usize> = vec![];
                for (pats, body) in arms.iter() {
                    let mut body_jumps: Vec<usize> = vec![];
                    for pat in pats.iter() {
                        // Test this pattern; on failure fall to the next pattern.
                        let mut true_jumps: Vec<usize> = vec![];
                        match pat {
                            Pat::Any => {
                                out.push(Instr::Const(Val::I(1)));
                            }
                            Pat::Val(vals) => {
                                for (vi, ve) in vals.iter().enumerate() {
                                    out.push(Instr::LoadHidden(hid.clone()));
                                    self.expr(out, ve)?;
                                    out.push(Instr::CmpOp("==".to_string(), sty.clone()));
                                    if vi + 1 < vals.len() {
                                        let jt = out.len();
                                        out.push(Instr::JumpIfTrue(0));
                                        true_jumps.push(jt);
                                    }
                                }
                                if vals.is_empty() {
                                    out.push(Instr::Const(Val::I(0)));
                                }
                            }
                            Pat::Case(name, _) => {
                                let idx = cases.as_ref().and_then(|cs| cs.iter().position(|(n, _)| n == &**name));
                                match idx {
                                    Some(idx) => {
                                        out.push(Instr::LoadHidden(hid.clone()));
                                        if nullable_optional(&sty) {
                                            // No tag: `.none` is the null
                                            // first word (case 1), `.some`
                                            // the held address (case 0).
                                            out.push(Instr::LoadField(0, Arc::new(Tk::N("i64".into(), vec![], None, None))));
                                            out.push(Instr::Const(Val::I(0)));
                                            out.push(Instr::CmpOp(if idx == 0 { "!=".to_string() } else { "==".to_string() }, Arc::new(Tk::N("i64".into(), vec![], None, None))));
                                        } else {
                                            out.push(Instr::LoadField(0, Arc::new(Tk::N("i32".into(), vec![], None, None))));
                                            out.push(Instr::Const(Val::I(idx as i128)));
                                            out.push(Instr::CmpOp("==".to_string(), Arc::new(Tk::N("i32".into(), vec![], None, None))));
                                        }
                                    }
                                    None => {
                                        out.push(Instr::NoRef(format!("match case {name}")));
                                        out.push(Instr::Const(Val::I(0)));
                                    }
                                }
                            }
                        }
                        let jf = out.len();
                        out.push(Instr::JumpIfFalse(0));
                        let bind_start = out.len();
                        for jt in &true_jumps {
                            out[*jt] = Instr::JumpIfTrue(bind_start);
                        }
                        // Bind this pattern's parts.
                        if let Pat::Case(name, parts) = pat {
                            if let Some(idx) = cases.as_ref().and_then(|cs| cs.iter().position(|(n, _)| n == &**name)) {
                                if let Some((layout, _)) = union_case_layout(self.p, &sty, idx) {
                                    let fields = cases.as_ref().map_or(&[][..], |c| &c[idx].1);
                                    for ((_, bd), at) in parts.iter().zip(case_places(fields, parts)) {
                                        let Some((off, fty)) = at.and_then(|i| layout.get(i)) else { return Err("case field".into()) };
                                        out.push(Instr::LoadHidden(hid.clone()));
                                        out.push(Instr::LoadField(*off, fty.clone()));
                                        self.store_bd(out, bd)?;
                                    }
                                }
                            }
                        }
                        let jb = out.len();
                        out.push(Instr::Jump(0));
                        body_jumps.push(jb);
                        out[jf] = Instr::JumpIfFalse(out.len());
                    }
                    // No pattern matched: jump over this arm's body.
                    let js = out.len();
                    out.push(Instr::Jump(0));
                    let body_start = out.len();
                    for jb in &body_jumps {
                        out[*jb] = Instr::Jump(body_start);
                    }
                    self.block(out, body)?;
                    let je = out.len();
                    out.push(Instr::Jump(0));
                    done_jumps.push(je);
                    out[js] = Instr::Jump(out.len());
                }
                let end = out.len();
                for j in &done_jumps {
                    out[*j] = Instr::Jump(end);
                }
                Ok(())
            }
            Sk::With(_, _, _) => {
                out.push(Instr::NoRef("with".to_string()));
                Ok(())
            }
        }
    }

    fn load_place(&mut self, out: &mut Vec<Instr>, place: &Ex) -> CResult<()> {
        // The place operands are already on the stack from place(); load through them.
        match &place.k {
            K::Fld(a, name) => {
                let aty = ty_of(&a.ty);
                let layout = field_layout(self.p, &deref_ty_pub(&plain(&aty))).ok_or_else(|| "record layout".to_string())?;
                let (_, _, off) = layout.iter().find(|(n, _, _)| n.as_str() == &**name).ok_or_else(|| format!("field {name}"))?;
                out.push(Instr::LoadField(*off, ty_of(&place.ty)));
                Ok(())
            }
            K::Idx(..) | K::Idxn(..) => {
                out.push(Instr::LoadElem(ty_of(&place.ty)));
                Ok(())
            }
            K::Un(op, _) if &**op == "*" => {
                out.push(Instr::LoadElem(ty_of(&place.ty)));
                Ok(())
            }
            _ => {
                out.push(Instr::NoRef(format!("compound load through {}", kind_name(&place.k))));
                Ok(())
            }
        }
    }

    fn store_place(&mut self, out: &mut Vec<Instr>, place: &Ex) -> CResult<()> {
        match &place.k {
            K::Fld(a, name) => {
                let aty = ty_of(&a.ty);
                let layout = field_layout(self.p, &deref_ty_pub(&plain(&aty))).ok_or_else(|| "record layout".to_string())?;
                let (_, _, off) = layout.iter().find(|(n, _, _)| n.as_str() == &**name).ok_or_else(|| format!("field {name}"))?;
                out.push(Instr::StoreField(*off, ty_of(&place.ty)));
            }
            K::Idx(..) | K::Idxn(..) => {
                out.push(Instr::StoreElem(ty_of(&place.ty)));
            }
            K::Un(op, _) if &**op == "*" => {
                out.push(Instr::StoreElem(ty_of(&place.ty)));
            }
            _ => {
                out.push(Instr::NoRef(format!("store through {}", kind_name(&place.k))));
            }
        }
        Ok(())
    }

    fn block(&mut self, out: &mut Vec<Instr>, b: &Blk) -> CResult<()> {
        for s in b.iter() {
            self.stmt(out, s)?;
        }
        Ok(())
    }

    fn loop_stmt(&mut self, out: &mut Vec<Instr>, l: &Loop) -> CResult<()> {
        let bound = l.cl.iter().find(|(k, _)| &**k == "bounded").map(|x| x.1.clone());
        let bound_name = if bound.is_some() { Some(self.fresh("bound")) } else { None };
        let lim_name = if bound.is_some() { Some(self.fresh("lim")) } else { None };
        if let (Some(be), Some(lim)) = (&bound, &lim_name) {
            if tname(&ty_of(&be.ty)) == "deadline" {
                out.push(Instr::NoRef("bounded until (time)".to_string()));
                return Ok(());
            }
            self.expr(out, be)?;
            out.push(Instr::StoreHidden(lim.clone()));
        }
        if let Some(c) = &bound_name {
            out.push(Instr::Const(Val::I(0)));
            out.push(Instr::StoreHidden(c.clone()));
        }
        self.loops.push(LoopCtxC { breaks: vec![], continues: vec![], label: l.label.as_ref().map(|x| x.to_string()) });
        let ctx_at = self.loops.len() - 1;
        let done = self.loop_body(out, l, &bound_name, &lim_name, ctx_at);
        let (breaks, continues) = {
            let ctx = self.loops.pop().unwrap();
            (ctx.breaks, ctx.continues)
        };
        let done = done?;
        for b in breaks {
            out[b] = Instr::Jump(done);
        }
        let _ = continues;
        Ok(())
    }

    fn loop_body(&mut self, out: &mut Vec<Instr>, l: &Loop, bound_name: &Option<String>, lim_name: &Option<String>, ctx_at: usize) -> CResult<usize> {
        // Emits the loop (with its else block when bounded) and returns the done pc.
        let exhaust_to_else = |out: &mut Vec<Instr>, jumps: &mut Vec<usize>| {
            if let (Some(c), Some(lim)) = (bound_name, lim_name) {
                out.push(Instr::LoadHidden(c.clone()));
                out.push(Instr::LoadHidden(lim.clone()));
                out.push(Instr::CmpOp(">=".to_string(), I64TY()));
                let j = out.len();
                out.push(Instr::JumpIfTrue(0));
                jumps.push(j);
                out.push(Instr::LoadHidden(c.clone()));
                out.push(Instr::Const(Val::I(1)));
                out.push(Instr::BinOp("+".to_string(), I64TY()));
                out.push(Instr::StoreHidden(c.clone()));
            }
        };
        let mut exhaust: Vec<usize> = vec![];
        match &*l.kind {
            "while" => {
                let head = out.len();
                // Bound is tested before the condition of each pass? SYNTAX: tested
                // before each pass; condition false ends without else. Test bound
                // first at head after incrementing is equivalent for pass counting
                // when the condition comes after: do condition, then bound in body.
                let cond = l.c.clone().ok_or_else(|| "while without condition".to_string())?;
                self.expr(out, &cond)?;
                let jf = out.len();
                out.push(Instr::JumpIfFalse(0));
                exhaust_to_else(out, &mut exhaust);
                out.push(Instr::MarkScope);
                self.block(out, &l.b)?;
                out.push(Instr::PopScope);
                out.push(Instr::Jump(head));
                let done = out.len();
                out[jf] = Instr::JumpIfFalse(done);
                // Continues go to head.
                for c in self.loops[ctx_at].continues.clone() {
                    out[c] = Instr::Jump(head);
                }
                if let Some(e) = &l.e {
                    let epos = out.len();
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(epos);
                    }
                    out.push(Instr::MarkScope);
                    self.block(out, e)?;
                    out.push(Instr::PopScope);
                    let end = out.len();
                    Ok(end)
                } else {
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(done);
                    }
                    Ok(done)
                }
            }
            "loop" => {
                let head = out.len();
                exhaust_to_else(out, &mut exhaust);
                out.push(Instr::MarkScope);
                self.block(out, &l.b)?;
                out.push(Instr::PopScope);
                out.push(Instr::Jump(head));
                let done = out.len();
                for c in self.loops[ctx_at].continues.clone() {
                    out[c] = Instr::Jump(head);
                }
                if let Some(e) = &l.e {
                    let epos = out.len();
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(epos);
                    }
                    out.push(Instr::MarkScope);
                    self.block(out, e)?;
                    out.push(Instr::PopScope);
                    let end = out.len();
                    Ok(end)
                } else {
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(done);
                    }
                    Ok(done)
                }
            }
            "for" => {
                let idxname = self.fresh("foridx");
                let hiname = self.fresh("forhi");
                let srcname = self.fresh("forsrc");
                out.push(Instr::Const(Val::I(0)));
                out.push(Instr::StoreHidden(idxname.clone()));
                let mut is_slice = false;
                match &l.src {
                    Some(src) => match &src.k {
                        K::Rng(range_op, lo, hi) => {
                            self.expr(out, lo)?;
                            out.push(Instr::StoreHidden(idxname.clone()));
                            self.expr(out, hi)?;
                            if &**range_op != "..<" {
                                out.push(Instr::Const(Val::I(1)));
                                out.push(Instr::BinOp("+".to_string(), I64TY()));
                            }
                            out.push(Instr::StoreHidden(hiname.clone()));
                        }
                        _ => {
                            is_slice = true;
                            self.expr(out, src)?;
                            out.push(Instr::StoreHidden(srcname.clone()));
                            out.push(Instr::LoadHidden(srcname.clone()));
                            out.push(Instr::LenOf(I64TY()));
                            out.push(Instr::StoreHidden(hiname.clone()));
                        }
                    },
                    None => {
                        out.push(Instr::NoRef("for without source".to_string()));
                        return Ok(out.len());
                    }
                }
                let fhead = out.len();
                exhaust_to_else(out, &mut exhaust);
                out.push(Instr::LoadHidden(idxname.clone()));
                out.push(Instr::LoadHidden(hiname.clone()));
                out.push(Instr::CmpOp("<".to_string(), I64TY()));
                let jf = out.len();
                out.push(Instr::JumpIfFalse(0));
                out.push(Instr::MarkScope);
                match &l.v {
                    Some(Bd::V(name)) => {
                        if is_slice {
                            out.push(Instr::LoadHidden(srcname.clone()));
                            out.push(Instr::LoadHidden(idxname.clone()));
                            out.push(Instr::LoadElem(l.each.clone().unwrap_or_else(|| Arc::new(Tk::Any))));
                        } else {
                            out.push(Instr::LoadHidden(idxname.clone()));
                        }
                        out.push(Instr::StoreLocal(name.to_string()));
                    }
                    Some(Bd::Tup(_)) => out.push(Instr::NoRef("tuple loop variable".to_string())),
                    _ => {}
                }
                self.block(out, &l.b)?;
                out.push(Instr::PopScope);
                let incr = out.len();
                for c in self.loops[ctx_at].continues.clone() {
                    out[c] = Instr::Jump(incr);
                }
                out.push(Instr::LoadHidden(idxname.clone()));
                out.push(Instr::Const(Val::I(1)));
                out.push(Instr::BinOp("+".to_string(), I64TY()));
                out.push(Instr::StoreHidden(idxname.clone()));
                out.push(Instr::Jump(fhead));
                let done = out.len();
                out[jf] = Instr::JumpIfFalse(done);
                if let Some(e) = &l.e {
                    let epos = out.len();
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(epos);
                    }
                    out.push(Instr::MarkScope);
                    self.block(out, e)?;
                    out.push(Instr::PopScope);
                    let end = out.len();
                    Ok(end)
                } else {
                    for j in &exhaust {
                        out[*j] = Instr::JumpIfTrue(done);
                    }
                    Ok(done)
                }
            }
            _ => {
                out.push(Instr::NoRef(format!("loop kind {}", l.kind)));
                Ok(out.len())
            }
        }
    }
}

fn tile_dims(p: &Prog, t: &Ty) -> (u64, u64) {
    let pt = deref_ty_pub(&plain(t));
    let a = targs(&pt);
    if tname(&pt) == "tile" && a.len() >= 3 {
        let dim = |x: &Ty| -> u64 {
            let s = show(x);
            if let Ok(n) = s.trim_matches(|c| c == '(' || c == ')').parse::<i128>() {
                return n.max(0) as u64;
            }
            if let Some(n) = const_of(p, &s) {
                return n.max(0) as u64;
            }
            // A tile dimension written as a call (`(high())`, `(wide())`, `(deep())`)
            // is the target's tile shape, the same number the emit lowering uses.
            if s.contains("high") || s.contains("wide") || s.contains("deep") || s.contains("rows") || s.contains("columns") || s.contains("inner") {
                return std::env::var("SHAPE").ok().and_then(|v| v.parse().ok()).unwrap_or(16);
            }
            0
        };
        (dim(&a[1]), dim(&a[2]))
    } else {
        (0, 0)
    }
}

// ---- execution ----------------------------------------------------------------

struct Frame {
    code: Arc<Vec<Instr>>,
    pc: usize,
    scopes: Vec<HashMap<String, Val>>,
    hidden: HashMap<String, Val>,
    is_kernel: bool,
    is_defer: bool,
    defers: Vec<Arc<Vec<Instr>>>,
    pending: Option<Option<Val>>,
    stack_base: usize,
}

#[derive(Clone)]
struct Parked {
    kind: CollectKind,
    key: i128,
    operands: Vec<Val>,
    elem_ty: Ty,
    copy_wait: bool,
}

struct LaneSt {
    frames: Vec<Frame>,
    stack: Vec<Val>,
    done: bool,
    fail: bool,
    nums: Arc<LaneNums>,
    parked: Option<Parked>,
    last: String,
}

fn instr_name(i: &Instr) -> &'static str {
    match i {
        Instr::Const(_) => "Const",
        Instr::LoadLocal(_) => "LoadLocal",
        Instr::StoreLocal(_) => "StoreLocal",
        Instr::LoadHidden(_) => "LoadHidden",
        Instr::StoreHidden(_) => "StoreHidden",
        Instr::MarkScope => "MarkScope",
        Instr::PopScope => "PopScope",
        Instr::Pop => "Pop",
        Instr::PushDefer(_) => "PushDefer",
        Instr::BinOp(..) => "BinOp",
        Instr::CmpOp(..) => "CmpOp",
        Instr::UnOp(..) => "UnOp",
        Instr::Convert(_) => "Convert",
        Instr::Select => "Select",
        Instr::LoadElem(_) => "LoadElem",
        Instr::StoreElem(_) => "StoreElem",
        Instr::LoadField(..) => "LoadField",
        Instr::StoreField(..) => "StoreField",
        Instr::LaneField(..) => "LaneField",
        Instr::RankField(_) => "RankField",
        Instr::LenOf(_) => "LenOf",
        Instr::ExtentAt(_) => "ExtentAt",
        Instr::ExtentAtDyn => "ExtentAtDyn",
        Instr::MakeRecord(_) => "MakeRecord",
        Instr::MakeClosure(..) => "MakeClosure",
        Instr::CallClosure(_) => "CallClosure",
        Instr::MakeArray(..) => "MakeArray",
        Instr::SlicePart(_) => "SlicePart",
        Instr::ViewPart(_) => "ViewPart",
        Instr::ViewFlat(_) => "ViewFlat",
        Instr::JumpIfFalse(_) => "JumpIfFalse",
        Instr::JumpIfTrue(_) => "JumpIfTrue",
        Instr::Jump(_) => "Jump",
        Instr::JumpIfFail(_) => "JumpIfFail",
        Instr::FailPropagate => "FailPropagate",
        Instr::CallHelper(..) => "CallHelper",
        Instr::ReturnVal => "ReturnVal",
        Instr::ReturnUnit => "ReturnUnit",
        Instr::EndFrame => "EndFrame",
        Instr::Collect(..) => "Collect",
        Instr::Barrier(_) => "Barrier",
        Instr::GroupMemory(..) => "GroupMemory",
        Instr::CopyStart => "CopyStart",
        Instr::CopyWait => "CopyWait",
        Instr::AtomicLoad(_) => "AtomicLoad",
        Instr::AtomicStore(_) => "AtomicStore",
        Instr::AtomicAdd(_) => "AtomicAdd",
        Instr::AppenderReserve(_) => "AppenderReserve",
        Instr::SlicePlace => "SlicePlace",
        Instr::MatrixSize(_) => "MatrixSize",
        Instr::MatrixLoadOr(..) => "MatrixLoadOr",
        Instr::MatrixMultiplyAdd(..) => "MatrixMultiplyAdd",
        Instr::MatrixStore(..) => "MatrixStore",
        Instr::MatrixRound(..) => "MatrixRound",
        Instr::FailExit => "FailExit",
        Instr::NoRef(_) => "NoRef",
    }
}

struct BlockCtx {
    mem_site: HashMap<(usize, usize), usize>,
    pending_copies: Vec<(usize, usize, Vec<u8>)>,
}

enum Flow {
    Continue,
    Parked,
    LaneDone,
}

struct Interp<'a> {
    p: &'a Prog,
    bufs: Vec<Vec<u8>>,
    buf_elem: Vec<Ty>,
    programs: HashMap<(usize, String), Arc<Vec<Instr>>>,
    appenders: HashMap<usize, u64>,
    grid_carry: Option<Val>,
    grid_carry_ty: Option<Ty>,
    steps: u64,
}

fn val_bytes(p: &Prog, v: &Val, ty: &Ty) -> Result<Vec<u8>, String> {
    let t = unwrap_ty(ty);
    let n = tname(&t);
    let sz = elem_size(p, &t).unwrap_or(8);
    match v {
        Val::I(x) => {
            let w = width_of(p, &t).unwrap_or(64);
            let masked = mask_width(*x, w, signed_of(&t));
            let mut b = (masked as u128).to_le_bytes().to_vec();
            b.resize(sz, 0);
            b.truncate(sz);
            Ok(b)
        }
        Val::F(x) => match n.as_str() {
            "f32" => Ok((*x as f32).to_bits().to_le_bytes().to_vec()),
            "f64" => Ok(x.to_bits().to_le_bytes().to_vec()),
            "f16" => Ok(f32_to_f16_bits(*x as f32).to_le_bytes().to_vec()),
            "bf16" => Ok((((*x as f32).to_bits() >> 16) as u16).to_le_bytes().to_vec()),
            _ => Err(format!("float bytes for {n}")),
        },
        _ => Err(format!("value into bytes for {n}")),
    }
}

fn f32_to_f16_bits(v: f32) -> u16 {
    let bits = v.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp = ((bits >> 23) & 0xff) as i32 - 112;
    let frac = bits & 0x7fffff;
    if exp <= 0 {
        return sign;
    }
    if exp >= 31 {
        return sign | 0x7c00;
    }
    sign | ((exp as u16) << 10) | ((frac >> 13) as u16)
}

fn val_from_bytes(p: &Prog, b: &[u8], ty: &Ty) -> Result<Val, String> {
    let t = unwrap_ty(ty);
    let n = tname(&t);
    if n == "bool" {
        return Ok(Val::I(if b.first().copied().unwrap_or(0) != 0 { 1 } else { 0 }));
    }
    if n == "unit" {
        return Ok(Val::I(0));
    }
    if is_float(&n) {
        let v = match n.as_str() {
            "f32" => {
                let mut buf = [0u8; 4];
                buf[..4.min(b.len())].copy_from_slice(&b[..4.min(b.len())]);
                f32::from_bits(u32::from_le_bytes(buf)) as f64
            }
            "f64" => {
                let mut buf = [0u8; 8];
                buf[..8.min(b.len())].copy_from_slice(&b[..8.min(b.len())]);
                f64::from_bits(u64::from_le_bytes(buf))
            }
            "f16" => {
                let mut buf = [0u8; 2];
                buf[..2.min(b.len())].copy_from_slice(&b[..2.min(b.len())]);
                f16_bits_to_f32(u16::from_le_bytes(buf)) as f64
            }
            "bf16" => {
                let mut buf = [0u8; 2];
                buf[..2.min(b.len())].copy_from_slice(&b[..2.min(b.len())]);
                f32::from_bits((u16::from_le_bytes(buf) as u32) << 16) as f64
            }
            _ => return Err(format!("float from bytes {n}")),
        };
        return Ok(Val::F(v));
    }
    let w = width_of(p, &t).ok_or_else(|| format!("integer width for {n}"))?;
    let mut buf = [0u8; 16];
    buf[..b.len().min(16)].copy_from_slice(&b[..b.len().min(16)]);
    let u = u128::from_le_bytes(buf);
    Ok(Val::I(mask_width(u as i128, w, signed_of(&t))))
}

fn f16_bits_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) & 1) as u32;
    let exp = ((h >> 10) & 0x1f) as i32;
    let frac = (h & 0x3ff) as u32;
    if exp == 0 {
        let v = (frac as f32) * 2f32.powi(-24);
        return if sign != 0 { -v } else { v };
    }
    if exp == 31 {
        return f32::from_bits((sign << 31) | (0xff << 23) | (frac << 13));
    }
    f32::from_bits((sign << 31) | (((exp + 112) as u32) << 23) | (frac << 13))
}

fn convert_val(p: &Prog, v: &Val, target: &Ty) -> Result<Val, String> {
    let t = unwrap_ty(target);
    let n = tname(&t);
    if n == "unit" {
        return Ok(Val::I(0));
    }
    if n == "bool" {
        return Ok(Val::I(match v {
            Val::I(x) => if *x != 0 { 1 } else { 0 },
            Val::F(x) => if *x != 0.0 { 1 } else { 0 },
            _ => return Err("bool convert".to_string()),
        }));
    }
    if is_float(&n) {
        let f = match v {
            Val::I(x) => *x as f64,
            Val::F(x) => *x,
            _ => return Err("float convert".to_string()),
        };
        return Ok(Val::F(match n.as_str() {
            "f32" => f as f32 as f64,
            "f16" => f16_value(f),
            "bf16" => bf16_value(f),
            _ => f,
        }));
    }
    let w = width_of(p, &t).ok_or_else(|| format!("convert width for {n} ({})", show(target)))?;
    let signed = signed_of(&t);
    let x = match v {
        Val::I(x) => *x,
        Val::F(x) => {
            if x.is_nan() {
                0
            } else if signed {
                let lo = if w >= 127 { i128::MIN } else { -(1i128 << (w - 1)) };
                let hi = if w >= 127 { i128::MAX } else { (1i128 << (w - 1)) - 1 };
                (*x as i128).clamp(lo, hi)
            } else {
                let hi: i128 = if w >= 127 { i128::MAX } else { (1i128 << w) - 1 };
                if *x < 0.0 { 0 } else { (*x as i128).clamp(0, hi) }
            }
        }
        _ => return Err("int convert".to_string()),
    };
    Ok(Val::I(mask_width(x, w, signed)))
}

fn val_kind(v: &Val) -> &'static str {
    match v {
        Val::I(_) => "int",
        Val::F(_) => "float",
        Val::Buf(..) => "buf",
        Val::Slice { .. } => "slice",
        Val::View { .. } => "view",
        Val::Offsets { .. } => "offsets",
        Val::Appender { .. } => "appender",
        Val::Rank { .. } => "rank",
        Val::Func { .. } => "func",
        Val::Closure { .. } => "closure",
        Val::Lane { .. } => "lane",
    }
}

fn as_int(v: &Val) -> Result<i128, String> {
    match v {
        Val::I(x) => Ok(*x),
        _ => Err(format!("integer expected, got {}", val_kind(v))),
    }
}

fn as_float(v: &Val) -> Result<f64, String> {
    match v {
        Val::F(x) => Ok(*x),
        Val::I(x) => Ok(*x as f64),
        _ => Err("float expected".to_string()),
    }
}

fn binop(p: &Prog, op: &str, a: &Val, b: &Val, ty: &Ty) -> Result<Val, String> {
    let t = unwrap_ty(ty);
    let n = tname(&t);
    if is_float(&n) {
        let (x, y) = (as_float(a)?, as_float(b)?);
        if let Some((base, mode)) = op.split_once(':') {
            let sym = match base {
                "add" => "+",
                "sub" => "-",
                "mul" => "*",
                _ => "/",
            };
            let q = directed_f64(x, y, sym, mode);
            let r = if n == "f64" {
                q
            } else {
                directed_round(q, &n, mode)
            };
            return Ok(Val::F(r));
        }
        if op == "copy_sign" {
            let r = if n == "f32" {
                (x as f32).copysign(y as f32) as f64
            } else {
                x.copysign(y)
            };
            let r = if n == "f16" || n == "bf16" {
                fmt_bits_value(&n, fmt_nearest_bits(&n, r))
            } else {
                r
            };
            return Ok(Val::F(r));
        }
        if matches!(op, "pow" | "power") {
            let r = if n == "f32" {
                (x as f32).powf(y as f32) as f64
            } else {
                x.powf(y)
            };
            let r = if n == "f16" || n == "bf16" {
                fmt_bits_value(&n, fmt_nearest_bits(&n, r))
            } else {
                r
            };
            return Ok(Val::F(r));
        }
        if op == "remainder" {
            let r = if n == "f32" {
                ((x as f32) % (y as f32)) as f64
            } else {
                x % y
            };
            return Ok(Val::F(r));
        }
        let r = if n == "f32" {
            let (x32, y32) = (x as f32, y as f32);
            let r32 = match op {
                "+" => x32 + y32,
                "-" => x32 - y32,
                "*" => x32 * y32,
                "/" => x32 / y32,
                "fma" => x32.mul_add(y32, 0.0),
                "min" => x32.min(y32),
                "max" => x32.max(y32),
                _ => return Err(format!("float op {op}")),
            };
            r32 as f64
        } else {
            match op {
                "+" => x + y,
                "-" => x - y,
                "*" => x * y,
                "/" => x / y,
                "fma" => x.mul_add(y, 0.0),
                "min" => x.min(y),
                "max" => x.max(y),
                _ => return Err(format!("float op {op}")),
            }
        };
        if op == "fma" {
            // three operands are folded by the caller through BinOp("fma") on (a*b)+c
            // shapes handled at the call site; here a is the product accumulator form.
        }
        let r = if n == "f16" || n == "bf16" {
            fmt_bits_value(&n, fmt_nearest_bits(&n, r))
        } else {
            r
        };
        return Ok(Val::F(r));
    }
    let w = width_of(p, &t).unwrap_or(64);
    let signed = signed_of(&t);
    let (x, y) = (as_int(a).map_err(|_| format!("integer expected in binop {op} on {}: a={}", show(ty), val_kind(a)))?, as_int(b).map_err(|_| format!("integer expected in binop {op} on {}: b={}", show(ty), val_kind(b)))?);
    let (base, mode): (&str, &str) = if op.len() > 1 && op.ends_with('|') {
        (&op[..op.len() - 1], "sat")
    } else if op.len() > 1 && op.ends_with('%') {
        (&op[..op.len() - 1], "wrap")
    } else if op.len() > 1 && op.ends_with('?') {
        (&op[..op.len() - 1], "exact")
    } else {
        (op, "exact")
    };
    let raw: i128 = match base {
        "+" => x.wrapping_add(y),
        "-" => x.wrapping_sub(y),
        "*" => x.wrapping_mul(y),
        "/" => {
            if y == 0 {
                return Err("division by zero in reference".to_string());
            }
            x / y
        }
        "%" => {
            if y == 0 {
                return Err("remainder by zero in reference".to_string());
            }
            x % y
        }
        "<<" => {
            if y < 0 || y >= w as i128 {
                return Err("shift count out of range in reference".to_string());
            }
            x << (y as u32)
        }
        ">>" => {
            if y < 0 || y >= w as i128 {
                return Err("shift count out of range in reference".to_string());
            }
            let ux = mask_width(x, w, false);
            if signed { x >> (y as u32) } else { (ux >> (y as u32)) as i128 }
        }
        "&" => x & y,
        "|" => x | y,
        "^" => x ^ y,
        "min" => x.min(y),
        "max" => x.max(y),
        _ => return Err(format!("integer op {op}")),
    };
    let _ = mode;
    let out = if op.ends_with('|') {
        // Saturate to the type range.
        if signed {
            let lo = if w >= 127 { i128::MIN } else { -(1i128 << (w - 1)) };
            let hi = if w >= 127 { i128::MAX } else { (1i128 << (w - 1)) - 1 };
            raw.clamp(lo, hi)
        } else {
            let hi: i128 = if w >= 127 { i128::MAX } else { (1i128 << w) - 1 };
            raw.clamp(0, hi)
        }
    } else {
        mask_width(raw, w, signed)
    };
    Ok(Val::I(out))
}

fn cmpop(op: &str, a: &Val, b: &Val, ty: &Ty) -> Result<Val, String> {
    let t = unwrap_ty(ty);
    if is_float(&tname(&t)) {
        let (x, y) = (as_float(a)?, as_float(b)?);
        let r = match op {
            "==" => x == y,
            "!=" => x != y,
            "<" => x < y,
            "<=" => x <= y,
            ">" => x > y,
            _ => x >= y,
        };
        return Ok(Val::I(if r { 1 } else { 0 }));
    }
    let (x, y) = (as_int(a).map_err(|_| format!("integer expected in cmp {op}"))?, as_int(b).map_err(|_| format!("integer expected in cmp {op}"))?);
    let r = match op {
        "==" => x == y,
        "!=" => x != y,
        "<" => x < y,
        "<=" => x <= y,
        ">" => x > y,
        _ => x >= y,
    };
    Ok(Val::I(if r { 1 } else { 0 }))
}

impl<'a> Interp<'a> {
    fn new(p: &'a Prog) -> Interp<'a> {
        Interp { p, bufs: vec![], buf_elem: vec![], programs: HashMap::new(), appenders: HashMap::new(), grid_carry: None, grid_carry_ty: None, steps: 0 }
    }

    fn program(&mut self, decl: usize, bind_key: &str, bind: &HashMap<String, Ty>) -> Result<Arc<Vec<Instr>>, String> {
        let key = (decl, bind_key.to_string());
        if let Some(c) = self.programs.get(&key) {
            return Ok(c.clone());
        }
        let body = self.p.d(decl).body.clone().ok_or_else(|| format!("function {} has no body", self.p.d(decl).name))?;
        let mut comp = Compiler { p: self.p, counter: 0, loops: vec![], decl };
        let mut code = vec![Instr::MarkScope];
        comp.block(&mut code, &body)?;
        code.push(Instr::PopScope);
        code.push(Instr::EndFrame);
        let _ = bind;
        let rc = Arc::new(code);
        self.programs.insert(key, rc.clone());
        Ok(rc)
    }

    fn new_buf(&mut self, data: Vec<u8>, elem: Ty) -> usize {
        self.bufs.push(data);
        self.buf_elem.push(elem);
        self.bufs.len() - 1
    }

    fn elem_at(&self, buf: usize, byte_off: usize, ty: &Ty) -> Result<Val, String> {
        let sz = elem_size(self.p, ty).unwrap_or(8);
        let data = &self.bufs[buf];
        if byte_off + sz > data.len() {
            return Err("index out of bounds in reference".to_string());
        }
        val_from_bytes(self.p, &data[byte_off..byte_off + sz], ty)
    }

    fn store_at(&mut self, buf: usize, byte_off: usize, ty: &Ty, v: &Val) -> Result<(), String> {
        let bytes = val_bytes(self.p, v, ty)?;
        let data = &mut self.bufs[buf];
        if byte_off + bytes.len() > data.len() {
            return Err("store out of bounds in reference".to_string());
        }
        data[byte_off..byte_off + bytes.len()].copy_from_slice(&bytes);
        Ok(())
    }

    fn run_pure(&mut self, decl: usize, args: Vec<Val>, nums: &LaneNums) -> Result<Val, String> {
        let sig = self.p.d(decl).sig.clone().ok_or_else(|| "combine signature".to_string())?;
        let code = {
            let mut comp = Compiler { p: self.p, counter: 0, loops: vec![], decl };
            let body = self.p.d(decl).body.clone().ok_or_else(|| "combine body".to_string())?;
            let mut code = vec![Instr::MarkScope];
            comp.block(&mut code, &body)?;
            code.push(Instr::PopScope);
            code.push(Instr::EndFrame);
            Arc::new(code)
        };
        let mut lane = LaneSt {
            frames: vec![Frame { code, pc: 0, scopes: vec![HashMap::new()], hidden: HashMap::new(), is_kernel: false, is_defer: false, defers: vec![], pending: None, stack_base: 0 }],
            stack: vec![],
            done: false,
            fail: false,
            nums: Arc::new(nums.clone()),
            parked: None,
            last: String::new(),
        };
        for ((pn, _), a) in sig.0.iter().zip(args.into_iter()) {
            lane.frames[0].scopes[0].insert(pn.to_string(), a);
        }
        for (w, nm) in [(0u8, "lane"), (1, "group"), (2, "subgroup"), (3, "grid")] {
            lane.frames[0].scopes[0].insert(nm.to_string(), Val::Lane { nums: Arc::new(nums.clone()), which: w });
            lane.frames[0].scopes[0].insert(format!("${nm}"), Val::Lane { nums: Arc::new(nums.clone()), which: w });
        }
        let mut bctx = BlockCtx { mem_site: HashMap::new(), pending_copies: vec![] };
        loop {
            self.steps += 1;
            if self.steps > 50_000_000 {
                return Err("reference step limit".to_string());
            }
            match self.step(&mut lane, &mut bctx).map_err(|e| format!("{}: {e}", lane.last))? {
                Flow::Continue => {}
                Flow::LaneDone => break,
                Flow::Parked => return Err("collective inside a combining function".to_string()),
            }
        }
        if lane.fail {
            return Err("combining function failed in reference".to_string());
        }
        Ok(lane.stack.pop().unwrap_or(Val::I(0)))
    }

    fn frame_exit(&mut self, lane: &mut LaneSt, ret: Option<Val>) -> Result<Flow, String> {
        let mut ret = ret;
        loop {
            let top = lane.frames.last_mut().ok_or_else(|| "frame underflow".to_string())?;
            if let Some(defer_code) = top.defers.pop() {
                top.pending = Some(ret.clone());
                let scopes = std::mem::take(&mut top.scopes);
                let hidden = std::mem::take(&mut top.hidden);
                let stack_base = lane.stack.len();
                lane.frames.push(Frame { code: defer_code, pc: 0, scopes, hidden, is_kernel: false, is_defer: true, defers: vec![], pending: None, stack_base });
                return Ok(Flow::Continue);
            }
            let frame = lane.frames.pop().unwrap();
            if frame.is_kernel {
                lane.done = true;
                return Ok(Flow::LaneDone);
            }
            if frame.is_defer {
                let parent = lane.frames.last_mut().ok_or_else(|| "defer without parent".to_string())?;
                parent.scopes = frame.scopes;
                parent.hidden = frame.hidden;
                ret = parent.pending.take().unwrap_or(None);
                continue;
            }
            match ret {
                Some(v) => lane.stack.push(v),
                None => lane.stack.push(Val::I(0)),
            }
            return Ok(Flow::Continue);
        }
    }

    fn step(&mut self, lane: &mut LaneSt, bctx: &mut BlockCtx) -> Result<Flow, String> {
        // Execute until the lane parks at a collective, finishes, or fails out.
        loop {
            self.steps += 1;
            if self.steps > 50_000_000 {
                return Err("reference step limit".to_string());
            }
            let Some(frame) = lane.frames.last_mut() else {
                lane.done = true;
                return Ok(Flow::LaneDone);
            };
            if frame.pc >= frame.code.len() {
                match self.frame_exit(lane, None)? {
                    Flow::LaneDone => return Ok(Flow::LaneDone),
                    _ => continue,
                }
            }
            let instr = frame.code[frame.pc].clone();
            lane.last = instr_name(&instr).to_string();
            frame.pc += 1;
            match instr {
                Instr::NoRef(why) => return Err(why),
                Instr::Const(v) => lane.stack.push(v),
                Instr::LoadLocal(name) => {
                    let frame = lane.frames.last_mut().unwrap();
                    let mut found = None;
                    for sc in frame.scopes.iter().rev() {
                        if let Some(v) = sc.get(&name) {
                            found = Some(v.clone());
                            break;
                        }
                    }
                    let v = match found {
                        Some(v) => v,
                        None => {
                            // A module constant by name.
                            let mut seen = vec![];
                            let cv = self.p.decls_all().iter().find(|d| &*d.kind == "const" && &*d.name == name).and_then(|d| d.val.as_ref()).and_then(|e| const_int(self.p, e, &mut seen));
                            match cv {
                                Some(n) => Val::I(n),
                                None => return Err(format!("unbound local {name} in reference")),
                            }
                        }
                    };
                    lane.stack.push(v);
                }
                Instr::StoreLocal(name) => {
                    let v = lane.stack.pop().ok_or_else(|| "store underflow".to_string())?;
                    let frame = lane.frames.last_mut().unwrap();
                    let at = frame.scopes.iter().rposition(|s| s.contains_key(&name)).unwrap_or(frame.scopes.len() - 1);
                    frame.scopes[at].insert(name, v);
                }
                Instr::LoadHidden(name) => {
                    let v = lane.frames.last_mut().unwrap().hidden.get(&name).cloned().unwrap_or(Val::I(0));
                    lane.stack.push(v);
                }
                Instr::StoreHidden(name) => {
                    let v = lane.stack.pop().ok_or_else(|| "store hidden underflow".to_string())?;
                    lane.frames.last_mut().unwrap().hidden.insert(name, v);
                }
                Instr::MarkScope => lane.frames.last_mut().unwrap().scopes.push(HashMap::new()),
                Instr::PopScope => {
                    lane.frames.last_mut().unwrap().scopes.pop();
                }
                Instr::Pop => {
                    lane.stack.pop();
                }
                Instr::PushDefer(code) => {
                    lane.frames.last_mut().unwrap().defers.push(code);
                }
                Instr::BinOp(op, ty) => {
                    let b = lane.stack.pop().ok_or_else(|| "binop underflow".to_string())?;
                    let a = lane.stack.pop().ok_or_else(|| "binop underflow".to_string())?;
                    if op == "fma" || op.starts_with("fma:") {
                        let c = lane.stack.pop().ok_or_else(|| "fma underflow".to_string())?;
                        let mode = op.strip_prefix("fma:").unwrap_or("nearest");
                        let r = binop_fma_mode(self.p, &c, &a, &b, &ty, mode)?;
                        lane.stack.push(r);
                    } else if matches!((&a, &b), (Val::Buf(..), Val::Buf(..))) && tname(&ty) == "tile" {
                        let r = self.tile_binop(&op, &a, &b, &ty)?;
                        lane.stack.push(r);
                    } else {
                        let r = binop(self.p, &op, &a, &b, &ty)?;
                        lane.stack.push(r);
                    }
                }
                Instr::CmpOp(op, ty) => {
                    let b = lane.stack.pop().ok_or_else(|| "cmp underflow".to_string())?;
                    let a = lane.stack.pop().ok_or_else(|| "cmp underflow".to_string())?;
                    lane.stack.push(cmpop(&op, &a, &b, &ty)?);
                }
                Instr::UnOp(op, ty) => {
                    let a = lane.stack.pop().ok_or_else(|| "unop underflow".to_string())?;
                    let fmt_name = tname(&unwrap_ty(&ty));
                    let r = if let Some(m) = op.strip_prefix("sqrt:") {
                        let x = as_float(&a)?;
                        Val::F(directed_sqrt(x, &fmt_name, m))
                    } else if op == "sqrt" {
                        let x = as_float(&a)?;
                        Val::F(fmt_bits_value(&fmt_name, fmt_nearest_bits(&fmt_name, x.sqrt())))
                    } else if op == "is_nan" {
                        match &a {
                            Val::F(x) => Val::I(if x.is_nan() { 1 } else { 0 }),
                            _ => Val::I(0),
                        }
                    } else if op == "saturate" {
                        match &a {
                            Val::F(x) => {
                                if is_float(&fmt_name) {
                                    if x.is_nan() {
                                        Val::F(0.0)
                                    } else {
                                        let mx = fmt_bits_value(&fmt_name, fmt_nearest_bits(&fmt_name, f64::INFINITY)).abs();
                                        let _ = mx;
                                        let lim = match fmt_name.as_str() {
                                            "f16" => 65504.0,
                                            "bf16" => 3.38953139e38,
                                            "f32" => 3.40282347e38,
                                            _ => f64::MAX,
                                        };
                                        Val::F(x.clamp(-lim, lim))
                                    }
                                } else {
                                    convert_val(self.p, &a, &ty)?
                                }
                            }
                            Val::I(_) => convert_val(self.p, &a, &ty)?,
                            _ => convert_val(self.p, &a, &ty)?,
                        }
                    } else if let Some(m) = op.strip_prefix("round_to_int:") {
                        let x = as_float(&a)?;
                        let v = if m == "nearest" {
                            x.round_ties_even()
                        } else if m == "up" {
                            x.ceil()
                        } else if m == "down" {
                            x.floor()
                        } else {
                            x.trunc()
                        };
                        convert_val(self.p, &Val::F(v), &ty)?
                    } else if let Some(m) = op.strip_prefix("round_to:") {
                        match &a {
                            Val::F(x) => Val::F(directed_round(*x, &fmt_name, m)),
                            Val::I(x) => {
                                let q = directed_f64(*x as f64, 0.0, "+", m);
                                let _ = q;
                                Val::F(directed_round(*x as f64, &fmt_name, m))
                            }
                            _ => convert_val(self.p, &a, &ty)?,
                        }
                    } else if let Some(m) = op.strip_prefix("to_integer:") {
                        let x = as_float(&a)?;
                        let w = width_of(self.p, &ty).unwrap_or(64);
                        let signed = signed_of(&ty);
                        let v = if m == "nearest" {
                            x.round_ties_even()
                        } else if m == "up" {
                            x.ceil()
                        } else if m == "down" {
                            x.floor()
                        } else {
                            x.trunc()
                        };
                        let out = if x.is_nan() || !v.is_finite() {
                            None
                        } else {
                            let n = v as i128;
                            let (lo, hi) = if signed {
                                if w >= 127 {
                                    (i128::MIN, i128::MAX)
                                } else {
                                    (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
                                }
                            } else if w >= 127 {
                                (0, i128::MAX)
                            } else {
                                (0, (1i128 << w) - 1)
                            };
                            // A finite v beyond i128 saturates in the cast
                            // above; the range test on v itself decides.
                            let vf = v;
                            let inr = if signed {
                                vf >= lo as f64 && vf < -lo as f64
                            } else {
                                vf >= 0.0 && (w >= 127 || vf < 2f64.powi(w as i32))
                            };
                            let _ = (n, hi);
                            if inr {
                                Some(n)
                            } else {
                                None
                            }
                        };
                        match out {
                            Some(n) => Val::I(mask_width(n, w, signed)),
                            None => {
                                lane.fail = true;
                                Val::I(0)
                            }
                        }
                    } else if op == "reciprocal" {
                        let x = as_float(&a)?;
                        Val::F(fmt_bits_value(&fmt_name, fmt_nearest_bits(&fmt_name, 1.0 / x)))
                    } else if op == "reciprocal_sqrt" {
                        let x = as_float(&a)?;
                        Val::F(fmt_bits_value(&fmt_name, fmt_nearest_bits(&fmt_name, 1.0 / x.sqrt())))
                    } else if matches!(op.as_str(), "sin" | "cos" | "exp" | "log" | "log2" | "tan" | "exp2" | "tanh" | "arc_sine" | "arc_cosine" | "arc_tangent" | "log10" | "exp_less_one" | "log_one_plus") {
                        let x = as_float(&a)?;
                        let r = match op.as_str() {
                            "sin" => x.sin(),
                            "cos" => x.cos(),
                            "exp" => x.exp(),
                            "log" => x.ln(),
                            "log2" => x.log2(),
                            "tan" => x.tan(),
                            "exp2" => x.exp2(),
                            "tanh" => x.tanh(),
                            "arc_sine" => x.asin(),
                            "arc_cosine" => x.acos(),
                            "arc_tangent" => x.atan(),
                            "log10" => x.log10(),
                            "exp_less_one" => x.exp_m1(),
                            _ => x.ln_1p(),
                        };
                        Val::F(fmt_bits_value(&fmt_name, fmt_nearest_bits(&fmt_name, r)))
                    } else { match op.as_str() {
                        "!" => Val::I(if as_int(&a)? == 0 { 1 } else { 0 }),
                        "~" => Val::I(mask_width(!as_int(&a)?, width_of(self.p, &ty).unwrap_or(64), signed_of(&ty))),
                        "-" => match &a {
                            Val::F(x) => Val::F(-x),
                            _ => Val::I(mask_width(-as_int(&a)?, width_of(self.p, &ty).unwrap_or(64), signed_of(&ty))),
                        },
                        "abs" => match &a {
                            Val::F(x) => Val::F(x.abs()),
                            _ => {
                                let x = as_int(&a)?;
                                let w = width_of(self.p, &ty).unwrap_or(64);
                                Val::I(mask_width(x.saturating_abs(), w, signed_of(&ty)))
                            }
                        }
                        _ => return Err(format!("unary op {op} in reference")),
                    } };
                    lane.stack.push(r);
                }
                Instr::Convert(ty) => {
                    let a = lane.stack.pop().ok_or_else(|| "convert underflow".to_string())?;
                    lane.stack.push(convert_val(self.p, &a, &ty)?);
                }
                Instr::Select => {
                    let b = lane.stack.pop().ok_or_else(|| "select underflow".to_string())?;
                    let a = lane.stack.pop().ok_or_else(|| "select underflow".to_string())?;
                    let c = lane.stack.pop().ok_or_else(|| "select underflow".to_string())?;
                    lane.stack.push(if as_int(&c)? != 0 { a } else { b });
                }
                Instr::LoadElem(ty) => {
                    let idx = lane.stack.pop().ok_or_else(|| "load underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "load underflow".to_string())?;
                    let v = self.load_elem(&h, as_int(&idx)?, &ty)?;
                    lane.stack.push(v);
                }
                Instr::StoreElem(ty) => {
                    let v = lane.stack.pop().ok_or_else(|| "store underflow".to_string())?;
                    let idx = lane.stack.pop().ok_or_else(|| "store underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "store underflow".to_string())?;
                    self.store_elem(&h, as_int(&idx)?, &ty, &v)?;
                }
                Instr::LoadField(off, ty) => {
                    let h = lane.stack.pop().ok_or_else(|| "field underflow".to_string())?;
                    let v = self.load_field(&h, off, &ty)?;
                    lane.stack.push(v);
                }
                Instr::StoreField(off, ty) => {
                    let v = lane.stack.pop().ok_or_else(|| "field store underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "field store underflow".to_string())?;
                    self.store_field(&h, off, &ty, &v)?;
                }
                Instr::LaneField(field, _ty) => {
                    let h = lane.stack.pop().ok_or_else(|| "lane field underflow".to_string())?;
                    let v = match &h {
                        Val::Lane { nums, which } => lane_field(nums, *which, &field)?,
                        _ => return Err("lane field of a non-lane value".to_string()),
                    };
                    lane.stack.push(Val::I(v));
                }
                Instr::RankField(is_bucket) => {
                    let h = lane.stack.pop().ok_or_else(|| "rank underflow".to_string())?;
                    match h {
                        Val::Rank { count, bucket } => lane.stack.push(Val::I(if is_bucket { bucket } else { count })),
                        _ => return Err("rank field of a non-rank value".to_string()),
                    }
                }
                Instr::LenOf(_ty) => {
                    let h = lane.stack.pop().ok_or_else(|| "len underflow".to_string())?;
                    let n = match &h {
                        Val::Slice { len, .. } => *len as i128,
                        Val::View { extents, .. } => extents.iter().product::<u64>() as i128,
                        Val::Buf(id, _) => {
                            let et = self.buf_elem.get(*id).cloned();
                            let esz = et.as_ref().and_then(|t| elem_size(self.p, t)).unwrap_or(8).max(1);
                            (self.bufs[*id].len() / esz) as i128
                        }
                        _ => return Err("len of a non-slice in reference".to_string()),
                    };
                    lane.stack.push(Val::I(n));
                }
                Instr::ExtentAt(i) => {
                    let h = lane.stack.pop().ok_or_else(|| "extents underflow".to_string())?;
                    match h {
                        Val::View { extents, .. } => lane.stack.push(Val::I(*extents.get(i).ok_or_else(|| "extent index".to_string())? as i128)),
                        _ => return Err("extents of a non-view in reference".to_string()),
                    }
                }
                Instr::ExtentAtDyn => {
                    let ix = lane.stack.pop().ok_or_else(|| "extents underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "extents underflow".to_string())?;
                    match h {
                        Val::View { extents, .. } => lane.stack.push(Val::I(*extents.get(as_int(&ix)? as usize).ok_or_else(|| "extent index".to_string())? as i128)),
                        _ => return Err("extents of a non-view in reference".to_string()),
                    }
                }
                Instr::MakeRecord(bytes) => {
                    let id = self.new_buf(vec![0u8; bytes], Arc::new(Tk::Any));
                    lane.stack.push(Val::Buf(id, 0));
                }
                Instr::MakeClosure(decl, key, names) => {
                    let mut env = vec![];
                    let frame = lane.frames.last().ok_or_else(|| "closure outside a frame".to_string())?;
                    for n in names.iter() {
                        let found = frame.scopes.iter().rev().find_map(|s| s.get(n).cloned());
                        if let Some(v) = found {
                            env.push((n.clone(), v));
                        }
                    }
                    lane.stack.push(Val::Closure { decl, key: key.clone(), env });
                }
                Instr::CallClosure(nargs) => {
                    let callee = lane.stack.pop().ok_or_else(|| "closure callee underflow".to_string())?;
                    let (decl, key, mut scope) = match &callee {
                        Val::Closure { decl, key, env } => (*decl, key.clone(), env.clone().into_iter().collect::<HashMap<_, _>>()),
                        Val::Func { decl } => (*decl, String::new(), HashMap::new()),
                        _ => return Err("call of a non-function value in reference".to_string()),
                    };
                    let mut args = vec![];
                    for _ in 0..nargs {
                        args.push(lane.stack.pop().ok_or_else(|| "closure args underflow".to_string())?);
                    }
                    args.reverse();
                    let code = self.program(decl, &key, &HashMap::new())?;
                    for w in 0..4u8 {
                        let nm = ["lane", "group", "subgroup", "grid"][w as usize];
                        scope.insert(nm.to_string(), Val::Lane { nums: lane.nums.clone(), which: w });
                        scope.insert(format!("${nm}"), Val::Lane { nums: lane.nums.clone(), which: w });
                    }
                    let params: Vec<String> = self.p.d(decl).sig.as_ref().map(|s| s.0.iter().map(|x| x.0.to_string()).collect()).unwrap_or_default();
                    for (pn, a) in params.iter().zip(args.into_iter()) {
                        scope.insert(pn.clone(), a);
                    }
                    let stack_base = lane.stack.len();
                    lane.frames.push(Frame { code, pc: 0, scopes: vec![scope], hidden: HashMap::new(), is_kernel: false, is_defer: false, defers: vec![], pending: None, stack_base });
                }
                Instr::MakeArray(et, count) => {
                    let mut vals = vec![];
                    for _ in 0..count {
                        vals.push(lane.stack.pop().ok_or_else(|| "array literal underflow".to_string())?);
                    }
                    vals.reverse();
                    let mut data = vec![];
                    for v in &vals {
                        data.extend(val_bytes(self.p, v, &et)?);
                    }
                    let id = self.new_buf(data, et.clone());
                    lane.stack.push(Val::Buf(id, 0));
                }
                Instr::SlicePart(elem_ty) => {
                    let incl = lane.stack.pop().ok_or_else(|| "slice part underflow".to_string())?;
                    let hi = as_int(&lane.stack.pop().ok_or_else(|| "slice part underflow".to_string())?)?;
                    let lo = as_int(&lane.stack.pop().ok_or_else(|| "slice part underflow".to_string())?)?;
                    let h = lane.stack.pop().ok_or_else(|| "slice part underflow".to_string())?;
                    let end = hi + if as_int(&incl)? != 0 { 1 } else { 0 };
                    if end < lo || lo < 0 {
                        return Err("slice part out of range in reference".to_string());
                    }
                    let v = match h {
                        Val::Slice { buf, off, len, .. } => {
                            if end as usize > len {
                                return Err("slice part out of bounds in reference".to_string());
                            }
                            Val::Slice { buf, off: off + lo as usize, len: (end - lo) as usize, elem: elem_ty }
                        }
                        Val::Buf(id, base) => {
                            let esz = elem_size(self.p, &elem_ty).unwrap_or(8).max(1);
                            if base % esz != 0 {
                                return Err("slice of a misaligned buffer in reference".to_string());
                            }
                            Val::Slice { buf: id, off: base / esz + lo as usize, len: (end - lo) as usize, elem: elem_ty }
                        }
                        _ => return Err("slice part of a non-slice in reference".to_string()),
                    };
                    lane.stack.push(v);
                }
                Instr::ViewPart(dims) => {
                    let mut los = vec![0i128; dims];
                    let mut his = vec![0i128; dims];
                    for d in (0..dims).rev() {
                        his[d] = as_int(&lane.stack.pop().ok_or_else(|| "view part underflow".to_string())?)?;
                        los[d] = as_int(&lane.stack.pop().ok_or_else(|| "view part underflow".to_string())?)?;
                    }
                    let h = lane.stack.pop().ok_or_else(|| "view part underflow".to_string())?;
                    match h {
                        Val::View { buf, off, extents, strides, elem } => {
                            let mut flat: usize = off;
                            for d in 0..dims {
                                if los[d] < 0 || his[d] < los[d] || his[d] as usize > extents[d] as usize {
                                    return Err("view part out of bounds in reference".to_string());
                                }
                                flat += los[d] as usize * strides[d] as usize;
                            }
                            let new_ext: Vec<u64> = (0..dims).map(|d| (his[d] - los[d]) as u64).collect();
                            lane.stack.push(Val::View { buf, off: flat, extents: new_ext, strides, elem });
                        }
                        _ => return Err("view part of a non-view in reference".to_string()),
                    }
                }
                Instr::ViewFlat(dims) => {
                    let mut idxs = vec![0i128; dims];
                    for d in (0..dims).rev() {
                        idxs[d] = as_int(&lane.stack.pop().ok_or_else(|| "view flat underflow".to_string())?)?;
                    }
                    let h = lane.stack.pop().ok_or_else(|| "view flat underflow".to_string())?;
                    match &h {
                        Val::View { strides, .. } => {
                            let strides = strides.clone();
                            let mut flat: i128 = 0;
                            for d in 0..dims {
                                flat += idxs[d] * strides[d] as i128;
                            }
                            lane.stack.push(h);
                            lane.stack.push(Val::I(flat));
                        }
                        _ => return Err("view index of a non-view in reference".to_string()),
                    }
                }
                Instr::JumpIfFalse(t) => {
                    let c = lane.stack.pop().ok_or_else(|| "jump cond underflow".to_string())?;
                    if as_int(&c)? == 0 {
                        lane.frames.last_mut().unwrap().pc = t;
                    }
                }
                Instr::JumpIfTrue(t) => {
                    let c = lane.stack.pop().ok_or_else(|| "jump cond underflow".to_string())?;
                    if as_int(&c)? != 0 {
                        lane.frames.last_mut().unwrap().pc = t;
                    }
                }
                Instr::Jump(t) => {
                    lane.frames.last_mut().unwrap().pc = t;
                }
                Instr::JumpIfFail(t) => {
                    if lane.fail {
                        lane.fail = false;
                        let base = lane.frames.last_mut().unwrap().stack_base;
                        lane.stack.truncate(base);
                        lane.frames.last_mut().unwrap().pc = t;
                    }
                }
                Instr::FailPropagate => {
                    if lane.fail {
                        match self.frame_exit(lane, None)? {
                            Flow::LaneDone => return Ok(Flow::LaneDone),
                            _ => {
                                // keep fail set for the caller frame
                                lane.fail = true;
                            }
                        }
                    }
                }
                Instr::FailExit => {
                    lane.done = true;
                    return Ok(Flow::LaneDone);
                }
                Instr::CallHelper(decl, params, _key, consts) => {
                    let mut args = vec![];
                    for _ in 0..params.len() {
                        args.push(lane.stack.pop().ok_or_else(|| "call args underflow".to_string())?);
                    }
                    args.reverse();
                    let code = self.program(decl, &_key, &HashMap::new())?;
                    let mut scope: HashMap<String, Val> = HashMap::new();
                    // Lane consts first: a parameter named `group` must shadow them.
                    for w in 0..4u8 {
                        let nm = ["lane", "group", "subgroup", "grid"][w as usize];
                        scope.insert(nm.to_string(), Val::Lane { nums: lane.nums.clone(), which: w });
                        scope.insert(format!("${nm}"), Val::Lane { nums: lane.nums.clone(), which: w });
                    }
                    for (cn, cv) in &consts {
                        scope.insert(cn.clone(), Val::I(*cv));
                    }
                    for (pn, a) in params.iter().zip(args.into_iter()) {
                        scope.insert(pn.clone(), a);
                    }
                    let stack_base = lane.stack.len();
                    lane.frames.push(Frame { code, pc: 0, scopes: vec![scope], hidden: HashMap::new(), is_kernel: false, is_defer: false, defers: vec![], pending: None, stack_base });
                }
                Instr::ReturnVal => {
                    let v = lane.stack.pop();
                    match self.frame_exit(lane, v)? {
                        Flow::LaneDone => return Ok(Flow::LaneDone),
                        _ => {}
                    }
                }
                Instr::ReturnUnit | Instr::EndFrame => {
                    match self.frame_exit(lane, None)? {
                        Flow::LaneDone => return Ok(Flow::LaneDone),
                        _ => {}
                    }
                }
                Instr::Collect(kind, ty, subgroup) => {
                    let nops = match &kind {
                        CollectKind::Broadcast | CollectKind::Shuffle | CollectKind::Rotate => 2,
                        _ => 1,
                    };
                    let mut operands = vec![];
                    for _ in 0..nops {
                        operands.push(lane.stack.pop().ok_or_else(|| "collective operands underflow".to_string())?);
                    }
                    operands.reverse();
                    let key = if subgroup { lane.nums.sub_index } else { 0 };
                    lane.parked = Some(Parked { kind, key, operands, elem_ty: ty, copy_wait: false });
                    let _ = ty;
                    return Ok(Flow::Parked);
                }
                Instr::Barrier(subgroup) => {
                    let key = if subgroup { lane.nums.sub_index } else { 0 };
                    lane.parked = Some(Parked { kind: CollectKind::Barrier, key, operands: vec![], elem_ty: I64TY(), copy_wait: false });
                    return Ok(Flow::Parked);
                }
                Instr::GroupMemory(et, n, site) => {
                    let code_ptr = Arc::as_ptr(&lane.frames.last().unwrap().code) as usize;
                    let key = (site, code_ptr);
                    let id = match bctx.mem_site.get(&key) {
                        Some(id) => *id,
                        None => {
                            let sz = elem_size(self.p, &et).unwrap_or(8);
                            let id = self.new_buf(vec![0u8; n as usize * sz.max(1)], et.clone());
                            bctx.mem_site.insert(key, id);
                            id
                        }
                    };
                    lane.stack.push(Val::Buf(id, 0));
                }
                Instr::CopyStart => {
                    let dst = lane.stack.pop().ok_or_else(|| "copy dst".to_string())?;
                    let src = lane.stack.pop().ok_or_else(|| "copy src".to_string())?;
                    let (sbuf, soff, slen, selem) = match &src {
                        Val::Slice { buf, off, len, elem } => (*buf, *off, *len, elem.clone()),
                        Val::Buf(_, _) => return Err("copy source is a whole buffer in reference".to_string()),
                        _ => return Err("copy source is not a slice in reference".to_string()),
                    };
                    let (dbuf, doff) = match &dst {
                        Val::Slice { buf, off, .. } => (*buf, *off),
                        Val::Buf(id, base) => (*id, *base),
                        _ => return Err("copy target is not a slice in reference".to_string()),
                    };
                    let esz = elem_size(self.p, &selem).unwrap_or(8).max(1);
                    let n = match &dst {
                        Val::Slice { len, .. } => (*len).min(slen),
                        _ => slen,
                    };
                    if soff * esz + n * esz > self.bufs[sbuf].len() {
                        return Err(format!("copy snapshot out of bounds in reference (off {soff} n {n} esz {esz} buflen {})", self.bufs[sbuf].len()));
                    }
                    let snap: Vec<u8> = self.bufs[sbuf][soff * esz..soff * esz + n * esz].to_vec();
                    bctx.pending_copies.push((dbuf, doff * esz, snap));
                    lane.stack.push(Val::I(0));
                }
                Instr::CopyWait => {
                    lane.parked = Some(Parked { kind: CollectKind::Barrier, key: 0, operands: vec![], elem_ty: I64TY(), copy_wait: true });
                    return Ok(Flow::Parked);
                }
                Instr::AtomicLoad(ty) => {
                    let idx = lane.stack.pop().ok_or_else(|| "atomic load underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "atomic load underflow".to_string())?;
                    let v = self.load_elem(&h, as_int(&idx)?, &ty)?;
                    lane.stack.push(v);
                }
                Instr::AtomicStore(ty) => {
                    let v = lane.stack.pop().ok_or_else(|| "atomic store underflow".to_string())?;
                    let idx = lane.stack.pop().ok_or_else(|| "atomic store underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "atomic store underflow".to_string())?;
                    self.store_elem(&h, as_int(&idx)?, &ty, &v)?;
                    lane.stack.push(Val::I(0));
                }
                Instr::AtomicAdd(ty) => {
                    let d = lane.stack.pop().ok_or_else(|| "atomic add underflow".to_string())?;
                    let idx = lane.stack.pop().ok_or_else(|| "atomic add underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "atomic add underflow".to_string())?;
                    let old = self.load_elem(&h, as_int(&idx)?, &ty)?;
                    let newv = binop(self.p, "+", &old, &d, &ty)?;
                    self.store_elem(&h, as_int(&idx)?, &ty, &newv)?;
                    lane.stack.push(old);
                }
                Instr::AppenderReserve(_in_order) => {
                    let count = lane.stack.pop().ok_or_else(|| "reserve underflow".to_string())?;
                    let app = lane.stack.pop().ok_or_else(|| "reserve underflow".to_string())?;
                    match app {
                        Val::Appender { buf, cap } => {
                            let cnt = as_int(&count)? as u64;
                            let len = *self.appenders.get(&buf).unwrap_or(&0);
                            if len + cnt > cap {
                                lane.fail = true;
                                lane.stack.push(Val::Slice { buf, off: len as usize, len: 0, elem: Arc::new(Tk::Any) });
                            } else {
                                self.appenders.insert(buf, len + cnt);
                                lane.stack.push(Val::Slice { buf, off: len as usize, len: cnt as usize, elem: Arc::new(Tk::Any) });
                            }
                        }
                        _ => return Err("reserve on a non-appender in reference".to_string()),
                    }
                }
                Instr::SlicePlace => {
                    let rank = lane.stack.pop().ok_or_else(|| "place underflow".to_string())?;
                    let block = lane.stack.pop().ok_or_else(|| "place underflow".to_string())?;
                    let offs = lane.stack.pop().ok_or_else(|| "place underflow".to_string())?;
                    let sl = lane.stack.pop().ok_or_else(|| "place underflow".to_string())?;
                    let (buf, blocks) = match &offs {
                        Val::Offsets { buf, blocks } => (*buf, *blocks),
                        _ => return Err("place without offsets in reference".to_string()),
                    };
                    let (sbuf, soff, slen, selem) = match &sl {
                        Val::Slice { buf, off, len, elem } => (*buf, *off, *len, elem.clone()),
                        _ => return Err("place receiver is not a slice in reference".to_string()),
                    };
                    let (cnt, _bkt) = match &rank {
                        Val::Rank { count, bucket } => (*count, *bucket),
                        _ => return Err("place rank is not a rank in reference".to_string()),
                    };
                    let bi = as_int(&block)? as usize;
                    if bi as u64 >= blocks {
                        lane.fail = true;
                        lane.stack.push(Val::Slice { buf: sbuf, off: soff, len: 1, elem: selem });
                    } else {
                        let base_bytes = self.bufs[buf].get(bi * 4..bi * 4 + 4).ok_or_else(|| "offsets read out of bounds in reference".to_string())?;
                        let base = u32::from_le_bytes(base_bytes.try_into().unwrap()) as i128;
                        let idx = base + cnt;
                        if idx < 0 || idx as usize >= slen {
                            lane.fail = true;
                            lane.stack.push(Val::Slice { buf: sbuf, off: soff, len: 1, elem: selem });
                        } else {
                            lane.stack.push(Val::Slice { buf: sbuf, off: soff + idx as usize, len: 1, elem: selem });
                        }
                    }
                }
                Instr::MatrixSize(key) => {
                    let v: i128 = std::env::var("SHAPE").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
                    let _ = key;
                    lane.stack.push(Val::I(v));
                }
                Instr::MatrixLoadOr(elem, rows, cols) => {
                    let fill = lane.stack.pop().ok_or_else(|| "load_or underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "load_or underflow".to_string())?;
                    let (buf, off, extents, strides, _ve) = match &h {
                        Val::View { buf, off, extents, strides, elem } => (*buf, *off, extents.clone(), strides.clone(), elem.clone()),
                        Val::Slice { buf, off, len, .. } => (*buf, *off, vec![*len as u64], vec![1], Arc::new(Tk::Any)),
                        _ => return Err("load_or source is not a view in reference".to_string()),
                    };
                    let esz = elem_size(self.p, &elem).unwrap_or(8).max(1);
                    let mut data = Vec::with_capacity(rows as usize * cols as usize * esz);
                    let fillb = val_bytes(self.p, &fill, &elem)?;
                    for i in 0..rows {
                        for j in 0..cols {
                            if !extents.is_empty() && i < extents[0] && j < if extents.len() > 1 { extents[1] } else { 0 } {
                                let flat = off + i as usize * (if strides.is_empty() { 1 } else { strides[0] as usize }) + j as usize * (if strides.len() > 1 { strides[1] as usize } else { 1 });
                                data.extend_from_slice(&self.bufs[buf][flat * esz..flat * esz + esz]);
                            } else {
                                data.extend_from_slice(&fillb[..esz]);
                            }
                        }
                    }
                    let id = self.new_buf(data, elem.clone());
                    lane.stack.push(Val::Buf(id, 0));
                }
                Instr::MatrixMultiplyAdd(aelem, belem, celem, rows, kk, cols) => {
                    let cbufv = lane.stack.pop().ok_or_else(|| "mma underflow".to_string())?;
                    let bbufv = lane.stack.pop().ok_or_else(|| "mma underflow".to_string())?;
                    let abufv = lane.stack.pop().ok_or_else(|| "mma underflow".to_string())?;
                    let (aid, _) = match abufv { Val::Buf(id, o) => (id, o), _ => return Err("mma a tile".to_string()) };
                    let (bid, _) = match bbufv { Val::Buf(id, o) => (id, o), _ => return Err("mma b tile".to_string()) };
                    let (cid, _) = match cbufv { Val::Buf(id, o) => (id, o), _ => return Err("mma c tile".to_string()) };
                    let is32 = tname(&celem) == "f32";
                    let asz = elem_size(self.p, &aelem).unwrap_or(8).max(1);
                    let bsz = elem_size(self.p, &belem).unwrap_or(8).max(1);
                    let csz = elem_size(self.p, &celem).unwrap_or(8).max(1);
                    for i in 0..rows {
                        for j in 0..cols {
                            let mut acc = self.elem_at(cid, (i * cols + j) as usize * csz, &celem)?;
                            for k in 0..kk {
                                let av = self.elem_at(aid, (i * kk + k) as usize * asz, &aelem)?;
                                let bv = self.elem_at(bid, (k * cols + j) as usize * bsz, &belem)?;

                                acc = if is32 {
                                    let (a32, b32, c32) = (as_float(&av)? as f32, as_float(&bv)? as f32, as_float(&acc)? as f32);
                                    Val::F(a32.mul_add(b32, c32) as f64)
                                } else {
                                    let (a64, b64, c64) = (as_float(&av)?, as_float(&bv)?, as_float(&acc)?);
                                    Val::F(a64.mul_add(b64, c64))
                                };
                            }
                            self.store_at(cid, (i * cols + j) as usize * csz, &celem, &acc)?;
                        }
                    }
                    lane.stack.push(Val::Buf(cid, 0));
                }
                Instr::MatrixRound(src_elem, elem, rows, cols) => {
                    let tilev = lane.stack.pop().ok_or_else(|| "round underflow".to_string())?;
                    let (tid, _) = match tilev { Val::Buf(id, o) => (id, o), _ => return Err("round tile".to_string()) };
                    let ssz = elem_size(self.p, &src_elem).unwrap_or(8).max(1);
                    let mut data = Vec::with_capacity((rows * cols) as usize * elem_size(self.p, &elem).unwrap_or(8).max(1));
                    for i in 0..(rows * cols) {
                        let v = self.elem_at(tid, i as usize * ssz, &src_elem)?;
                        data.extend(val_bytes(self.p, &convert_val(self.p, &v, &elem)?, &elem)?);
                    }
                    let id = self.new_buf(data, elem.clone());
                    lane.stack.push(Val::Buf(id, 0));
                }
                Instr::MatrixStore(elem, rows, cols) => {
                    let tile = lane.stack.pop().ok_or_else(|| "matrix store underflow".to_string())?;
                    let h = lane.stack.pop().ok_or_else(|| "matrix store underflow".to_string())?;
                    let (tid, _) = match tile { Val::Buf(id, o) => (id, o), _ => return Err("matrix store tile".to_string()) };
                    let (buf, off, extents, strides, velem) = match &h {
                        Val::View { buf, off, extents, strides, elem } => (*buf, *off, extents.clone(), strides.clone(), elem.clone()),
                        Val::Slice { buf, off, len, elem } => (*buf, *off, vec![*len as u64], vec![1], elem.clone()),
                        _ => return Err("matrix store target is not a view in reference".to_string()),
                    };
                    let _ = elem;
                    let tsz = elem_size(self.p, &elem).unwrap_or(8).max(1);
                    for i in 0..rows {
                        for j in 0..cols {
                            if i < extents[0] && j < if extents.len() > 1 { extents[1] } else { 0 } {
                                let tv = self.elem_at(tid, (i * cols + j) as usize * tsz, &elem)?;
                                let flat = off + i as usize * (if strides.is_empty() { 1 } else { strides[0] as usize }) + j as usize * (if strides.len() > 1 { strides[1] as usize } else { 1 });
                                self.store_at(buf, flat * elem_size(self.p, &velem).unwrap_or(8), &velem, &tv)?;
                            }
                        }
                    }
                    lane.stack.push(Val::I(0));
                }
            }
        }
    }

    fn tile_binop(&mut self, op: &str, a: &Val, b: &Val, ty: &Ty) -> Result<Val, String> {
        let pt = plain(ty);
        let (rows, cols) = tile_dims(self.p, &pt);
        let elem = targs(&pt).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
        let buf_of = |v: &Val| -> Result<(usize, usize), String> {
            match v {
                Val::Buf(id, base) => Ok((*id, *base)),
                _ => Err("tile binop on a non-tile in reference".to_string()),
            }
        };
        let (aid, abase) = buf_of(a)?;
        let (bid, bbase) = buf_of(b)?;
        let esz = elem_size(self.p, &elem).unwrap_or(8).max(1);
        let id = self.new_buf(vec![0u8; (rows * cols) as usize * esz], elem.clone());
        for n in 0..(rows * cols) as usize {
            let av = self.elem_at(aid, abase + n * esz, &elem)?;
            let bv = self.elem_at(bid, bbase + n * esz, &elem)?;
            let r = binop(self.p, op, &av, &bv, &elem)?;
            self.store_at(id, n * esz, &elem, &r)?;
        }
        Ok(Val::Buf(id, 0))
    }

    fn load_elem(&self, h: &Val, idx: i128, ty: &Ty) -> Result<Val, String> {
        let t = unwrap_ty(ty);
        let esz = elem_size(self.p, &t).unwrap_or(8).max(1);
        match h {
            Val::Slice { buf, off, len, .. } => {
                if idx < 0 || idx as usize >= *len {
                    return Err("index out of bounds in reference".to_string());
                }
                self.elem_at(*buf, (off + idx as usize) * esz, &t)
            }
            Val::View { buf, off, extents, .. } => {
                let total: usize = extents.iter().product::<u64>() as usize;
                if idx < 0 || idx as usize >= total {
                    return Err("view index out of bounds in reference".to_string());
                }
                self.elem_at(*buf, (off + idx as usize) * esz, &t)
            }
            Val::Buf(id, base) => self.elem_at(*id, base + idx as usize * esz, &t),
            Val::I(_) | Val::F(_) => Ok(h.clone()),
            _ => Err("load through a non-memory value in reference".to_string()),
        }
    }

    fn store_elem(&mut self, h: &Val, idx: i128, ty: &Ty, v: &Val) -> Result<(), String> {
        let t = unwrap_ty(ty);
        let esz = elem_size(self.p, &t).unwrap_or(8).max(1);
        match h {
            Val::Slice { buf, off, len, .. } => {
                if idx < 0 || idx as usize >= *len {
                    return Err("store out of bounds in reference".to_string());
                }
                self.store_at(*buf, (off + idx as usize) * esz, &t, &convert_val(self.p, v, &t)?)
            }
            Val::View { buf, off, extents, .. } => {
                let total: usize = extents.iter().product::<u64>() as usize;
                if idx < 0 || idx as usize >= total {
                    return Err("view store out of bounds in reference".to_string());
                }
                self.store_at(*buf, (off + idx as usize) * esz, &t, &convert_val(self.p, v, &t)?)
            }
            Val::Buf(id, base) => self.store_at(*id, base + idx as usize * esz, &t, &convert_val(self.p, v, &t)?),
            _ => Err("store through a non-memory value in reference".to_string()),
        }
    }

    fn load_field(&self, h: &Val, off: usize, ty: &Ty) -> Result<Val, String> {
        let (id, base) = match h {
            Val::Buf(id, base) => (*id, *base),
            _ => return Err("field load of a non-record in reference".to_string()),
        };
        let t = plain(ty);
        if is_agg(&t) || matches!(&*t, Tk::A(..) | Tk::Tup(_) | Tk::S(_)) {
            return Ok(Val::Buf(id, base + off));
        }
        if let Some(di) = tdecl(&t) {
            if matches!(&*self.p.d(di).kind, "record" | "union" | "layout") {
                return Ok(Val::Buf(id, base + off));
            }
        }
        self.elem_at(id, base + off, &t)
    }

    fn store_field(&mut self, h: &Val, off: usize, ty: &Ty, v: &Val) -> Result<(), String> {
        let (id, base) = match h {
            Val::Buf(id, base) => (*id, *base),
            _ => return Err("field store of a non-record in reference".to_string()),
        };
        self.store_at(id, base + off, ty, &convert_val(self.p, v, ty)?)
    }
}

fn ty_of_dummy() -> Ty {
    Arc::new(Tk::Any)
}
fn src_ty_dummy() -> Ty {
    Arc::new(Tk::Any)
}

/// Round a 64-bit mantissa right by `s` bits, ties to even.
fn round_shift_even(m: u64, s: u32) -> u64 {
    if s == 0 {
        return m;
    }
    let keep = m >> s;
    let rem_mask = if s >= 64 { u64::MAX } else { (1u64 << s) - 1 };
    let rem = m & rem_mask;
    let half = 1u64 << (s - 1);
    if rem > half || (rem == half && keep & 1 == 1) {
        keep + 1
    } else {
        keep
    }
}

/// The f16 bit pattern of a double, rounded to nearest, ties to even.
fn f64_to_f16_bits(x: f64) -> u16 {
    let bits = x.to_bits();
    let sign = ((bits >> 63) as u16) << 15;
    let exp = ((bits >> 52) & 0x7FF) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if exp == 2047 {
        if frac == 0 {
            return sign | 0x7C00;
        }
        let f = ((frac >> 42) as u16) & 0x3FF;
        return sign | 0x7C00 | 0x200 | if f == 0 { 1 } else { f };
    }
    let e = exp - 1023 + 15;
    if e >= 31 {
        return sign | 0x7C00;
    }
    if e <= 0 {
        if e < -10 {
            return sign;
        }
        let m = frac | (1u64 << 52);
        let s = (43 - e) as u32;
        let v = round_shift_even(m, s);
        if v >= 0x400 {
            return sign | 0x0400;
        }
        return sign | (v as u16);
    }
    let f = round_shift_even(frac, 42);
    if f >= 0x400 {
        let e2 = e + 1;
        if e2 >= 31 {
            return sign | 0x7C00;
        }
        return sign | ((e2 as u16) << 10);
    }
    sign | ((e as u16) << 10) | (f as u16)
}

/// The exact double value of an f16 bit pattern.
fn f16_bits_value(b: u16) -> f64 {
    let sign = (b >> 15) & 1;
    let exp = ((b >> 10) & 0x1F) as i32;
    let frac = (b & 0x3FF) as u64;
    let v = if exp == 31 {
        if frac == 0 {
            f64::INFINITY
        } else if frac & 0x200 != 0 {
            f64::from_bits(0x7FF8000000000000 | (frac << 42))
        } else {
            f64::from_bits(0x7FF0000000000000 | (frac << 42))
        }
    } else if exp == 0 {
        frac as f64 * 2f64.powi(-24)
    } else {
        (1.0 + frac as f64 / 1024.0) * 2f64.powi(exp - 15)
    };
    if sign == 1 {
        -v
    } else {
        v
    }
}

fn f16_value(x: f64) -> f64 {
    f16_bits_value(f64_to_f16_bits(x))
}

/// The exact double value of a double rounded to bf16, ties to even.
fn bf16_value(x: f64) -> f64 {
    let b = (x as f32).to_bits();
    let r = b.wrapping_add(0x7FFF + ((b >> 16) & 1));
    f32::from_bits(r & 0xFFFF0000) as f64
}

fn f64_to_bf16_bits(x: f64) -> u16 {
    let b = (x as f32).to_bits();
    let r = b.wrapping_add(0x7FFF + ((b >> 16) & 1));
    (r >> 16) as u16
}

fn bf16_bits_value(b: u16) -> f64 {
    f32::from_bits((b as u32) << 16) as f64
}

/// One ulp step of a float of the named format toward +inf or -inf, on
/// its bit pattern as an unsigned integer in the low bits.
fn step_bits_fmt(bits: u64, up: bool, total_bits: u32) -> u64 {
    let signbit = 1u64 << (total_bits - 1);
    let mag0 = bits & (signbit - 1) == 0;
    if mag0 {
        return if up {
            if bits & signbit != 0 {
                0
            } else {
                1
            }
        } else if bits & signbit != 0 {
            signbit | 1
        } else {
            signbit
        };
    }
    if bits & signbit == 0 {
        if up {
            bits + 1
        } else {
            bits - 1
        }
    } else if up {
        bits - 1
    } else {
        bits + 1
    }
}

/// The value of a bit pattern of the named format, widened to double.
fn fmt_bits_value(name: &str, bits: u64) -> f64 {
    match name {
        "f32" => f32::from_bits(bits as u32) as f64,
        "f16" => f16_bits_value(bits as u16),
        "bf16" => bf16_bits_value(bits as u16),
        _ => f64::from_bits(bits),
    }
}

/// The nearest bit pattern of the named format for a double value.
fn fmt_nearest_bits(name: &str, x: f64) -> u64 {
    match name {
        "f32" => (x as f32).to_bits() as u64,
        "f16" => f64_to_f16_bits(x) as u64,
        "bf16" => f64_to_bf16_bits(x) as u64,
        _ => x.to_bits(),
    }
}

fn fmt_total_bits(name: &str) -> u32 {
    match name {
        "f32" => 32,
        "f16" | "bf16" => 16,
        _ => 64,
    }
}

/// Round a double to the named format under a directed mode, by the
/// nearest conversion stepped one ulp where the exact value lies past it.
fn directed_round(x: f64, fmt: &str, mode: &str) -> f64 {
    if mode == "nearest" || fmt == "f64" {
        return fmt_bits_value(fmt, fmt_nearest_bits(fmt, x));
    }
    let bits = fmt_nearest_bits(fmt, x);
    let widened = fmt_bits_value(fmt, bits);
    let (up, cond) = match mode {
        "up" => (true, widened < x),
        "down" => (false, widened > x),
        _ => {
            if x >= 0.0 {
                (false, widened > x)
            } else {
                (true, widened < x)
            }
        }
    };
    if cond {
        fmt_bits_value(fmt, step_bits_fmt(bits, up, fmt_total_bits(fmt)))
    } else {
        widened
    }
}

/// The directed result of one f64 operation: the nearest result stepped
/// one ulp by the sign of its exact residual (two-sum for addition,
/// the fma residual for multiplication and division).
fn directed_f64(x: f64, y: f64, op: &str, mode: &str) -> f64 {
    if mode == "nearest" {
        return match op {
            "+" => x + y,
            "-" => x - y,
            "*" => x * y,
            _ => x / y,
        };
    }
    let r = match op {
        "+" => x + y,
        "-" => x - y,
        "*" => x * y,
        _ => x / y,
    };
    if !r.is_finite() || x.is_nan() || y.is_nan() {
        return r;
    }
    let err = match op {
        "+" => {
            let bb = r - x;
            (x - (r - bb)) + (y - bb)
        }
        "-" => {
            let bb = r - x;
            (x - (r - bb)) - (y + bb)
        }
        "*" => x.mul_add(y, -r),
        _ => (-y).mul_add(r, x),
    };
    let (up, cond) = match mode {
        "up" => (true, err < 0.0),
        "down" => (false, err > 0.0),
        _ => {
            if r >= 0.0 {
                (false, err > 0.0)
            } else {
                (true, err < 0.0)
            }
        }
    };
    if cond {
        f64::from_bits(step_bits_fmt(r.to_bits(), up, 64))
    } else {
        r
    }
}

/// Exact sign of `r*r - x` for doubles by integer mantissas: -1, 0 or 1.
fn sq_cmp_f64(r: f64, x: f64) -> i32 {
    let decompose = |v: f64| -> (u128, i32, bool) {
        let b = v.to_bits();
        let e = ((b >> 52) & 0x7FF) as i32;
        let fr = (b & ((1u64 << 52) - 1)) as u128;
        if e == 2047 {
            (0, 0, true)
        } else if e == 0 {
            (fr, -1074, false)
        } else {
            (fr | (1u128 << 52), e - 1075, false)
        }
    };
    let (mr, kr, br) = decompose(r);
    let (mx, kx, bx) = decompose(x);
    if br || bx {
        return 0;
    }
    let sq = mr * mr;
    let d = 2 * kr - kx;
    let cmp = if d >= 0 {
        if d >= 127 {
            std::cmp::Ordering::Greater
        } else {
            sq.cmp(&(mx << d))
        }
    } else if -d >= 127 {
        if sq == 0 {
            if mx == 0 { std::cmp::Ordering::Equal } else { std::cmp::Ordering::Less }
        } else {
            std::cmp::Ordering::Greater
        }
    } else {
        let s = (-d) as u32;
        let lhs = sq >> s;
        let rem = sq & ((1u128 << s) - 1);
        match lhs.cmp(&mx) {
            std::cmp::Ordering::Equal if rem != 0 => std::cmp::Ordering::Greater,
            o => o,
        }
    };
    match cmp {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Greater => 1,
        std::cmp::Ordering::Equal => 0,
    }
}

/// The directed square root of a value of the named format.
fn directed_sqrt(x: f64, fmt: &str, mode: &str) -> f64 {
    if x < 0.0 && !x.is_nan() {
        return f64::NAN;
    }
    if mode == "nearest" {
        return fmt_bits_value(fmt, fmt_nearest_bits(fmt, x.sqrt()));
    }
    if fmt == "f64" {
        let r = x.sqrt();
        if !r.is_finite() {
            return r;
        }
        let c = sq_cmp_f64(r, x);
        let (up, cond) = match mode {
            "up" => (true, c < 0),
            "down" => (false, c > 0),
            _ => (false, c > 0),
        };
        return if cond {
            f64::from_bits(step_bits_fmt(r.to_bits(), up, 64))
        } else {
            r
        };
    }
    directed_round(x.sqrt(), fmt, mode)
}

fn binop_fma(p: &Prog, a: &Val, b: &Val, c: &Val, ty: &Ty) -> Result<Val, String> {
    binop_fma_mode(p, a, b, c, ty, "nearest")
}

fn binop_fma_mode(p: &Prog, a: &Val, b: &Val, c: &Val, ty: &Ty, mode: &str) -> Result<Val, String> {
    let _ = p;
    let t = unwrap_ty(ty);
    let n = tname(&t);
    let (x, y, z) = (as_float(a)?, as_float(b)?, as_float(c)?);
    if mode == "nearest" {
        if n == "f32" {
            return Ok(Val::F((x as f32).mul_add(y as f32, z as f32) as f64));
        }
        let r = x.mul_add(y, z);
        return Ok(Val::F(if n == "f16" || n == "bf16" {
            fmt_bits_value(&n, fmt_nearest_bits(&n, r))
        } else {
            r
        }));
    }
    if n == "f64" {
        let r = x.mul_add(y, z);
        if !r.is_finite() {
            return Ok(Val::F(r));
        }
        // Residual by two-product and two-sum errors.
        let p = x * y;
        let e1 = x.mul_add(y, -p);
        let s = p + z;
        let bb = s - p;
        let e2 = (p - (s - bb)) + (z - bb);
        let err = e1 + e2;
        let (up, cond) = match mode {
            "up" => (true, err < 0.0),
            "down" => (false, err > 0.0),
            _ => {
                if r >= 0.0 {
                    (false, err > 0.0)
                } else {
                    (true, err < 0.0)
                }
            }
        };
        return Ok(Val::F(if cond {
            f64::from_bits(step_bits_fmt(r.to_bits(), up, 64))
        } else {
            r
        }));
    }
    // Wider directed evaluation, then directed conversion (composition).
    let q = directed_f64(x.mul_add(y, 0.0), z, "+", mode);
    let _ = q;
    let exact64 = x.mul_add(y, z);
    Ok(Val::F(directed_round(exact64, &n, mode)))
}

fn lane_field(nums: &LaneNums, which: u8, field: &str) -> Result<i128, String> {
    let v = match (which, field) {
        (1, "index") => nums.group_index,
        (2, "index") => nums.sub_index,
        (3, "index") => nums.group_index,
        (_, "index") => nums.index,
        (_, "row") => nums.row,
        (_, "column") => nums.column,
        (_, "plane") => nums.plane,
        (0, "lane") => nums.sub_lane,
        (1, "lane") => nums.group_lane,
        (2, "lane") => nums.sub_lane,
        (_, "group") => nums.group_index,
        (1, "first") => nums.group_first,
        (2, "first") => nums.sub_first,
        (1, "present") => nums.group_present,
        (2, "present") => nums.sub_present,
        (1, "size") => nums.group_size,
        (2, "size") => nums.sub_size,
        (_, "size") => nums.group_size,
        (_, "present") => nums.group_present,
        (_, "first") => nums.group_first,
        _ => return Err(format!("lane field {field}")),
    };
    Ok(v)
}

fn subgroup_size_of(p: &Prog, decl: usize) -> i128 {
    if let Some(on) = &p.d(decl).on {
        if let K::Call(c) = &on.k {
            for (n, e) in &c.a {
                if n.as_ref().map(|x| &**x) == Some("subgroup") {
                    let mut seen = vec![];
                    if let Some(v) = const_int(p, e, &mut seen) {
                        return v as i128;
                    }
                    return 32;
                }
            }
        }
    }
    32
}

fn decompose(p: &Prog, info: &FnInfo, case: &KernelCase) -> Vec<Vec<Arc<LaneNums>>> {
    let sub_size = subgroup_size_of(p, info.decl);
    let mut blocks: Vec<Vec<Arc<LaneNums>>> = vec![];
    let mk = |index: i128, row: i128, column: i128, plane: i128, group_index: i128, group_lane: i128, group_first: i128, group_present: i128, group_size: i128, group_row: i128, group_column: i128, group_plane: i128| -> Arc<LaneNums> {
        let sub_lane = if sub_size > 0 { group_lane % sub_size } else { group_lane };
        let sub_index = if sub_size > 0 { group_lane / sub_size } else { 0 };
        let sub_first = sub_index * sub_size;
        let sub_present = (group_present - sub_first).clamp(0, sub_size);
        Arc::new(LaneNums {
            index,
            row,
            column,
            plane,
            group_index,
            group_lane,
            group_first,
            group_present,
            group_size,
            group_row,
            group_column,
            group_plane,
            plane_groups: 0,
            sub_index,
            sub_lane,
            sub_first,
            sub_present,
            sub_size,
        })
    };
    if case.group_arr && case.grid_dims.len() >= 2 {
        let (bx, by, bz) = case.block;
        let (d0, d1) = (case.grid_dims[0], case.grid_dims[1]);
        let d2 = if case.grid_dims.len() > 2 { case.grid_dims[2] } else { 1 };
        let nbcol = d1.div_ceil(bx.max(1));
        let nbrow = d0.div_ceil(by.max(1));
        let nbplane = d2.div_ceil(bz.max(1));
        for bp in 0..nbplane {
            for brow in 0..nbrow {
                for bcol in 0..nbcol {
                    let mut lanes = vec![];
                    let gidx = (bp * nbrow + brow) * nbcol + bcol;
                    let gfirst = (bp * d0 + brow * by.max(1)) * d1 + bcol * bx.max(1);
                    let mut members: Vec<(i128, i128, i128, i128)> = vec![]; // index,row,col,plane
                    for lp in 0..bz.max(1) {
                        for lr in 0..by.max(1) {
                            for lc in 0..bx.max(1) {
                                let (plane, row, col) = (bp * bz.max(1) + lp, brow * by.max(1) + lr, bcol * bx.max(1) + lc);
                                if plane >= d2 || row >= d0 || col >= d1 {
                                    continue;
                                }
                                let index = (plane * d0 + row) * d1 + col;
                                members.push((index as i128, row as i128, col as i128, plane as i128));
                            }
                        }
                    }
                    let present = members.len() as i128;
                    let gsize = (bx * by * bz) as i128;
                    for (k, (index, row, col, plane)) in members.into_iter().enumerate() {
                        lanes.push(mk(index, row, col, plane, gidx as i128, k as i128, gfirst as i128, present, gsize, brow as i128, bcol as i128, bp as i128));
                    }
                    if !lanes.is_empty() {
                        blocks.push(lanes);
                    }
                }
            }
        }
    } else {
        let gs = case.group_size.max(1);
        let total = case.total;
        let mut g0 = 0u64;
        while g0 < total {
            let present = (total - g0).min(gs) as i128;
            let mut lanes = vec![];
            for idx in g0..g0 + present as u64 {
                let (row, col, plane) = match case.grid_dims.len() {
                    2 => ((idx / case.grid_dims[1].max(1)) as i128, (idx % case.grid_dims[1].max(1)) as i128, 0),
                    3 => {
                        let d1 = case.grid_dims[1].max(1);
                        let d2 = case.grid_dims[2].max(1);
                        let pl = (idx / (d1 * d2)) as i128;
                        let rem = idx % (d1 * d2);
                        ((rem / d2) as i128, (rem % d2) as i128, pl)
                    }
                    _ => (0, idx as i128, 0),
                };
                lanes.push(mk(
                    idx as i128,
                    row,
                    col,
                    plane,
                    (g0 / gs) as i128,
                    (idx - g0) as i128,
                    g0 as i128,
                    present,
                    gs as i128,
                    row,
                    col / gs.max(1) as i128,
                    plane,
                ));
            }
            blocks.push(lanes);
            g0 += gs;
        }
    }
    blocks
}


fn neutral_for(p: &Prog, elem_ty: &Ty, mode: &str) -> Result<Val, String> {
    let t = unwrap_ty(elem_ty);
    let n = tname(&t);
    if is_float(&n) {
        return Ok(Val::F(match mode {
            "min" => f64::INFINITY,
            "max" => f64::NEG_INFINITY,
            _ => 0.0,
        }));
    }
    let w = width_of(p, &t).unwrap_or(64);
    let signed = signed_of(&t);
    let v = match mode {
        "min" => {
            if signed {
                if w >= 127 { i128::MAX } else { (1i128 << (w - 1)) - 1 }
            } else if w >= 127 {
                i128::MAX
            } else {
                ((1u128 << w) - 1) as i128
            }
        }
        "max" => {
            if signed {
                if w >= 127 { i128::MIN } else { -(1i128 << (w - 1)) }
            } else {
                0
            }
        }
        "and" => -1,
        _ => 0,
    };
    Ok(Val::I(mask_width(v, w, signed)))
}

fn val_eq(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::I(x), Val::I(y)) => x == y,
        (Val::F(x), Val::F(y)) => x.to_bits() == y.to_bits(),
        (Val::Buf(x, xo), Val::Buf(y, yo)) => x == y && xo == yo,
        (Val::Rank { count: c1, bucket: b1 }, Val::Rank { count: c2, bucket: b2 }) => c1 == c2 && b1 == b2,
        _ => false,
    }
}

impl<'a> Interp<'a> {
    fn combine_mode(&mut self, mode: &str, elem_ty: &Ty, a: Val, b: Val) -> Result<Val, String> {
        let op = match mode {
            "add" => "+",
            "multiply" => "*",
            "min" => "min",
            "max" => "max",
            "and" => "&",
            "or" => "|",
            "xor" => "^",
            _ => return Err(format!("collective mode {mode}")),
        };
        binop(self.p, op, &a, &b, elem_ty)
    }

    fn tree(&mut self, mode: &str, elem_ty: &Ty, vals: Vec<Val>, nums: &LaneNums) -> Result<Val, String> {
        if vals.is_empty() {
            return neutral_for(self.p, elem_ty, mode);
        }
        let mut level = vals;
        while level.len() > 1 {
            let mut next = vec![];
            for pair in level.chunks(2) {
                if pair.len() == 2 {
                    next.push(self.combine_pair(mode, elem_ty, pair[0].clone(), pair[1].clone(), nums)?);
                } else {
                    next.push(pair[0].clone());
                }
            }
            level = next;
        }
        Ok(level.into_iter().next().unwrap())
    }

    fn combine_pair(&mut self, mode: &str, elem_ty: &Ty, a: Val, b: Val, nums: &LaneNums) -> Result<Val, String> {
        if let Some(decl) = mode.strip_prefix("fold:") {
            let fdi: usize = decl.parse().map_err(|_| "fold decl".to_string())?;
            return self.run_pure(fdi, vec![a, b], nums);
        }
        self.combine_mode(mode, elem_ty, a, b)
    }

    fn resolve_parked(&mut self, lanes: &mut [LaneSt], bctx: &mut BlockCtx) -> Result<(), String> {
        // Pending copies land when the first copy-wait resolves.
        let any_wait = lanes.iter().any(|l| l.parked.as_ref().map_or(false, |p| p.copy_wait));
        if any_wait {
            let pending = std::mem::take(&mut bctx.pending_copies);
            for (dbuf, doff, bytes) in pending {
                if doff + bytes.len() > self.bufs[dbuf].len() {
                    return Err("copy out of bounds in reference".to_string());
                }
                self.bufs[dbuf][doff..doff + bytes.len()].copy_from_slice(&bytes);
            }
        }
        // Group parked lanes by (kind, subgroup key), preserving lane order.
        let mut groups: Vec<(CollectKind, i128, Vec<usize>)> = vec![];
        for (i, l) in lanes.iter().enumerate() {
            if let Some(p) = &l.parked {
                match groups.iter_mut().find(|(k, key, _)| *k == p.kind && *key == p.key) {
                    Some(g) => g.2.push(i),
                    None => groups.push((p.kind.clone(), p.key, vec![i])),
                }
            }
        }
        let active_at_start: Vec<bool> = lanes.iter().map(|l| !l.done || l.parked.is_some()).collect();
        let _ = active_at_start;
        for (kind, key, idxs) in &groups {
            let _ = key;
            let first_nums = lanes[idxs[0]].nums.clone();
            let elem_ty = lanes[idxs[0]].parked.as_ref().unwrap().elem_ty.clone();
            match kind {
                CollectKind::Barrier => {
                    for &i in idxs {
                        lanes[i].stack.push(Val::I(0));
                    }
                }
                CollectKind::Reduce(mode) => {
                    if mode == "barrier" {
                        for &i in idxs {
                            lanes[i].stack.push(Val::I(0));
                        }
                        continue;
                    }
                    let vals: Vec<Val> = idxs.iter().map(|&i| lanes[i].parked.as_ref().unwrap().operands[0].clone()).collect();
                    let r = self.tree(mode, &elem_ty, vals, &first_nums)?;
                    for &i in idxs {
                        lanes[i].stack.push(r.clone());
                    }
                }
                CollectKind::AddApprox => {
                    let vals: Vec<Val> = idxs.iter().map(|&i| lanes[i].parked.as_ref().unwrap().operands[0].clone()).collect();
                    let r = self.tree("add", &elem_ty, vals, &first_nums)?;
                    for &i in idxs {
                        lanes[i].stack.push(r.clone());
                    }
                }
                CollectKind::Fold(decl) => {
                    let vals: Vec<Val> = idxs.iter().map(|&i| lanes[i].parked.as_ref().unwrap().operands[0].clone()).collect();
                    let r = self.tree(&format!("fold:{decl}"), &elem_ty, vals, &first_nums)?;
                    for &i in idxs {
                        lanes[i].stack.push(r.clone());
                    }
                }
                CollectKind::Scan(mode, incl) | CollectKind::GridScan(mode, incl) => {
                    let is_grid = matches!(kind, CollectKind::GridScan(_, _));
                    let mut acc = if is_grid {
                        match &self.grid_carry {
                            Some(c) => c.clone(),
                            None => {
                                let n0 = neutral_for(self.p, &elem_ty, mode)?;
                                self.grid_carry = Some(n0.clone());
                                self.grid_carry_ty = Some(elem_ty.clone());
                                n0
                            }
                        }
                    } else {
                        neutral_for(self.p, &elem_ty, mode)?
                    };
                    for &i in idxs {
                        let x = lanes[i].parked.as_ref().unwrap().operands[0].clone();
                        if *incl {
                            acc = self.combine_mode(mode, &elem_ty, acc, x)?;
                            lanes[i].stack.push(acc.clone());
                        } else {
                            lanes[i].stack.push(acc.clone());
                            acc = self.combine_mode(mode, &elem_ty, acc, x)?;
                        }
                    }
                    if is_grid {
                        self.grid_carry = Some(acc);
                    }
                }
                CollectKind::Broadcast => {
                    let want = as_int(&lanes[idxs[0]].parked.as_ref().unwrap().operands[1])?;
                    let sub = lanes[idxs[0]].parked.as_ref().unwrap().key != 0 || idxs.iter().any(|&i| lanes[i].nums.sub_index != 0);
                    let src = idxs.iter().find(|&&i| {
                        let l = &lanes[i];
                        if sub { l.nums.sub_lane == want } else { l.nums.group_lane == want }
                    });
                    let src = *src.ok_or_else(|| "broadcast lane not present in reference".to_string())?;
                    let v = lanes[src].parked.as_ref().unwrap().operands[0].clone();
                    for &i in idxs {
                        lanes[i].stack.push(v.clone());
                    }
                }
                CollectKind::Shuffle => {
                    let present = idxs.len() as i128;
                    let srcs: Vec<Val> = idxs.iter().map(|&i| lanes[i].parked.as_ref().unwrap().operands[0].clone()).collect();
                    for (pos, &i) in idxs.iter().enumerate() {
                        let want = as_int(&lanes[i].parked.as_ref().unwrap().operands[1])?;
                        if want < 0 || want >= present {
                            lanes[i].fail = true;
                            lanes[i].done = true;
                            lanes[i].stack.push(Val::I(0));
                        } else {
                            lanes[i].stack.push(srcs[want as usize].clone());
                        }
                        let _ = pos;
                    }
                }
                CollectKind::Rotate => {
                    let present = idxs.len() as i128;
                    let srcs: Vec<Val> = idxs.iter().map(|&i| lanes[i].parked.as_ref().unwrap().operands[0].clone()).collect();
                    for &i in idxs {
                        let by = as_int(&lanes[i].parked.as_ref().unwrap().operands[1])?;
                        let own = if lanes[i].parked.as_ref().unwrap().key != 0 || idxs.iter().any(|&j| lanes[j].nums.sub_index != 0) { lanes[i].nums.sub_lane } else { lanes[i].nums.group_lane };
                        let src = (own + by).rem_euclid(present) as usize;
                        lanes[i].stack.push(srcs[src].clone());
                    }
                }
                CollectKind::RankBy => {
                    let buckets: Vec<i128> = idxs.iter().map(|&i| as_int(&lanes[i].parked.as_ref().unwrap().operands[0]).unwrap_or(0)).collect();
                    for (pos, &i) in idxs.iter().enumerate() {
                        let cnt = buckets[..pos].iter().filter(|&&b| b == buckets[pos]).count() as i128;
                        lanes[i].stack.push(Val::Rank { count: cnt, bucket: buckets[pos] });
                    }
                }
                CollectKind::Ballot => {
                    let mut words = [0u32; 4];
                    for (pos, &i) in idxs.iter().enumerate() {
                        if as_int(&lanes[i].parked.as_ref().unwrap().operands[0]).unwrap_or(0) != 0 && pos < 128 {
                            words[pos / 32] |= 1u32 << (pos % 32);
                        }
                    }
                    let mut data = vec![];
                    for w in words {
                        data.extend_from_slice(&w.to_le_bytes());
                    }
                    for &i in idxs {
                        let id = self.new_buf(data.clone(), Arc::new(Tk::N("u32".into(), vec![], None, None)));
                        lanes[i].stack.push(Val::Buf(id, 0));
                    }
                }
                CollectKind::Same => {
                    let first = lanes[idxs[0]].parked.as_ref().unwrap().operands[0].clone();
                    let same = idxs.iter().all(|&i| val_eq(&lanes[i].parked.as_ref().unwrap().operands[0], &first));
                    for &i in idxs {
                        lanes[i].stack.push(Val::I(if same { 1 } else { 0 }));
                    }
                }
            }
        }
        for l in lanes.iter_mut() {
            l.parked = None;
        }
        Ok(())
    }

    fn run_block(&mut self, lane_nums: Vec<Arc<LaneNums>>, info: &FnInfo, case: &KernelCase) -> Result<(), String> {
        let bind_key: String = {
            let mut parts: Vec<String> = info.bind.iter().map(|(k, v)| format!("{k}={}", show(v))).collect();
            parts.sort();
            parts.join(",")
        };
        let bind_map: HashMap<String, Ty> = info.bind.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        let code = self.program(info.decl, &bind_key, &bind_map)?;
        let mut lanes: Vec<LaneSt> = vec![];
        for nums in &lane_nums {
            let mut scope: HashMap<String, Val> = HashMap::new();
            for (bn, bt) in &info.bind {
                if let Tk::C(s) = &*plain(bt) {
                    if let Ok(n) = s.parse::<i128>() {
                        scope.insert(bn.clone(), Val::I(n));
                    } else if let Some(n) = const_of(self.p, s) {
                        scope.insert(bn.clone(), Val::I(n));
                    }
                }
            }
            for (w, nm) in [(0u8, "lane"), (1, "group"), (2, "subgroup"), (3, "grid")] {
                scope.insert(nm.to_string(), Val::Lane { nums: nums.clone(), which: w });
                scope.insert(format!("${nm}"), Val::Lane { nums: nums.clone(), which: w });
            }
            for (pi, (pname, pty)) in info.params.iter().enumerate() {
                let rp = &case.params[pi];
                let v = match &rp.shape {
                    ParamShape::Scalar(_) => val_from_bytes(self.p, &rp.scalar, pty)?,
                    ParamShape::Slice { elem } => Val::Slice { buf: pi, off: 0, len: rp.len as usize, elem: elem.clone() },
                    ParamShape::View { elem, .. } => {
                        let mut strides = vec![1u64; rp.extents.len()];
                        for d in (0..rp.extents.len().saturating_sub(1)).rev() {
                            strides[d] = strides[d + 1] * rp.extents[d + 1];
                        }
                        Val::View { buf: pi, off: 0, extents: rp.extents.clone(), strides, elem: elem.clone() }
                    }
                    ParamShape::Fixed { .. } => Val::Buf(pi, 0),
                    ParamShape::Offsets => Val::Offsets { buf: pi, blocks: rp.len },
                    ParamShape::Appender { .. } => Val::Appender { buf: pi, cap: rp.len },
                };
                scope.insert(pname.clone(), v);
            }
            lanes.push(LaneSt {
                frames: vec![Frame { code: code.clone(), pc: 0, scopes: vec![scope], hidden: HashMap::new(), is_kernel: true, is_defer: false, defers: vec![], pending: None, stack_base: 0 }],
                stack: vec![],
                done: false,
                fail: false,
                nums: nums.clone(),
                parked: None,
                last: String::new(),
            });
        }
        let mut bctx = BlockCtx { mem_site: HashMap::new(), pending_copies: vec![] };
        loop {
            let mut any_parked = false;
            for lane in lanes.iter_mut() {
                if lane.done || lane.parked.is_some() {
                    any_parked = any_parked || lane.parked.is_some();
                    continue;
                }
                match self.step(lane, &mut bctx).map_err(|e| format!("{}: {e}", lane.last))? {
                    Flow::Continue | Flow::LaneDone => {}
                    Flow::Parked => any_parked = true,
                }
            }
            if lanes.iter().all(|l| l.done) {
                break;
            }
            if any_parked {
                // All lanes that are not done must be parked (uniform sync point).
                if lanes.iter().any(|l| !l.done && l.parked.is_none()) {
                    return Err("divergent barrier or collective in reference".to_string());
                }
                self.resolve_parked(&mut lanes, &mut bctx)?;
            } else {
                return Err("reference lane neither parked nor done".to_string());
            }
        }
        Ok(())
    }
}

/// Run one kernel case in the reference interpreter. `Err` is "no reference":
/// the reason names the uncovered form or the point where the reference stopped.
pub fn reference_bytes(p: &Prog, info: &FnInfo, case: &KernelCase) -> Result<Vec<u8>, String> {
    let mut interp = Interp::new(p);
    for rp in &case.params {
        match &rp.shape {
            ParamShape::Scalar(_) => {
                interp.bufs.push(vec![]);
                interp.buf_elem.push(Arc::new(Tk::Any));
            }
            ParamShape::Slice { elem } => {
                interp.new_buf(rp.init.clone(), elem.clone());
            }
            ParamShape::View { elem, .. } => {
                interp.new_buf(rp.init.clone(), elem.clone());
            }
            ParamShape::Fixed { inner } => {
                interp.new_buf(rp.init.clone(), inner.clone());
            }
            ParamShape::Offsets => {
                interp.new_buf(rp.init.clone(), Arc::new(Tk::N("u32".into(), vec![], None, None)));
            }
            ParamShape::Appender { elem } => {
                let id = interp.new_buf(rp.init.clone(), elem.clone());
                interp.appenders.insert(id, 0);
            }
        }
    }
    let blocks = decompose(p, info, case);
    for block in blocks {
        interp.run_block(block, info, case)?;
    }
    let mut out = Vec::new();
    for (i, rp) in case.params.iter().enumerate() {
        if matches!(rp.shape, ParamShape::Scalar(_)) {
            continue;
        }
        if interp.bufs[i].len() != rp.init.len() {
            return Err("reference buffer length changed".to_string());
        }
        out.extend_from_slice(&interp.bufs[i]);
    }
    Ok(out)
}
