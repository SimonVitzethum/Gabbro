//! Condition fuzz: random programs over the values `vc` decides (ranges, indices, division, shifts,
//! clauses, invariants, measures, conversions, floats where the language decides them), checked by
//! `sem`, `rules` and `vc` and run in an interpreter of its own below (never `vc`'s eval). The
//! interpreter honours the `requires` of `pub` entries only and generates their inputs itself
//! (every value of small types by coordinates, edges and seeded random values for the rest). An
//! accepted program a run condemns is a finding; a refused program whose named condition no run
//! breaks is a false alarm; a refused program no run condemns and no refutation matches is counted
//! as refused though right, by refusal name. A generic function over `T: integer` or
//! `T: register_word` is judged at every type its bound admits, so a fit owed only in the ends of
//! `T` is a finding at the narrowest width. Clauses are derived from the interpreter's own runs
//! (observed intervals and relations, tightened or widened by one in some programs) so that many
//! programs are right and their proofs are not trivial. Findings are shrunk before printing.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

/// Integer types: name, bits, signed. Index 10 is `usize`, 11 is `isize`.
const ITYS: [(&str, u32, bool); 16] = [
    ("u8", 8, false), ("u16", 16, false), ("u32", 32, false), ("u64", 64, false), ("u128", 128, false),
    ("i8", 8, true), ("i16", 16, true), ("i32", 32, true), ("i64", 64, true), ("i128", 128, true),
    ("usize", 64, false), ("isize", 64, true), ("u1", 1, false), ("i2", 2, true), ("u4", 4, false), ("i4", 4, true),
];
fn ity(i: u8) -> &'static str { ITYS[i as usize].0 }
fn ibits(i: u8) -> u32 { ITYS[i as usize].1 }
fn isigned(i: u8) -> bool { ITYS[i as usize].2 }

/// A mathematical integer value: signed domain or unsigned domain.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum M { S(i128), U(u128) }
impl M {
    fn as_i128(self) -> Option<i128> { match self { M::S(v) => Some(v), M::U(v) => i128::try_from(v).ok() } }
    fn as_u128(self) -> Option<u128> { match self { M::U(v) => Some(v), M::S(v) => u128::try_from(v).ok() } }
    fn is_neg(self) -> bool { matches!(self, M::S(v) if v < 0) }
    fn cmp_m(self, o: M) -> std::cmp::Ordering {
        use std::cmp::Ordering::*;
        match (self, o) {
            (M::S(a), M::S(b)) => a.cmp(&b),
            (M::U(a), M::U(b)) => a.cmp(&b),
            (M::S(a), M::U(b)) => if a < 0 { Less } else { (a as u128).cmp(&b) },
            (M::U(a), M::S(b)) => if b < 0 { Greater } else { a.cmp(&(b as u128)) },
        }
    }
}
fn mmin(t: u8) -> M { let b = ibits(t); if isigned(t) { M::S(if b >= 128 { i128::MIN } else { -(1i128 << (b - 1)) }) } else { M::U(0) } }
fn mmax(t: u8) -> M { let b = ibits(t); if isigned(t) { M::S(if b >= 128 { i128::MAX } else { (1i128 << (b - 1)) - 1 }) } else { M::U(if b >= 128 { u128::MAX } else { (1u128 << b) - 1 }) } }
fn in_range(v: M, t: u8) -> bool { v.cmp_m(mmin(t)) != std::cmp::Ordering::Less && v.cmp_m(mmax(t)) != std::cmp::Ordering::Greater }
fn wrap_m(v: M, t: u8) -> M {
    let b = ibits(t);
    let bits: u128 = match v { M::S(x) => x as u128, M::U(x) => x };
    let masked = if b >= 128 { bits } else { bits & ((1u128 << b) - 1) };
    if isigned(t) {
        if b >= 128 { M::S(masked as i128) }
        else if masked >= (1u128 << (b - 1)) { M::S((masked as i128) - (1i128 << b)) }
        else { M::S(masked as i128) }
    } else { M::U(masked) }
}
fn sat_m(v: M, t: u8) -> M {
    if v.cmp_m(mmin(t)) == std::cmp::Ordering::Less { mmin(t) }
    else if v.cmp_m(mmax(t)) == std::cmp::Ordering::Greater { mmax(t) } else { v }
}
fn add_m(a: M, b: M) -> Option<M> { match (a, b) { (M::S(x), M::S(y)) => x.checked_add(y).map(M::S), (M::U(x), M::U(y)) => x.checked_add(y).map(M::U), _ => None } }
fn sub_m(a: M, b: M) -> Option<M> { match (a, b) { (M::S(x), M::S(y)) => x.checked_sub(y).map(M::S), (M::U(x), M::U(y)) => x.checked_sub(y).map(M::U), _ => None } }
fn mul_m(a: M, b: M) -> Option<M> { match (a, b) { (M::S(x), M::S(y)) => x.checked_mul(y).map(M::S), (M::U(x), M::U(y)) => x.checked_mul(y).map(M::U), _ => None } }
fn from_bits(bits: u128, t: u8) -> M { wrap_m(M::U(bits), t) }

/// Program types. `Slice`/`MutSlice`/`OutSlice` carry the element integer type; `Float` 0=f32, 1=f64.
#[derive(Clone, PartialEq, Debug)]
enum Ty { Int(u8), Bool, Opt(Box<Ty>), Rec, Slice(u8), MutSlice(u8), OutSlice(u8), Arr(u8, usize), Float(u8), List(u8), ArrRec(usize), ListRec, Wrap }
fn ty_int(t: &Ty) -> Option<u8> { if let Ty::Int(i) = t { Some(*i) } else { None } }

#[derive(Clone, Copy, PartialEq, Debug)]
enum BinOp { Add, Sub, Mul, Div, Mod, Shl, Shr, And, Or, Xor, Eq, Ne, Lt, Le, Gt, Ge, AndB, OrB }
#[derive(Clone, Copy, PartialEq, Debug)]
enum Frm { Wrap, Sat, Checked, Exact }

#[derive(Clone, Debug)]
enum E {
    Lit(M, u8),
    LitB(bool),
    LitF(f64, u8),
    Var(String),
    Field(String, u8),
    Len(String),
    Index(String, Box<E>),
    Bin(BinOp, Frm, u8, Box<E>, Box<E>),
    Cmp(BinOp, Box<E>, Box<E>),
    Logic(BinOp, Box<E>, Box<E>),
    Not(Box<E>),
    Neg(Frm, u8, Box<E>),
    BitNot(u8, Box<E>),
    As(Box<E>, u8),
    WrapTo(Box<E>, u8),
    SatTo(Box<E>, u8),
    ConvertTo(Box<E>, u8),
    BitsAs(Box<E>, u8),
    Call(usize, Vec<E>, Option<(u32, &'static str)>),
    Closure(Vec<E>),
    IfE(Box<E>, Box<E>, Box<E>),
    OptSome(Box<E>),
    OptNone(Ty),
    MatchOpt(String, String, Box<E>, Box<E>),
    OptOr(Box<E>, Box<E>),
    OptIsSome(String),
    RecLit(Box<E>, Box<E>),
    WrapLit(Box<E>, Box<E>),
    ArrLit(Vec<E>, u8),
    Min(Box<E>, Box<E>),
    Max(Box<E>, Box<E>),
    Abs(Box<E>, u8),
    SameBits(Box<E>, Box<E>),
    FloatOf(Box<E>, u8),
    SatFloat(Box<E>, u8),
    RoundInt(Box<E>, u8),
    ApplyCap(Box<E>, Box<E>),
    GetOr(String, Box<E>, Box<E>),
    GetOrLe(String, Box<E>, Box<E>),
    ListCreate(Box<E>, u8),
    ListLen(String),
    ListItem(String, Box<E>),
    RoundFloat(Box<E>, u8),
    Try(Box<E>),
    DerefVar(String),
}

#[derive(Clone, Debug)]
enum CE {
    Lit(M),
    Prog(E),
    Old(Box<CE>),
    Bin(&'static str, Box<CE>, Box<CE>),
    Field(String, u8),
    IndexC(String, Box<CE>),
    LenC(String),
    SumOf(String, String, Box<CE>, Box<CE>),
    Written(String),
    SameBitsC(Box<CE>, Box<CE>),
    /// `bits.smallest::[T]()` and its brothers, for the type a generic function is judged at.
    Smallest,
    Largest,
    Width,
}
#[derive(Clone, Debug)]
enum C {
    Cmp(&'static str, CE, CE),
    And(Box<C>, Box<C>),
    Or(Box<C>, Box<C>),
    Not(Box<C>),
    Imp(Box<C>, Box<C>),
    Forall(String, CE, CE, Box<C>),
    Exists(String, CE, CE, Box<C>),
    Truthy(CE),
}

#[derive(Clone, Debug)]
enum S {
    Let(String, Ty, E),
    LetMut(String, Ty, E),
    Assign(String, E),
    Aug(String, &'static str, u8, E),
    AssignField(String, u8, E),
    AssignIndex(String, E, E),
    IfS(E, Vec<S>, Vec<S>),
    Return(E),
    ReturnUnit,
    Fail,
    Break,
    Continue,
    For(String, E, E, bool, Option<C>, Vec<S>),
    ForElem(String, String, Option<C>, Vec<S>),
    While(String, E, Option<C>, Option<E>, Vec<S>, Option<(E, Vec<S>)>),
    BoundedLoop(E, Vec<S>, Vec<S>),
    Assert(C),
    Check(E, Vec<S>),
    LetQ(String, Ty, E),
    LetElse(String, Ty, E, Vec<S>),
    LetSome(String, String),
    MatchOptStmt(String, String, Vec<S>, Vec<S>),
    Defer(Vec<S>),
    DeferElse(Vec<S>),
    Block(Vec<S>),
    ListPush(String, E),
    ListPop(String, String, Vec<S>),
    ListFree(String),
    ListClear(String),
    CallStmt(usize, Vec<E>, Option<(u32, &'static str)>),
    SliceFill(String, E, E, E),
    SwapIdx(String, E, E),
}

#[derive(Clone, Debug, PartialEq)]
enum Mode { ByVal, Ref, MutRef, OutRef }
#[derive(Clone, Debug)]
struct Param { name: String, ty: Ty, mode: Mode, mutable: bool }
#[derive(Clone, Copy, Debug, PartialEq)]
enum Class { Core, Recur, Mutual, Generic, ClosureU, Floaty, Listy, Outy, MutSlice, Checky, MutOld, CheckFail, GenArith, InvCont, SeeInv }
#[derive(Clone, Debug)]
struct FnSig {
    name: String, params: Vec<Param>, ret: Ty, pub_: bool, has_else: bool,
    requires: Option<C>, ensures: Vec<C>, ensures_else: Vec<C>, decreases: Option<String>, uses_alloc: bool,
    class: Class, main_t: u8, generic: Option<(u32, u8)>, req_kind: u8,
    /// For a generic function over a parameter: the bound written, 1 `integer`, 2 `register_word`.
    gen_bound: u8,
}
#[derive(Clone, Debug)]
struct FnDef { sig: FnSig, body: Vec<S> }
#[derive(Clone, Debug)]
pub(crate) struct Prog {
    idx: usize, rec_t: u8, rec_inv: C, use_rec: bool, fns: Vec<FnDef>, constructs: BTreeSet<String>,
    wrap_inv: Option<C>, use_wrap: bool,
}
fn wrap_name(p: &Prog) -> String { format!("Wp{}", p.idx) }
fn ty_has_wrap(t: &Ty) -> bool {
    match t {
        Ty::Wrap => true,
        Ty::Opt(x) => ty_has_wrap(x),
        _ => false,
    }
}
fn ty_has_rec(t: &Ty) -> bool {
    match t {
        Ty::Rec | Ty::ArrRec(_) | Ty::ListRec | Ty::Wrap => true,
        Ty::Opt(x) => ty_has_rec(x),
        _ => false,
    }
}

/// The spec of a run: what went wrong, in the refusal's own vocabulary where there is one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind { Overflow, Div, Index, Shift, Conv, Ensures, Assert, CheckFalse, Invariant, Requires, Measure, OptUnwrap, ListBad, Written }
impl Kind {
    fn names(self) -> &'static [&'static str] {
        match self {
            Kind::Overflow | Kind::Shift | Kind::Conv => &["overflow-possible"],
            Kind::Div => &["division-by-zero"],
            Kind::Index => &["index-unproven", "length-mismatch"],
            Kind::Ensures => &["ensures-unproven"],
            Kind::Assert | Kind::CheckFalse => &["assert-unproven"],
            Kind::Invariant => &["invariant-broken"],
            Kind::Requires => &["requires-unproven", "contract-mismatch"],
            Kind::Measure => &["no-measure"],
            Kind::OptUnwrap => &["assert-unproven", "clause-needed"],
            Kind::ListBad => &["index-unproven", "length-mismatch", "requires-unproven"],
            Kind::Written => &["out-unwritten", "read-before-write"],
        }
    }
    fn label(self) -> &'static str {
        match self { Kind::Overflow => "overflow", Kind::Div => "division by zero", Kind::Index => "index outside", Kind::Shift => "shift too far", Kind::Conv => "conversion", Kind::Ensures => "ensures", Kind::Assert => "assert", Kind::CheckFalse => "check condition", Kind::Invariant => "invariant", Kind::Requires => "requires at a call", Kind::Measure => "measure", Kind::OptUnwrap => "optional unwrap", Kind::ListBad => "list access", Kind::Written => "written front" }
    }
}
#[derive(Clone, Debug)]
struct Finding { kind: Kind, msg: String, fn_name: String }

// ---------------- rendering ----------------

fn rec_name(p: &Prog) -> String { format!("Rc{}", p.idx) }
fn lit_text(v: M, t: u8) -> String {
    if v == mmax(t) && ibits(t) > 64 { return format!("bits.largest::[{}]()", ity(t)); }
    if v == mmin(t) && ibits(t) > 64 { return format!("bits.smallest::[{}]()", ity(t)); }
    match v { M::S(x) => x.to_string(), M::U(x) => x.to_string() }
}
fn ty_text(p: &Prog, t: &Ty) -> String {
    match t {
        Ty::Int(i) => ity(*i).into(),
        Ty::Bool => "bool".into(),
        Ty::Opt(x) => format!("optional[{}]", ty_text(p, x)),
        Ty::Rec => rec_name(p),
        Ty::Slice(e) | Ty::MutSlice(e) | Ty::OutSlice(e) => format!("[]{}", ity(*e)),
        Ty::Arr(e, n) => format!("[{n}]{}", ity(*e)),
        Ty::Float(0) => "f32".into(),
        Ty::Float(_) => "f64".into(),
        Ty::List(e) => format!("List[{}]", ity(*e)),
        Ty::ArrRec(n) => format!("[{n}]{}", rec_name(p)),
        Ty::ListRec => format!("List[{}]", rec_name(p)),
        Ty::Wrap => wrap_name(p),
    }
}
fn param_text(p: &Prog, prm: &Param) -> String {
    let b = match prm.mode {
        Mode::ByVal => "",
        Mode::Ref => "&",
        Mode::MutRef => "&mut ",
        Mode::OutRef => "&out ",
    };
    match &prm.ty {
        Ty::Slice(_) => format!("{}: &[]{}", prm.name, ty_text(p, &prm.ty).trim_start_matches("[]")),
        Ty::MutSlice(_) => format!("{}: &mut {}", prm.name, ty_text(p, &prm.ty)),
        Ty::OutSlice(_) => format!("{}: &out {}", prm.name, ty_text(p, &prm.ty)),
        _ => {
            let _ = b;
            match prm.mode {
                Mode::ByVal => format!("{}{}: {}", if prm.mutable { "mut " } else { "" }, prm.name, ty_text(p, &prm.ty)),
                Mode::Ref => format!("{}: &{}", prm.name, ty_text(p, &prm.ty)),
                Mode::MutRef => format!("{}: &mut {}", prm.name, ty_text(p, &prm.ty)),
                Mode::OutRef => format!("{}: &out {}", prm.name, ty_text(p, &prm.ty)),
            }
        }
    }
}
fn e_text(p: &Prog, e: &E) -> String {
    match e {
        E::Lit(v, t) => lit_text(*v, *t),
        E::LitB(b) => b.to_string(),
        E::LitF(v, t) => {
            let s = if *v == v.trunc() && v.abs() < 1e15 { format!("{v:.1}") } else { format!("{v}") };
            if *t == 0 && !s.contains('.') { format!("{s}.0") } else { s }
        }
        E::Var(n) => n.clone(),
        E::Field(n, f) => format!("{n}.{}", if *f == 0 { "a" } else { "b" }),
        E::Len(n) => format!("{n}.len"),
        E::Index(n, i) => format!("{n}[{}]", e_text(p, i)),
        E::Bin(op, frm, _t, a, b) => {
            let (x, y) = (e_text(p, a), e_text(p, b));
            let base = match op {
                BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::Div => "/", BinOp::Mod => "%",
                BinOp::Shl => "<<", BinOp::Shr => ">>", BinOp::And => "&", BinOp::Or => "|", BinOp::Xor => "^",
                _ => "?",
            };
            let suf = if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                match frm { Frm::Wrap => "%", Frm::Sat => "|", Frm::Checked => "?", Frm::Exact => "" }
            } else { "" };
            if *frm == Frm::Checked { format!("({x} {base}{suf} {y})?") }
            else if matches!(op, BinOp::Shl) && *frm == Frm::Wrap { format!("({x} <<% {y})") }
            else { format!("({x} {base}{suf} {y})") }
        }
        E::Cmp(op, a, b) => {
            let o = match op { BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<", BinOp::Le => "<=", BinOp::Gt => ">", _ => ">=" };
            format!("({} {o} {})", e_text(p, a), e_text(p, b))
        }
        E::Logic(op, a, b) => format!("({} {} {})", e_text(p, a), if *op == BinOp::AndB { "&&" } else { "||" }, e_text(p, b)),
        E::Not(a) => format!("(!{})", e_text(p, a)),
        E::Neg(frm, _t, a) => match frm {
            Frm::Wrap => format!("(0 -% {})", e_text(p, a)),
            Frm::Sat => format!("(0 -| {})", e_text(p, a)),
            Frm::Checked => format!("(0 -? {})?", e_text(p, a)),
            Frm::Exact => format!("(- {})", e_text(p, a)),
        },
        E::BitNot(_t, a) => format!("(~{})", e_text(p, a)),
        E::As(a, t) => format!("({} as {})", e_text(p, a), ty_or_t(*t)),
        E::WrapTo(a, t) => format!("wrap::[{}]({})", ty_or_t(*t), e_text(p, a)),
        E::SatTo(a, t) => format!("saturate::[{}]({})", ty_or_t(*t), e_text(p, a)),
        E::ConvertTo(a, t) => format!("convert::[{}]({})?", ty_or_t(*t), e_text(p, a)),
        E::BitsAs(a, t) => format!("bits_as::[{}]({})", ty_or_t(*t), e_text(p, a)),
        E::Call(f, args, gen) => {
            let g = match gen { Some((n, tn)) => format!("::[{n}, {tn}]"), None => String::new() };
            let sigp = &p.fns[*f].sig;
            let a: Vec<String> = args.iter().zip(sigp.params.iter()).map(|(x, prm)| {
                let named = prm.ty == Ty::Bool && (matches!(x, E::LitB(..)) || matches!(x, E::Var(n) if n != &prm.name));
                if named { format!("{}: {}", prm.name, e_text(p, x)) } else { e_text(p, x) }
            }).collect();
            format!("{}{}({})", p.fns[*f].sig.name, g, a.join(", "))
        }
        E::Closure(_) => String::new(),
        E::IfE(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", e_text(p, c), e_text(p, a), e_text(p, b)),
        E::OptSome(a) => format!(".some({})", e_text(p, a)),
        E::OptNone(_) => ".none".into(),
        E::MatchOpt(v, sv, a, b) => format!("match {v} {{ .some({sv}) => {}; .none => {}; }}", e_text(p, a), e_text(p, b)),
        E::OptOr(a, d) => format!("{}.or({})", e_text(p, a), e_text(p, d)),
        E::OptIsSome(v) => format!("{v}.is_some()"),
        E::RecLit(a, b) => format!("{}(a: {}, b: {})", rec_name(p), e_text(p, a), e_text(p, b)),
        E::WrapLit(a, b) => format!("{}(a: {}, b: {})", wrap_name(p), e_text(p, a), e_text(p, b)),
        E::ArrLit(xs, _e) => format!("[{}]", xs.iter().map(|x| e_text(p, x)).collect::<Vec<_>>().join(", ")),
        E::Min(a, b) => format!("{}.min({})", e_text(p, a), e_text(p, b)),
        E::Max(a, b) => format!("{}.max({})", e_text(p, a), e_text(p, b)),
        E::Abs(a, _) => { let t = e_text(p, a); let neg = match &**a { E::Lit(M::S(v), _) if *v < 0 => format!("-({t})"), _ => format!("-{t}") }; format!("(if {t} < 0 {{ {neg} }} else {{ {t} }})") },
        E::SameBits(a, b) => format!("same_bits({}, {})", e_text(p, a), e_text(p, b)),
        E::FloatOf(a, t) => format!("({}, {})", e_text(p, a), if *t == 0 { "f32" } else { "f64" }).replace(", ", " as "),
        E::SatFloat(a, t) => format!("saturate::[{}]({})", ity(*t), e_text(p, a)),
        E::RoundInt(a, t) => format!("float.to_integer::[{}]({}, .nearest)?", ity(*t), e_text(p, a)),
        E::ApplyCap(body, arg) => format!("applyu(|v| {}, {})", e_text(p, body), e_text(p, arg)),
        E::GetOr(v, i, d) => format!("(if {} < {v}.len {{ {v}[{}] }} else {{ {} }})", e_text(p, i), e_text(p, i), e_text(p, d)),
        E::GetOrLe(v, i, d) => format!("(if {} <= {v}.len {{ {v}[{}] }} else {{ {} }})", e_text(p, i), e_text(p, i), e_text(p, d)),
        E::ListCreate(room, e) => format!("List.create::[{}]({})", ity(*e), e_text(p, room)),
        E::ListLen(n) => format!("{n}.len"),
        E::ListItem(n, i) => format!("{n}.items()[{}]", e_text(p, i)),
        E::RoundFloat(a, t) => format!("float.round_to::[{}]({}, .nearest)", if *t == 0 { "f32" } else { "f64" }, e_text(p, a)),
        E::Try(a) => format!("{}?", e_text(p, a)),
        E::DerefVar(n) => format!("*{n}"),
    }
}
fn ce_text(p: &Prog, c: &CE) -> String {
    match c {
        CE::Lit(v) => match v { M::S(x) => x.to_string(), M::U(x) => x.to_string() },
        CE::Prog(e) => e_text(p, e),
        CE::Old(x) => format!("old({})", ce_text(p, x)),
        CE::Bin(o, a, b) => {
            let (x, y) = (ce_text(p, a), ce_text(p, b));
            match *o { "<<" => format!("({x} << {y})"), _ => format!("({x} {o} {y})") }
        }
        CE::Field(n, f) => format!("{n}.{}", if *f == 0 { "a" } else { "b" }),
        CE::IndexC(n, i) => format!("{n}[{}]", ce_text(p, i)),
        CE::LenC(n) => format!("{n}.len"),
        CE::SumOf(v, i, lo, hi) => format!("sum_of({i} in {} ..< {}: {v}[{i}])", ce_text(p, lo), ce_text(p, hi)),
        CE::Written(n) => format!("written({n})"),
        CE::SameBitsC(a, b) => format!("same_bits({}, {})", ce_text(p, a), ce_text(p, b)),
        CE::Smallest => "bits.smallest::[T]()".to_string(),
        CE::Largest => "bits.largest::[T]()".to_string(),
        CE::Width => "bits.width::[T]()".to_string(),
    }
}
fn c_text(p: &Prog, c: &C) -> String {
    match c {
        C::Cmp(o, a, b) => format!("{} {o} {}", ce_text(p, a), ce_text(p, b)),
        C::And(a, b) => format!("({} && {})", c_text(p, a), c_text(p, b)),
        C::Or(a, b) => format!("({} || {})", c_text(p, a), c_text(p, b)),
        C::Not(a) => format!("(!{})", c_text(p, a)),
        C::Imp(a, b) => format!("({} ==> {})", c_text(p, a), c_text(p, b)),
        C::Forall(v, lo, hi, b) => format!("forall {v} in {} ..< {}: {}", ce_text(p, lo), ce_text(p, hi), c_text(p, b)),
        C::Exists(v, lo, hi, b) => format!("exists {v} in {} ..< {}: {}", ce_text(p, lo), ce_text(p, hi), c_text(p, b)),
        C::Truthy(x) => ce_text(p, x),
    }
}
fn body_text(p: &Prog, ss: &[S], ind: &str) -> String {
    let mut o = String::new();
    for s in ss { o += &s_text(p, s, ind); }
    o
}
fn stmt_value(p: &Prog, e: &E) -> String {
    match e {
        E::IfE(c, a, b) => format!("if {} {{ {} }} else {{ {} }} ", e_text(p, c), e_text(p, a), e_text(p, b)),
        E::GetOr(v, i, d) => format!("if {} < {v}.len {{ {v}[{}] }} else {{ {} }} ", e_text(p, i), e_text(p, i), e_text(p, d)),
        E::GetOrLe(v, i, d) => format!("if {} <= {v}.len {{ {v}[{}] }} else {{ {} }} ", e_text(p, i), e_text(p, i), e_text(p, d)),
        E::MatchOpt(..) => format!("{} ", e_text(p, e)),
        E::Abs(a, _) => { let t = e_text(p, a); let neg = match &**a { E::Lit(M::S(v), _) if *v < 0 => format!("-({t})"), _ => format!("-{t}") }; format!("if {t} < 0 {{ {neg} }} else {{ {t} }} ") },
        _ => format!("{}; ", e_text(p, e)),
    }
}
fn s_text(p: &Prog, s: &S, ind: &str) -> String {
    match s {
        S::Let(n, t, e) => format!("let {n}: {} = {}", ty_text(p, t), stmt_value(p, e)),
        S::LetMut(n, t, e) => format!("let mut {n}: {} = {}", ty_text(p, t), stmt_value(p, e)),
        S::Assign(n, e) => format!("{n} = {}", stmt_value(p, e)),
        S::Aug(n, o, _t, e) => format!("{n} {o} {}", stmt_value(p, e)),
        S::AssignField(n, f, e) => format!("{n}.{} = {}", if *f == 0 { "a" } else { "b" }, stmt_value(p, e)),
        S::AssignIndex(n, i, e) => format!("{n}[{}] = {}", e_text(p, i), stmt_value(p, e)),
        S::IfS(c, a, b) => {
            let mut o = format!("if {} {{ ", e_text(p, c));
            o += &body_text(p, a, ind);
            o += "} ";
            if !b.is_empty() { o += "else { "; o += &body_text(p, b, ind); o += "} "; }
            o
        }
        S::Return(e) => format!("return {}", stmt_value(p, e)),
        S::ReturnUnit => "return; ".into(),
        S::Fail => "fail Overflow(); ".into(),
        S::Break => "break; ".into(),
        S::Continue => "continue; ".into(),
        S::For(v, lo, hi, incl, inv, b) => {
            let mut o = format!("for {v} in {} {} {} ", e_text(p, lo), if *incl { "..=" } else { "..<" }, e_text(p, hi));
            if let Some(c) = inv { o += &format!("invariant {} ", c_text(p, c)); }
            o += "{ "; o += &body_text(p, b, ind); o += "} "; o
        }
        S::ForElem(v, src, inv, b) => {
            let mut o = format!("for {v} in &{src} ");
            if let Some(c) = inv { o += &format!("invariant {} ", c_text(p, c)); }
            o += "{ "; o += &body_text(p, b, ind); o += "} "; o
        }
        S::While(v, c, inv, dec, b, bounded) => {
            let _ = v;
            let mut o = format!("while {} ", e_text(p, c));
            if let Some((bound, els)) = bounded { o += &format!("bounded {} ", e_text(p, bound)); }
            if let Some(ic) = inv { o += &format!("invariant {} ", c_text(p, ic)); }
            if let Some(d) = dec { o += &format!("decreases {} ", e_text(p, d)); }
            o += "{ "; o += &body_text(p, b, ind);
            o += "} ";
            if let Some((_, els)) = bounded { o += "else { "; o += &body_text(p, els, ind); o += "} "; }
            o
        }
        S::BoundedLoop(bound, b, els) => {
            let mut o = format!("loop bounded {} {{ ", e_text(p, bound));
            o += &body_text(p, b, ind);
            o += "} else { "; o += &body_text(p, els, ind); o += "} "; o
        }
        S::Assert(c) => format!("assert {}; ", c_text(p, c)),
        S::Check(c, els) => { let mut o = format!("check {} else {{ ", e_text(p, c)); o += &body_text(p, els, ind); o += "} "; o }
        S::LetQ(n, t, e) => format!("let {n}: {} = {}?; ", ty_text(p, t), match e { E::Try(i) => e_text(p, i), _ => e_text(p, e) }),
        S::LetElse(n, t, e, els) => { let mut o = format!("let mut {n}: {} = {} else {{ ", ty_text(p, t), e_text(p, e)); o += &body_text(p, els, ind); o += "} "; o }
        S::LetSome(n, v) => format!("let .some({n}) = {v}; "),
        S::MatchOptStmt(v, sv, a, b) => {
            let mut o = format!("match {v} {{ .some({sv}) => {{ ");
            o += &body_text(p, a, ind);
            o += "} .none => { ";
            o += &body_text(p, b, ind);
            o += "} } ";
            o
        }
        S::Defer(b) => { let mut o = "defer { ".to_string(); o += &body_text(p, b, ind); o += "} "; o }
        S::DeferElse(b) => { let mut o = "defer else { ".to_string(); o += &body_text(p, b, ind); o += "} "; o }
        S::Block(b) => { let mut o = "{ ".to_string(); o += &body_text(p, b, ind); o += "} "; o }
        S::ListPush(n, e) => format!("{n}.push({}) else fail Overflow(); ", e_text(p, e)),
        S::ListPop(n, l, els) => { let mut o = format!("let {n} = {l}.pop() else {{ "); o += &body_text(p, els, ind); o += "} "; o }
        S::ListFree(n) => format!("{n}.free(); "),
        S::ListClear(n) => format!("{n}.clear(); "),
        S::CallStmt(f, args, gen) => format!("{}; ", e_text(p, &E::Call(*f, args.clone(), *gen))),
        S::SliceFill(n, lo, hi, v) => format!("{n}[{} ..< {}].fill({}); ", e_text(p, lo), e_text(p, hi), e_text(p, v)),
        S::SwapIdx(n, i, j) => format!("{n}.swap({}, {}); ", e_text(p, i), e_text(p, j)),
    }
}
fn fn_text(p: &Prog, f: &FnDef) -> String {
    let s = &f.sig;
    let mut o = String::new();
    if s.pub_ { o += "pub "; }
    o += "fn ";
    if s.class == Class::GenArith {
        o += &s.name;
        o += &format!("[T: {}]", if s.gen_bound == 2 { "register_word" } else { "integer" });
    } else if let Some((nn, tn)) = s.generic { o += &s.name; o += &format!("[N: usize in 4 ..= 8, T: integer]"); let _ = (nn, tn); }
    else { o += &s.name; }
    let params: Vec<String> = if s.class == Class::GenArith {
        vec!["a: T".into(), "b: T".into(), "n: u32".into()]
    } else if s.generic.is_some() {
        vec!["xs: &[N]T".into(), "d: T".into()]
    } else {
        s.params.iter().map(|x| param_text(p, x)).collect()
    };
    o += &format!("({})", params.join(", "));
    let _ = &s.ret;
    if s.class == Class::GenArith || s.generic.is_some() { o += " -> T"; } else { o += &format!(" -> {}", ty_text(p, &s.ret)); }
    if let Ty::Bool = s.ret { }
    if s.has_else { o += " else Overflow"; }
    if let Some(rc) = &s.requires { o += &format!(" requires {}", c_text(p, rc)); }
    for c in &s.ensures { o += &format!(" ensures {}", c_text(p, c)); }
    for c in &s.ensures_else { o += &format!(" ensures else {}", c_text(p, c)); }
    if s.uses_alloc { o += " uses allocate"; }
    if let Some(dd) = &s.decreases { o += &format!(" decreases {dd}"); }
    o += " { ";
    o += &body_text(p, &f.body, "");
    o += "}";
    o
}
pub(crate) fn prog_lines(p: &Prog) -> Vec<String> {
    let mut lines = vec![];
    if p.use_rec {
        lines.push(format!("pub record {} {{ pub a: {}; pub b: {}; invariant {}; }}", rec_name(p), ity(p.rec_t), ity(p.rec_t), c_text(p, &p.rec_inv)));
    }
    if p.use_wrap {
        if let Some(w) = &p.wrap_inv {
            lines.push(format!("pub record {} {{ pub a: {}; pub b: {}; invariant {}; }}", wrap_name(p), rec_name(p), ity(p.rec_t), c_text(p, w)));
        }
    }
    for f in &p.fns { lines.push(fn_text(p, f)); }
    lines
}
pub(crate) const FILE_HEAD: &str = "use std.list.List;\npub type CapU = fn(v: u32) -> u32;\nfn applyu[F: CapU](f: F, v: u32) -> u32 { return f(v); }\n";

// ---------------- the interpreter (its own; never vc's eval) ----------------

#[derive(Clone, Debug, PartialEq)]
enum V { I(M), B(bool), O(Option<Box<V>>), R(Box<V>, Box<V>), A(Vec<V>), F(f64, u8), L(Vec<V>) }
type Env = BTreeMap<String, Rc<RefCell<V>>>;
fn cell(v: V) -> Rc<RefCell<V>> { Rc::new(RefCell::new(v)) }
fn zero_val(t: &Ty) -> V {
    match t {
        Ty::Int(i) => V::I(mmin(*i)),
        Ty::Bool => V::B(false),
        Ty::Opt(_) => V::O(None),
        Ty::Rec => V::R(Box::new(V::I(M::U(0))), Box::new(V::I(M::U(0)))),
        Ty::Slice(_) | Ty::MutSlice(_) | Ty::OutSlice(_) | Ty::Arr(_, _) | Ty::ArrRec(_) => V::A(vec![]),
        Ty::Float(f) => V::F(0.0, *f),
        Ty::List(_) | Ty::ListRec => V::L(vec![]),
        Ty::Wrap => V::R(Box::new(V::R(Box::new(V::I(M::U(0))), Box::new(V::I(M::U(0))))), Box::new(V::I(M::U(0)))),
    }
}
#[derive(Clone, Debug)]
struct Obs { res: V, old: BTreeMap<String, V>, written: BTreeMap<String, usize> }
struct Ctx {
    depth: usize, budget: u64, obs: BTreeMap<usize, Vec<Obs>>, checkfalse: bool, collect: bool, fail_obs: BTreeMap<usize, Vec<Obs>>,
}
struct Frame {
    fnidx: usize, env: Env, old_env: Env, defers: Vec<(Vec<S>, bool)>, written: BTreeMap<String, usize>,
    /// The integer type a generic function of `GenArith` is judged at; an operation written with
    /// the marker type 255 stands for a value of that type.
    gt: Option<u8>,
}
fn tt(frame: &Frame, t: u8) -> u8 { if t == 255 { frame.gt.unwrap_or(2) } else { t } }
fn ty_or_t(t: u8) -> String { if t == 255 { "T".to_string() } else { ity(t).to_string() } }
enum Flow { Bad(Finding), Fail, Break, Continue, Return(V), Normal, Skip }
type Res<T> = Result<T, Flow>;
fn bad(kind: Kind, frame: &Frame, p: &Prog, msg: &str) -> Flow {
    Flow::Bad(Finding { kind, msg: msg.to_string(), fn_name: p.fns[frame.fnidx].sig.name.clone() })
}
fn dom(v: M, t: u8) -> M {
    if isigned(t) { M::S(v.as_i128().unwrap_or(if v.is_neg() { i128::MIN } else { i128::MAX })) }
    else { M::U(v.as_u128().unwrap_or(u128::MAX)) }
}
fn math_bin(op: BinOp, a: M, b: M) -> Option<M> {
    if let (Some(x), Some(y)) = (a.as_i128(), b.as_i128()) {
        return Some(M::S(match op {
            BinOp::Add => x.checked_add(y)?, BinOp::Sub => x.checked_sub(y)?, BinOp::Mul => x.checked_mul(y)?,
            BinOp::Div => { if y == 0 { return None; } x.checked_div(y)? }
            BinOp::Mod => { if y == 0 { return None; } x.checked_rem(y)? }
            _ => return None,
        }));
    }
    if let (Some(x), Some(y)) = (a.as_u128(), b.as_u128()) {
        return Some(M::U(match op {
            BinOp::Add => x.checked_add(y)?, BinOp::Sub => x.checked_sub(y)?, BinOp::Mul => x.checked_mul(y)?,
            BinOp::Div => { if y == 0 { return None; } x / y }
            BinOp::Mod => { if y == 0 { return None; } x % y }
            _ => return None,
        }));
    }
    None
}
fn bits_of(v: M) -> u128 { match v { M::S(x) => x as u128, M::U(x) => x } }
fn apply_int(op: BinOp, frm: Frm, t: u8, a: M, b: M, frame: &Frame, p: &Prog) -> Res<V> {
    match op {
        BinOp::Div | BinOp::Mod => {
            if b == M::U(0) || b == M::S(0) { return Err(bad(Kind::Div, frame, p, "division by zero")); }
            if a == mmin(t) && b == M::S(-1) { return Err(bad(Kind::Div, frame, p, "smallest divided by -1")); }
            let r = math_bin(op, a, b).ok_or_else(|| bad(Kind::Overflow, frame, p, "division overflow"))?;
            if !in_range(r, t) { return Err(bad(Kind::Overflow, frame, p, "division overflow")); }
            Ok(V::I(dom(r, t)))
        }
        BinOp::Shl | BinOp::Shr => {
            let cnt = b.as_u128();
            let cnt = match cnt { Some(c) if !b.is_neg() => c, _ => return Err(bad(Kind::Shift, frame, p, "negative shift count")) };
            if cnt >= ibits(t) as u128 { return Err(bad(Kind::Shift, frame, p, "shift by the width or more")); }
            let c = cnt as u32;
            if op == BinOp::Shr {
                let r = if isigned(t) { M::S(a.as_i128().unwrap_or(0) >> c) } else { M::U(bits_of(a) >> c) };
                return Ok(V::I(dom(r, t)));
            }
            if frm == Frm::Wrap { return Ok(V::I(wrap_m(M::U(bits_of(a) << c), t))); }
            let r = math_bin(BinOp::Mul, a, M::U(1u128 << c.min(127))).ok_or_else(|| bad(Kind::Overflow, frame, p, "shift overflow"))?;
            if !in_range(r, t) { return Err(bad(Kind::Overflow, frame, p, "shift overflow")); }
            Ok(V::I(dom(r, t)))
        }
        BinOp::And | BinOp::Or | BinOp::Xor => {
            let (x, y) = (bits_of(a), bits_of(b));
            let r = match op { BinOp::And => x & y, BinOp::Or => x | y, _ => x ^ y };
            Ok(V::I(wrap_m(M::U(r), t)))
        }
        _ => {
            let r = math_bin(op, a, b);
            match frm {
                Frm::Exact => {
                    let r = r.ok_or_else(|| bad(Kind::Overflow, frame, p, &format!("overflow {op:?} in {}", ity(t))))?;
                    if !in_range(r, t) { return Err(bad(Kind::Overflow, frame, p, &format!("overflow {op:?}={r:?} in {}", ity(t)))); }
                    Ok(V::I(dom(r, t)))
                }
                Frm::Wrap => {
                    let (x, y) = (bits_of(a), bits_of(b));
                    let r = match op { BinOp::Add => x.wrapping_add(y), BinOp::Sub => x.wrapping_sub(y), BinOp::Mul => x.wrapping_mul(y), _ => 0 };
                    Ok(V::I(wrap_m(M::U(r), t)))
                }
                Frm::Sat => {
                    match r { Some(v) => Ok(V::I(dom(sat_m(v, t), t))),
                        None => {
                            let neg = match op {
                                BinOp::Mul => a.is_neg() != b.is_neg(),
                                BinOp::Sub => a.cmp_m(b) == std::cmp::Ordering::Less && a.is_neg() || b.as_i128().map_or(false, |y| y > 0) && a.as_i128().map_or(false, |x| x < 0),
                                _ => a.is_neg() || b.is_neg(),
                            };
                            Ok(V::I(if neg { mmin(t) } else { mmax(t) }))
                        } }
                }
                Frm::Checked => {
                    match r { Some(v) if in_range(v, t) => Ok(V::I(dom(v, t))), _ => Err(Flow::Fail) }
                }
            }
        }
    }
}
fn as_int(v: &V) -> Option<M> { if let V::I(m) = v { Some(*m) } else { None } }
fn as_bool(v: &V) -> Option<bool> { if let V::B(b) = v { Some(*b) } else { None } }
fn as_float(v: &V) -> Option<f64> { if let V::F(x, _) = v { Some(*x) } else { None } }
fn float_cmp(op: BinOp, a: f64, b: f64) -> bool {
    match op {
        BinOp::Eq => a == b, BinOp::Ne => a != b, BinOp::Lt => a < b, BinOp::Le => a <= b,
        BinOp::Gt => a > b, _ => a >= b,
    }
}
fn rnd32(x: f64) -> f64 { x as f32 as f64 }
fn tick(ctx: &mut Ctx, frame: &Frame, p: &Prog) -> Res<()> {
    ctx.budget = ctx.budget.saturating_sub(1);
    if ctx.budget == 0 { return Err(bad(Kind::Measure, frame, p, "run too long")); }
    Ok(())
}
fn eval(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, e: &E) -> Res<V> {
    match e {
        E::Lit(v, _) => Ok(V::I(*v)),
        E::LitB(b) => Ok(V::B(*b)),
        E::LitF(v, t) => Ok(V::F(if *t == 0 { rnd32(*v) } else { *v }, *t)),
        E::Var(n) => Ok(frame.env.get(n).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?),
        E::Field(n, f) => {
            let v = frame.env.get(n).ok_or(Flow::Skip)?.borrow().clone();
            match v { V::R(a, b) => Ok(if *f == 0 { *a } else { *b }), _ => Err(bad(Kind::Assert, frame, p, "field of a non-record")) }
        }
        E::Len(n) => {
            let c = frame.env.get(n).ok_or(Flow::Skip)?;
            let g = c.borrow();
            Ok(V::I(M::U(match &*g { V::A(xs) => xs.len() as u128, V::L(xs) => xs.len() as u128, _ => 0 })))
        }
        E::Index(n, ei) => {
            let iv = eval(p, ctx, frame, ei)?;
            let i = as_int(&iv).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "index not a number"))?;
            let c = frame.env.get(n).ok_or(Flow::Skip)?;
            let g = c.borrow();
            let xs = match &*g { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "index of a non-array")) };
            if i >= xs.len() as u128 { return Err(bad(Kind::Index, frame, p, &format!("index {i} of length {}", xs.len()))); }
            Ok(xs[i as usize].clone())
        }
        E::Bin(op, frm, t, a, b) => {
            tick(ctx, frame, p)?;
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            match (as_float(&x), as_float(&y)) {
                (Some(fa), Some(fb)) => {
                    let r = match op { BinOp::Add => fa + fb, BinOp::Sub => fa - fb, BinOp::Mul => fa * fb, BinOp::Div => fa / fb, _ => f64::NAN };
                    Ok(V::F(if matches!(x, V::F(_, 0)) { rnd32(r) } else { r }, if matches!(x, V::F(_, 0)) { 0 } else { 1 }))
                }
                _ => {
                    let (ma, mb) = (as_int(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?, as_int(&y).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?);
                    apply_int(*op, *frm, tt(frame, *t), ma, mb, frame, p)
                }
            }
        }
        E::Cmp(op, a, b) => {
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            Ok(V::B(match (&x, &y) {
                (V::F(fa, _), V::F(fb, _)) => float_cmp(*op, *fa, *fb),
                (V::B(ba), V::B(bb)) => match op { BinOp::Eq => ba == bb, BinOp::Ne => ba != bb, _ => false },
                _ => {
                    let (ma, mb) = (as_int(&x).unwrap_or(M::S(0)), as_int(&y).unwrap_or(M::S(0)));
                    let c = ma.cmp_m(mb);
                    match op { BinOp::Eq => c == std::cmp::Ordering::Equal, BinOp::Ne => c != std::cmp::Ordering::Equal, BinOp::Lt => c == std::cmp::Ordering::Less, BinOp::Le => c != std::cmp::Ordering::Greater, BinOp::Gt => c == std::cmp::Ordering::Greater, _ => c != std::cmp::Ordering::Less }
                }
            }))
        }
        E::Logic(op, a, b) => {
            let x = eval(p, ctx, frame, a)?;
            let xb = as_bool(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "bool expected"))?;
            if *op == BinOp::AndB && !xb { return Ok(V::B(false)); }
            if *op == BinOp::OrB && xb { return Ok(V::B(true)); }
            let y = eval(p, ctx, frame, b)?;
            Ok(V::B(as_bool(&y).ok_or_else(|| bad(Kind::Assert, frame, p, "bool expected"))?))
        }
        E::Not(a) => Ok(V::B(!as_bool(&eval(p, ctx, frame, a)?).ok_or_else(|| bad(Kind::Assert, frame, p, "bool expected"))?)),
        E::Neg(frm, t, a) => {
            let x = eval(p, ctx, frame, a)?;
            if let Some(f) = as_float(&x) { return Ok(V::F(-f, if matches!(x, V::F(_, 0)) { 0 } else { 1 })); }
            let m = as_int(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?;
            apply_int(BinOp::Sub, *frm, tt(frame, *t), M::U(0), m, frame, p)
        }
        E::BitNot(t, a) => {
            let x = eval(p, ctx, frame, a)?;
            let m = as_int(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?;
            Ok(V::I(wrap_m(M::U(!bits_of(m)), tt(frame, *t))))
        }
        E::As(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            if let Some(f) = as_float(&x) { let _ = f; return Err(bad(Kind::Conv, frame, p, "float as int")); }
            let m = as_int(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?;
            let t = tt(frame, *t);
            if !in_range(m, t) { return Err(bad(Kind::Overflow, frame, p, "conversion out of range")); }
            Ok(V::I(dom(m, t)))
        }
        E::WrapTo(a, t) => Ok(V::I(wrap_m(as_int(&eval(p, ctx, frame, a)?).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?, tt(frame, *t)))),
        E::SatTo(a, t) => Ok(V::I(dom(sat_m(as_int(&eval(p, ctx, frame, a)?).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?, tt(frame, *t)), tt(frame, *t)))),
        E::ConvertTo(a, t) => {
            let m = as_int(&eval(p, ctx, frame, a)?).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?;
            let t = tt(frame, *t);
            if !in_range(m, t) { return Err(Flow::Fail); }
            Ok(V::I(dom(m, t)))
        }
        E::BitsAs(a, t) => Ok(V::I(wrap_m(M::U(bits_of(as_int(&eval(p, ctx, frame, a)?).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?)), tt(frame, *t)))),
        E::Call(f, args, gen) => {
            let mut bound: Vec<(Rc<RefCell<V>>, Mode)> = vec![];
            let sig = &p.fns[*f].sig;
            for (i, prm) in sig.params.iter().enumerate() {
                let ae = &args[i];
                if prm.mode == Mode::ByVal {
                    let v = eval(p, ctx, frame, ae)?;
                    bound.push((cell(v), Mode::ByVal));
                } else if let E::Var(n) = ae {
                    let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
                    bound.push((c, prm.mode.clone()));
                } else {
                    let v = eval(p, ctx, frame, ae)?;
                    bound.push((cell(v), prm.mode.clone()));
                }
            }
            call_bound(p, ctx, *f, bound, *gen, false, frame)
        }
        E::Closure(_) => Err(bad(Kind::Assert, frame, p, "closure value")),
        E::IfE(c, a, b) => {
            if as_bool(&eval(p, ctx, frame, c)?).ok_or_else(|| bad(Kind::Assert, frame, p, "bool expected"))? { eval(p, ctx, frame, a) } else { eval(p, ctx, frame, b) }
        }
        E::OptSome(a) => {
            let v = eval(p, ctx, frame, a)?;
            if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, frame, p, "record invariant in a union at construction")); }
            Ok(V::O(Some(Box::new(v))))
        }
        E::OptNone(_) => Ok(V::O(None)),
        E::MatchOpt(v, sv, a, b) => {
            let val = frame.env.get(v).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            match val {
                V::O(Some(payload)) => {
                    let had = frame.env.insert(sv.clone(), cell(*payload));
                    let r = eval(p, ctx, frame, a);
                    match had { Some(h) => { frame.env.insert(sv.clone(), h); } None => { frame.env.remove(sv); } }
                    r
                }
                _ => eval(p, ctx, frame, b),
            }
        }
        E::OptOr(a, d) => {
            let x = eval(p, ctx, frame, a)?;
            match x { V::O(Some(v)) => Ok(*v), _ => eval(p, ctx, frame, d) }
        }
        E::OptIsSome(v) => {
            let val = frame.env.get(v).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            Ok(V::B(matches!(val, V::O(Some(_)))))
        }
        E::RecLit(a, b) => {
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            let r = V::R(Box::new(x), Box::new(y));
            if !deep_ok(p, &r) { return Err(bad(Kind::Invariant, frame, p, "record invariant at construction")); }
            Ok(r)
        }
        E::WrapLit(a, b) => {
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            let r = V::R(Box::new(x), Box::new(y));
            if !deep_ok(p, &r) { return Err(bad(Kind::Invariant, frame, p, "record invariant at construction")); }
            Ok(r)
        }
        E::ArrLit(xs, _) => {
            let mut o = vec![];
            for x in xs { o.push(eval(p, ctx, frame, x)?); }
            if !deep_ok(p, &V::A(o.clone())) { return Err(bad(Kind::Invariant, frame, p, "record invariant in an array at construction")); }
            Ok(V::A(o))
        }
        E::Min(a, b) | E::Max(a, b) => {
            let is_min = matches!(e, E::Min(_, _));
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            if let (Some(fa), Some(fb)) = (as_float(&x), as_float(&y)) {
                let r = if fa.is_nan() && !fb.is_nan() { y.clone() } else if fb.is_nan() && !fa.is_nan() { x.clone() }
                    else if fa.is_nan() && fb.is_nan() { V::F(fa, if matches!(x, V::F(_, 0)) { 0 } else { 1 }) }
                    else { let less = fa < fb || (fa == 0.0 && fb == 0.0 && fa.is_sign_negative() && !fb.is_sign_negative()); if (is_min && less) || (!is_min && !less && fa > fb) { x.clone() } else if is_min { if fb < fa || (fa == 0.0 && fb == 0.0 && fb.is_sign_negative()) { y.clone() } else { x.clone() } } else if fa > fb { x.clone() } else { y.clone() } };
                return Ok(r);
            }
            let (ma, mb) = (as_int(&x).unwrap_or(M::S(0)), as_int(&y).unwrap_or(M::S(0)));
            Ok(if (is_min && ma.cmp_m(mb) != std::cmp::Ordering::Greater) || (!is_min && ma.cmp_m(mb) != std::cmp::Ordering::Less) { x } else { y })
        }
        E::Abs(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            if let Some(f) = as_float(&x) { return Ok(V::F(f.abs(), if matches!(x, V::F(_, 0)) { 0 } else { 1 })); }
            let m = as_int(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "number expected"))?;
            let r = match m { M::S(v) => if v < 0 { v.checked_neg().map(M::S) } else { Some(M::S(v)) }, M::U(v) => Some(M::U(v)) };
            match r { Some(r) if in_range(r, tt(frame, *t)) => Ok(V::I(dom(r, tt(frame, *t)))), _ => Err(bad(Kind::Overflow, frame, p, "abs overflow")) }
        }
        E::SameBits(a, b) => {
            let (x, y) = (eval(p, ctx, frame, a)?, eval(p, ctx, frame, b)?);
            Ok(V::B(same_bits_v(&x, &y)))
        }
        E::FloatOf(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            let f = match &x {
                V::I(m) => {
                    let fv = match m { M::S(v) => *v as f64, M::U(v) => *v as f64 };
                    if *t == 0 {
                        let r = rnd32(fv);
                        if as_int(&x).map_or(true, |mm| !float_exact(mm, r)) { return Err(bad(Kind::Conv, frame, p, "int to float not exact")); }
                        r
                    } else {
                        if as_int(&x).map_or(true, |mm| !float_exact(mm, fv)) { return Err(bad(Kind::Conv, frame, p, "int to float not exact")); }
                        fv
                    }
                }
                V::F(f, _) => if *t == 0 { rnd32(*f) } else { *f },
                _ => return Err(bad(Kind::Assert, frame, p, "number expected")),
            };
            Ok(V::F(f, *t))
        }
        E::SatFloat(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            match &x {
                V::F(f, _) => {
                    if f.is_nan() { return Ok(V::I(mmin(*t))); }
                    let r = f.round();
                    let m = if r < 0.0 { M::S(r as i128) } else { match float_to_u128(r) { Some(u) => M::U(u), None => mmax(*t) } };
                    Ok(V::I(dom(sat_m(m, *t), *t)))
                }
                V::I(m) => Ok(V::I(dom(sat_m(*m, *t), *t))),
                _ => Err(bad(Kind::Assert, frame, p, "number expected")),
            }
        }
        E::RoundInt(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            let f = as_float(&x).ok_or_else(|| bad(Kind::Assert, frame, p, "float expected"))?;
            if !f.is_finite() { return Err(Flow::Fail); }
            let r = round_ties_even(f);
            let m = if r < 0.0 { if r < i128::MIN as f64 { return Err(Flow::Fail); } M::S(r as i128) } else { match float_to_u128(r) { Some(u) => M::U(u), None => return Err(Flow::Fail) } };
            let t = tt(frame, *t);
            if !in_range(m, t) { return Err(Flow::Fail); }
            Ok(V::I(dom(m, t)))
        }
        E::ApplyCap(body, arg) => {
            let v = eval(p, ctx, frame, arg)?;
            let had = frame.env.insert("v".into(), cell(v));
            let r = eval(p, ctx, frame, body);
            match had { Some(h) => { frame.env.insert("v".into(), h); } None => { frame.env.remove("v"); } }
            r
        }
        E::Try(a) => eval(p, ctx, frame, a),
        E::DerefVar(n) => Ok(frame.env.get(n).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?),
        E::ListCreate(_, _) => Ok(V::L(vec![])),
        E::ListLen(n) => {
            let v = frame.env.get(n).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            Ok(V::I(M::U(match v { V::L(xs) => xs.len() as u128, _ => 0 })))
        }
        E::ListItem(n, ei) => {
            let iv = eval(p, ctx, frame, ei)?;
            let i = as_int(&iv).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::ListBad, frame, p, "list index"))?;
            let v = frame.env.get(n).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            match &v { V::L(xs) => if (i as usize) < xs.len() { Ok(xs[i as usize].clone()) } else { Err(bad(Kind::ListBad, frame, p, "list index outside")) }, _ => Err(bad(Kind::ListBad, frame, p, "items of non-list")) }
        }
        E::RoundFloat(a, t) => {
            let x = eval(p, ctx, frame, a)?;
            match &x {
                V::F(f, _) => Ok(V::F(if *t == 0 { rnd32(*f) } else { *f }, *t)),
                V::I(m) => Ok(V::F(if *t == 0 { rnd32(match m { M::S(v) => *v as f64, M::U(v) => *v as f64 }) } else { match m { M::S(v) => *v as f64, M::U(v) => *v as f64 } }, *t)),
                _ => Err(bad(Kind::Assert, frame, p, "round of non-number")),
            }
        }
        E::GetOrLe(v, i, d) => {
            let iv = eval(p, ctx, frame, i)?;
            let idx = as_int(&iv).and_then(|m| m.as_u128()).unwrap_or(u128::MAX);
            let base = frame.env.get(v).map(|c| c.borrow().clone()).ok_or_else(|| bad(Kind::Assert, frame, p, "unbound"))?;
            let xs = match &base { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "get on non-array")) };
            if idx <= xs.len() as u128 {
                if idx >= xs.len() as u128 { return Err(bad(Kind::Index, frame, p, "index at the length behind a <= guard")); }
                Ok(xs[idx as usize].clone())
            } else { eval(p, ctx, frame, d) }
        }
        E::GetOr(v, i, d) => {
            let iv = eval(p, ctx, frame, i)?;
            let idx = as_int(&iv).and_then(|m| m.as_u128()).unwrap_or(u128::MAX);
            let base = frame.env.get(v).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            let xs = match &base { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "get on non-array")) };
            if idx < xs.len() as u128 { Ok(xs[idx as usize].clone()) } else { eval(p, ctx, frame, d) }
        }
    }
}
fn float_to_u128(f: f64) -> Option<u128> { if f < 0.0 || f >= 340282366920938463463374607431768211456.0 { None } else { Some(f as u128) } }
fn float_exact(m: M, f: f64) -> bool {
    match m { M::S(v) => f == v as f64 && f.fract() == 0.0, M::U(v) => f == v as f64 && f.fract() == 0.0 }
}
fn round_ties_even(f: f64) -> f64 {
    let fl = f.floor();
    let diff = f - fl;
    if diff < 0.5 { fl } else if diff > 0.5 { fl + 1.0 } else if (fl as i128) % 2 == 0 { fl } else { fl + 1.0 }
}
fn same_bits_v(a: &V, b: &V) -> bool {
    match (a, b) {
        (V::I(x), V::I(y)) => x == y,
        (V::B(x), V::B(y)) => x == y,
        (V::F(x, t), V::F(y, u)) => t == u && (if *t == 0 { (*x as f32).to_bits() == (*y as f32).to_bits() } else { x.to_bits() == y.to_bits() }),
        (V::O(x), V::O(y)) => match (x, y) { (None, None) => true, (Some(u), Some(w)) => same_bits_v(u, w), _ => false },
        (V::R(x1, y1), V::R(x2, y2)) => same_bits_v(x1, x2) && same_bits_v(y1, y2),
        (V::A(x), V::A(y)) | (V::L(x), V::L(y)) => x.len() == y.len() && x.iter().zip(y).all(|(u, w)| same_bits_v(u, w)),
        _ => false,
    }
}
fn rec_ok(p: &Prog, v: &V) -> bool {
    let V::R(a, b) = v else { return true };
    let mut env: Env = BTreeMap::new();
    env.insert("a".into(), cell((**a).clone()));
    env.insert("b".into(), cell((**b).clone()));
    let mut ctx = Ctx { depth: 0, budget: 10000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
    let mut fr = Frame { fnidx: 0, env: env.clone(), old_env: env, defers: vec![], written: BTreeMap::new(), gt: None };
    let _ = &mut ctx;
    matches!(eval_c(p, &mut ctx, &mut fr, &p.rec_inv, true), Some(true) | None)
}
fn wrap_ok(p: &Prog, v: &V) -> bool {
    let Some(w) = &p.wrap_inv else { return true };
    let V::R(inner, b) = v else { return true };
    let mut env: Env = BTreeMap::new();
    env.insert("a".into(), cell((**inner).clone()));
    env.insert("b".into(), cell((**b).clone()));
    let mut ctx = Ctx { depth: 0, budget: 10000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
    let mut fr = Frame { fnidx: 0, env: env.clone(), old_env: env, defers: vec![], written: BTreeMap::new(), gt: None };
    matches!(eval_c(p, &mut ctx, &mut fr, w, true), Some(true) | None)
}
/// Every record invariant inside a value, at any depth: in a union, an array, a list or a record field.
fn deep_ok(p: &Prog, v: &V) -> bool {
    match v {
        V::R(a, _) if matches!(**a, V::R(..)) => wrap_ok(p, v) && deep_ok(p, a),
        V::R(..) => rec_ok(p, v),
        V::O(Some(x)) => deep_ok(p, x),
        V::A(xs) | V::L(xs) => xs.iter().all(|x| deep_ok(p, x)),
        _ => true,
    }
}
/// The invariants of the places a loop head assumes whole, at the end of a pass and at break and continue: the
/// places the pass changed, against what stood there at the head. A place already broken at the head keeps
/// its obligation if the pass changes it and leaves it broken: the checker owes every root the pass touches.
fn owed_ok(p: &Prog, frame: &Frame, pre: &BTreeMap<String, V>) -> Res<()> {
    for (n, was) in pre {
        if let Some(c) = frame.env.get(n) {
            let now = c.borrow().clone();
            if now != *was && !deep_ok(p, &now) {
                return Err(bad(Kind::Invariant, frame, p, "record invariant at the end of a pass"));
            }
        }
    }
    Ok(())
}
fn snap(env: &Env) -> BTreeMap<String, V> {
    env.iter().map(|(k, c)| (k.clone(), c.borrow().clone())).collect()
}
fn run_defers(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, failed: bool) -> Res<()> {
    let ds = std::mem::take(&mut frame.defers);
    for (body, elseonly) in ds.iter().rev() {
        if *elseonly && !failed { continue; }
        match exec_block(p, ctx, frame, body) {
            Ok(()) => {}
            Err(Flow::Normal) => {}
            Err(f) => return Err(f),
        }
    }
    Ok(())
}
fn call_bound(p: &Prog, ctx: &mut Ctx, f: usize, bound: Vec<(Rc<RefCell<V>>, Mode)>, gen: Option<(u32, &'static str)>, entry: bool, caller: &Frame) -> Res<V> {
    if ctx.depth > 300 { return Err(bad(Kind::Measure, caller, p, "recursion too deep")); }
    let sig = &p.fns[f].sig;
    let mut env: Env = BTreeMap::new();
    let mut written: BTreeMap<String, usize> = BTreeMap::new();
    for (prm, (c, _m)) in sig.params.iter().zip(bound.iter()) {
        env.insert(prm.name.clone(), c.clone());
        if prm.mode == Mode::OutRef { written.insert(prm.name.clone(), 0); }
    }
    if let Some((n, _)) = gen { env.insert("N".into(), cell(V::I(M::U(n as u128)))); }
    let old_env: Env = env.iter().map(|(k, c)| (k.clone(), cell(c.borrow().clone()))).collect();
    let mut frame = Frame { fnidx: f, env, old_env, defers: vec![], written, gt: gen.and_then(|(_, n)| ITYS.iter().position(|x| x.0 == n).map(|i| i as u8)) };
    // type invariant of record arguments, and the written requires of the callee at a call
    for prm in &sig.params {
        let v = frame.env[&prm.name].borrow().clone();
        if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, caller, p, "record invariant on the argument")); }
    }
    if !entry {
        if let Some(rc) = &sig.requires {
            if matches!(eval_c(p, ctx, &mut frame, rc, false), Some(false)) {
                return Err(bad(Kind::Requires, caller, p, &format!("requires of {}", sig.name)));
            }
        }
    }
    ctx.depth += 1;
    let out = exec_block(p, ctx, &mut frame, &p.fns[f].body);
    ctx.depth -= 1;
    match out {
        Ok(()) | Err(Flow::Normal) => {
            run_defers(p, ctx, &mut frame, false)?;
            let rv = frame.env.get("__ret").map(|c| c.borrow().clone()).unwrap_or_else(|| zero_val(&sig.ret));
            finish_call(p, ctx, &mut frame, f, Ok(rv))
        }
        Err(Flow::Return(v)) => {
            run_defers(p, ctx, &mut frame, false)?;
            finish_call(p, ctx, &mut frame, f, Ok(v))
        }
        Err(Flow::Fail) => {
            let r = run_defers(p, ctx, &mut frame, true);
            if let Err(fl) = r { return Err(fl); }
            finish_call(p, ctx, &mut frame, f, Err(Flow::Fail))
        }
        Err(fl) => Err(fl),
    }
}
fn finish_call(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, f: usize, out: Res<V>) -> Res<V> {
    let sig = &p.fns[f].sig;
    match &out {
        Ok(rv) => {
            frame.env.insert("result".into(), cell(rv.clone()));
            // The invariant is owed where others see the value again: on a result and on a
            // borrowed parameter. A dead local that only this function could see is not.
            for prm in &sig.params {
                if matches!(prm.mode, Mode::Ref | Mode::MutRef | Mode::OutRef) {
                    if let Some(c) = frame.env.get(&prm.name) {
                        let v = c.borrow().clone();
                        if !deep_ok(p, &v) {
                            return Err(bad(Kind::Invariant, frame, p, "record invariant at the return"));
                        }
                    }
                }
            }
            // In a clause a parameter is the value the caller gave, also where the body set it anew.
            for prm in &sig.params {
                if let Some(c) = frame.old_env.get(&prm.name) { frame.env.insert(prm.name.clone(), c.clone()); }
            }
            for c in &sig.ensures {
                if matches!(eval_c(p, ctx, frame, c, false), Some(false)) {
                    if std::env::var("CONDFUZZ_TRACE").is_ok() { eprintln!("ensures-fail {} result={rv:?} clause={c:?}", sig.name); }
                    return Err(bad(Kind::Ensures, frame, p, &format!("ensures of {}", sig.name)));
                }
            }
            if !deep_ok(p, rv) { return Err(bad(Kind::Invariant, frame, p, "record invariant of the result")); }
            if ctx.collect {
                let old: BTreeMap<String, V> = frame.old_env.iter().map(|(k, c)| (k.clone(), c.borrow().clone())).collect();
                ctx.obs.entry(f).or_default().push(Obs { res: rv.clone(), old, written: frame.written.clone() });
            }
            Ok(rv.clone())
        }
        Err(Flow::Fail) => {
            if ctx.collect {
                let old: BTreeMap<String, V> = frame.old_env.iter().map(|(k, c)| (k.clone(), c.borrow().clone())).collect();
                ctx.fail_obs.entry(f).or_default().push(Obs { res: V::I(M::U(0)), old, written: frame.written.clone() });
            }
            frame.env.insert("error".into(), cell(V::I(M::U(0))));
            for prm in &sig.params {
                if matches!(prm.mode, Mode::Ref | Mode::MutRef | Mode::OutRef) {
                    if let Some(c) = frame.env.get(&prm.name) {
                        if !deep_ok(p, &c.borrow().clone()) {
                            return Err(bad(Kind::Invariant, frame, p, "record invariant at the fail exit"));
                        }
                    }
                }
                if let Some(c) = frame.old_env.get(&prm.name) { frame.env.insert(prm.name.clone(), c.clone()); }
            }
            for c in &sig.ensures_else {
                if matches!(eval_c(p, ctx, frame, c, false), Some(false)) {
                    return Err(bad(Kind::Ensures, frame, p, &format!("ensures else of {}", sig.name)));
                }
            }
            Err(Flow::Fail)
        }
        Err(fl) => Err(match fl { Flow::Bad(b) => Flow::Bad(b.clone()), _ => Flow::Fail }),
    }
}
fn eval_unbounded(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, e: &E) -> Res<M> {
    // A measure is a clause: its integers have no width.
    match e {
        E::Lit(v, _) => Ok(*v),
        E::Var(n) => {
            let v = frame.env.get(n).map(|c| c.borrow().clone()).ok_or_else(|| bad(Kind::Measure, frame, p, "measure variable"))?;
            as_int(&v).ok_or_else(|| bad(Kind::Measure, frame, p, "measure not a number"))
        }
        E::Bin(op, _, _, a, b) => {
            let (x, y) = (eval_unbounded(p, ctx, frame, a)?, eval_unbounded(p, ctx, frame, b)?);
            math_bin(*op, x, y).ok_or_else(|| bad(Kind::Measure, frame, p, "measure overflow"))
        }
        E::Len(n) => Ok(M::U(frame.env.get(n).map(|c| match &*c.borrow() { V::A(xs) => xs.len() as u128, V::L(xs) => xs.len() as u128, _ => 0 }).unwrap_or(0))),
        _ => {
            let v = eval(p, ctx, frame, e)?;
            as_int(&v).ok_or_else(|| bad(Kind::Measure, frame, p, "measure not a number"))
        }
    }
}
fn exec_block(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, ss: &[S]) -> Res<()> {
    // A defer stands in its block: it runs at the end of the block that holds it, in reverse
    // order, an else defer only where the block leaves by a failure.
    let mark = frame.defers.len();
    let mut r = Ok(());
    for s in ss {
        tick(ctx, frame, p)?;
        r = exec_stmt(p, ctx, frame, s);
        if r.is_err() { break; }
    }
    let failed = matches!(r, Err(Flow::Fail));
    let mut ds: Vec<(Vec<S>, bool)> = frame.defers.drain(mark..).collect();
    ds.reverse();
    for (b, else_only) in ds {
        if else_only && !failed { continue; }
        let dr = exec_block(p, ctx, frame, &b);
        if r.is_ok() {
            if let Err(e) = dr { return Err(e); }
        }
    }
    r
}
fn exec_stmt(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, s: &S) -> Res<()> {
    match s {
        S::Let(n, _t, e) | S::LetMut(n, _t, e) => { let v = eval(p, ctx, frame, e)?; frame.env.insert(n.clone(), cell(v)); Ok(()) }
        S::Assign(n, e) => {
            let v = eval(p, ctx, frame, e)?;
            if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, frame, p, "record invariant moved into a place")); }
            match frame.env.get_mut(n) { Some(c) => { *c.borrow_mut() = v; Ok(()) } None => Err(Flow::Skip) }
        }
        S::Aug(n, o, t, e) => {
            let cur = frame.env.get(n).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            let rhs = eval(p, ctx, frame, e)?;
            let (ma, mb) = (as_int(&cur).ok_or_else(|| bad(Kind::Assert, frame, p, "aug number"))?, as_int(&rhs).ok_or_else(|| bad(Kind::Assert, frame, p, "aug number"))?);
            let t = *t;
            let (op, frm) = match *o { "+=" => (BinOp::Add, Frm::Exact), "+%=" => (BinOp::Add, Frm::Wrap), "+|=" => (BinOp::Add, Frm::Sat), "-=" => (BinOp::Sub, Frm::Exact), "-%=" => (BinOp::Sub, Frm::Wrap), "*=" => (BinOp::Mul, Frm::Exact), "*%=" => (BinOp::Mul, Frm::Wrap), "%=" => (BinOp::Mod, Frm::Exact), _ => (BinOp::Add, Frm::Exact) };
            let v = apply_int(op, frm, t, ma, mb, frame, p)?;
            if let Some(c) = frame.env.get(n) { *c.borrow_mut() = v; }
            Ok(())
        }
        S::AssignField(n, f, e) => {
            let v = eval(p, ctx, frame, e)?;
            if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, frame, p, "record invariant moved into a field")); }
            let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
            let mut g = c.borrow_mut();
            match &mut *g { V::R(a, b) => { if *f == 0 { **a = v; } else { **b = v; } Ok(()) } _ => Err(bad(Kind::Assert, frame, p, "field of non-record")) }
        }
        S::AssignIndex(n, ei, e) => {
            let iv = eval(p, ctx, frame, ei)?;
            let i = as_int(&iv).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "index not a number"))?;
            let v = eval(p, ctx, frame, e)?;
            if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, frame, p, "record invariant moved into an element")); }
            let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
            let mut g = c.borrow_mut();
            let xs = match &mut *g { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "index of non-array")) };
            if i >= xs.len() as u128 { return Err(bad(Kind::Index, frame, p, "store outside")); }
            xs[i as usize] = v;
            drop(g);
            if let Some(w) = frame.written.get_mut(n) { if i as usize == *w { *w += 1; } }
            Ok(())
        }
        S::IfS(c, a, b) => {
            if as_bool(&eval(p, ctx, frame, c)?).ok_or_else(|| bad(Kind::Assert, frame, p, "bool expected"))? { exec_block(p, ctx, frame, a) } else { exec_block(p, ctx, frame, b) }
        }
        S::Return(e) => { let v = eval(p, ctx, frame, e)?; frame.env.insert("__ret".into(), cell(v.clone())); Err(Flow::Return(v)) }
        S::ReturnUnit => Err(Flow::Return(zero_val(&Ty::Bool))),
        S::Fail => Err(Flow::Fail),
        S::Break => Err(Flow::Break),
        S::Continue => Err(Flow::Continue),
        S::For(v, lo, hi, incl, inv, body) => {
            let (lov, hiv) = (eval(p, ctx, frame, lo)?, eval(p, ctx, frame, hi)?);
            let (lom, him) = (as_int(&lov).ok_or_else(|| bad(Kind::Assert, frame, p, "for bound"))?, as_int(&hiv).ok_or_else(|| bad(Kind::Assert, frame, p, "for bound"))?);
            let trip = if lom.cmp_m(him) == std::cmp::Ordering::Greater { 0u128 } else { him.as_u128().unwrap_or(0).saturating_sub(lom.as_u128().unwrap_or(0)) + if *incl { 1 } else { 0 } };
            if trip > 20000 { return Err(Flow::Skip); }
            let mut cur = lom;
            let had = frame.env.get(v).cloned();
            loop {
                let done = if *incl { cur.cmp_m(him) == std::cmp::Ordering::Greater } else { cur.cmp_m(him) != std::cmp::Ordering::Less };
                frame.env.insert(v.clone(), cell(V::I(cur)));
                if let Some(ic) = inv {
                    if matches!(eval_c(p, ctx, frame, ic, false), Some(false)) { return Err(bad(Kind::Invariant, frame, p, "loop invariant")); }
                }
                if done { break; }
                let pre: BTreeMap<String, V> = snap(&frame.env);
                match exec_block(p, ctx, frame, body) {
                    Ok(()) | Err(Flow::Continue) => { owed_ok(p, frame, &pre)?; }
                    Err(Flow::Break) => { owed_ok(p, frame, &pre)?; break; }
                    Err(f) => { restore_var(frame, v, had); return Err(f); }
                }
                cur = match (cur, 1i128) { (M::S(x), _) => M::S(x + 1), (M::U(x), _) => M::U(x + 1) };
            }
            restore_var(frame, v, had);
            Ok(())
        }
        S::ForElem(v, src, inv, body) => {
            let base = frame.env.get(src).map(|c| c.borrow().clone()).ok_or_else(|| bad(Kind::Assert, frame, p, "for source"))?;
            let xs = match base { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "for over non-array")) };
            if xs.len() > 20000 { return Err(Flow::Skip); }
            let had = frame.env.get(v).cloned();
            for (i, x) in xs.iter().enumerate() {
                frame.env.insert(v.clone(), cell(x.clone()));
                frame.env.insert("__idx".into(), cell(V::I(M::U(i as u128))));
                if let Some(ic) = inv { if matches!(eval_c(p, ctx, frame, ic, false), Some(false)) { return Err(bad(Kind::Invariant, frame, p, "loop invariant")); } }
                let pre: BTreeMap<String, V> = snap(&frame.env);
                match exec_block(p, ctx, frame, body) {
                    Ok(()) | Err(Flow::Continue) => { owed_ok(p, frame, &pre)?; }
                    Err(Flow::Break) => { owed_ok(p, frame, &pre)?; break; }
                    Err(f) => { restore_var(frame, v, had); return Err(f); }
                }
            }
            restore_var(frame, v, had);
            Ok(())
        }
        S::While(_v, c, inv, dec, body, bounded) => {
            let bound = match bounded { Some((b, _)) => Some(as_int(&eval(p, ctx, frame, b)?).and_then(|m| m.as_u128()).unwrap_or(0)), None => None };
            let mut prev: Option<M> = None;
            let mut passes: u64 = 0;
            loop {
                if let Some(ic) = inv { if matches!(eval_c(p, ctx, frame, ic, false), Some(false)) { return Err(bad(Kind::Invariant, frame, p, "loop invariant")); } }
                if !as_bool(&eval(p, ctx, frame, c)?).ok_or_else(|| bad(Kind::Assert, frame, p, "while condition"))? { break; }
                if let Some(d) = dec {
                    let mm = eval_unbounded(p, ctx, frame, d)?;
                    if mm.is_neg() { return Err(bad(Kind::Measure, frame, p, "measure below zero")); }
                    if let Some(pr) = prev { if mm.cmp_m(pr) != std::cmp::Ordering::Less { return Err(bad(Kind::Measure, frame, p, "measure does not fall")); } }
                    prev = Some(mm);
                }
                if let (Some(bd), Some((_, els))) = (bound, bounded) {
                    if passes >= bd as u64 { exec_block(p, ctx, frame, els)?; break; }
                }
                passes += 1;
                if passes > 20000 { return Err(bad(Kind::Measure, frame, p, "while passes too many")); }
                let pre: BTreeMap<String, V> = snap(&frame.env);
                match exec_block(p, ctx, frame, body) {
                    Ok(()) | Err(Flow::Continue) => { owed_ok(p, frame, &pre)?; }
                    Err(Flow::Break) => { owed_ok(p, frame, &pre)?; break; }
                    Err(f) => return Err(f),
                }
            }
            Ok(())
        }
        S::BoundedLoop(bound, body, els) => {
            let bd = as_int(&eval(p, ctx, frame, bound)?).and_then(|m| m.as_u128()).unwrap_or(0);
            for _ in 0..bd.min(20000) {
                let pre: BTreeMap<String, V> = snap(&frame.env);
                match exec_block(p, ctx, frame, body) {
                    Ok(()) | Err(Flow::Continue) => { owed_ok(p, frame, &pre)?; }
                    Err(Flow::Break) => { owed_ok(p, frame, &pre)?; return Ok(()); }
                    Err(f) => return Err(f),
                }
            }
            if bd > 20000 { return Err(bad(Kind::Measure, frame, p, "bounded loop too many")); }
            exec_block(p, ctx, frame, els)
        }
        S::Assert(c) => {
            if matches!(eval_c(p, ctx, frame, c, false), Some(false)) {
                if std::env::var("CONDFUZZ_TRACE").is_ok() { eprintln!("assert-fail {} clause={c:?}", p.fns[frame.fnidx].sig.name); }
                return Err(bad(Kind::Assert, frame, p, "assert"));
            }
            Ok(())
        }
        S::Check(c, els) => {
            let v = eval(p, ctx, frame, c)?;
            if !as_bool(&v).ok_or_else(|| bad(Kind::Assert, frame, p, "check condition"))? {
                ctx.checkfalse = true;
                exec_block(p, ctx, frame, els)?;
            }
            Ok(())
        }
        S::LetQ(n, _t, e) => { let v = eval(p, ctx, frame, e)?; frame.env.insert(n.clone(), cell(v)); Ok(()) }
        S::LetElse(n, t, e, els) => {
            match eval(p, ctx, frame, e) {
                Ok(v) => { frame.env.insert(n.clone(), cell(v)); Ok(()) }
                Err(Flow::Fail) => {
                    match exec_block(p, ctx, frame, els) {
                        Ok(()) => { frame.env.insert(n.clone(), cell(zero_val(t))); Ok(()) }
                        Err(f) => Err(f),
                    }
                }
                Err(f) => Err(f),
            }
        }
        S::LetSome(n, v) => {
            let val = frame.env.get(v).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            match val { V::O(Some(x)) => { frame.env.insert(n.clone(), cell(*x)); Ok(()) } _ => Err(bad(Kind::OptUnwrap, frame, p, "unwrap of none")) }
        }
        S::MatchOptStmt(v, sv, a, b) => {
            let val = frame.env.get(v).map(|c| c.borrow().clone()).ok_or(Flow::Skip)?;
            match val {
                V::O(Some(payload)) => { let had = frame.env.insert(sv.clone(), cell(*payload)); let r = exec_block(p, ctx, frame, a); restore_env(frame, sv, had); r }
                _ => exec_block(p, ctx, frame, b),
            }
        }
        S::Defer(b) => { frame.defers.push((b.clone(), false)); Ok(()) }
        S::DeferElse(b) => { frame.defers.push((b.clone(), true)); Ok(()) }
        S::Block(b) => exec_block(p, ctx, frame, b),
        S::ListPush(n, e) => {
            let v = eval(p, ctx, frame, e)?;
            if !deep_ok(p, &v) { return Err(bad(Kind::Invariant, frame, p, "record invariant pushed into a list")); }
            let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
            let mut g = c.borrow_mut();
            match &mut *g { V::L(xs) => { if xs.len() >= 10000 { return Err(Flow::Fail); } xs.push(v); Ok(()) } _ => Err(bad(Kind::ListBad, frame, p, "push on non-list")) }
        }
        S::ListPop(n, l, els) => {
            let c = frame.env.get(l).cloned().ok_or(Flow::Skip)?;
            let popped = { let mut g = c.borrow_mut(); match &mut *g { V::L(xs) => xs.pop(), _ => None } };
            match popped { Some(v) => { frame.env.insert(n.clone(), cell(v)); Ok(()) } None => exec_block(p, ctx, frame, els) }
        }
        S::ListFree(n) => { if let Some(c) = frame.env.get(n) { let mut g = c.borrow_mut(); if let V::L(xs) = &mut *g { xs.clear(); } } Ok(()) }
        S::ListClear(n) => { if let Some(c) = frame.env.get(n) { let mut g = c.borrow_mut(); if let V::L(xs) = &mut *g { xs.clear(); } } Ok(()) }
        S::CallStmt(f, args, gen) => { eval(p, ctx, frame, &E::Call(*f, args.clone(), *gen))?; Ok(()) }
        S::SliceFill(n, lo, hi, v) => {
            let (lm, hm) = (as_int(&eval(p, ctx, frame, lo)?).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "range"))?, as_int(&eval(p, ctx, frame, hi)?).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "range"))?);
            let val = eval(p, ctx, frame, v)?;
            if !deep_ok(p, &val) { return Err(bad(Kind::Invariant, frame, p, "record invariant filled into an array")); }
            let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
            let mut g = c.borrow_mut();
            let xs = match &mut *g { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "fill non-array")) };
            if lm > hm || hm > xs.len() as u128 { return Err(bad(Kind::Index, frame, p, "fill range outside")); }
            for i in lm as usize..hm as usize { xs[i] = val.clone(); }
            drop(g);
            if let Some(w) = frame.written.get_mut(n) { if lm == 0 { *w = (*w).max(hm as usize); } }
            Ok(())
        }
        S::SwapIdx(n, ei, ej) => {
            let i = as_int(&eval(p, ctx, frame, ei)?).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "swap"))?;
            let j = as_int(&eval(p, ctx, frame, ej)?).and_then(|m| m.as_u128()).ok_or_else(|| bad(Kind::Index, frame, p, "swap"))?;
            let c = frame.env.get(n).cloned().ok_or(Flow::Skip)?;
            let mut g = c.borrow_mut();
            let xs = match &mut *g { V::A(xs) => xs, V::L(xs) => xs, _ => return Err(bad(Kind::Assert, frame, p, "swap non-array")) };
            if i >= xs.len() as u128 || j >= xs.len() as u128 { return Err(bad(Kind::Index, frame, p, "swap outside")); }
            xs.swap(i as usize, j as usize);
            Ok(())
        }
    }
}
fn restore_var(frame: &mut Frame, v: &str, had: Option<Rc<RefCell<V>>>) {
    match had { Some(c) => { frame.env.insert(v.into(), c); } None => { frame.env.remove(v); } }
}
fn restore_env(frame: &mut Frame, v: &str, had: Option<Rc<RefCell<V>>>) { restore_var(frame, v, had); }
fn eval_ce(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, ce: &CE, old: bool) -> Option<M> {
    match ce {
        CE::Lit(v) => Some(*v),
        CE::Prog(e) => {
            let saved = if old { std::mem::replace(&mut frame.env, frame.old_env.clone()) } else { return eval_ce_prog(p, ctx, frame, e); };
            let r = eval_ce_prog(p, ctx, frame, e);
            frame.env = saved;
            r
        }
        CE::Old(x) => eval_ce(p, ctx, frame, x, true),
        CE::Bin(o, a, b) => {
            let (x, y) = (eval_ce(p, ctx, frame, a, old)?, eval_ce(p, ctx, frame, b, old)?);
            clause_bin(*o, x, y)
        }
        CE::Field(n, f) => {
            let env = if old { &frame.old_env } else { &frame.env };
            let v = env.get(n)?.borrow().clone();
            match v { V::R(a, b) => as_int(if *f == 0 { &a } else { &b }), _ => None }
        }
        CE::IndexC(n, i) => {
            let iv = eval_ce(p, ctx, frame, i, old)?;
            let idx = iv.as_u128()?;
            let env = if old { &frame.old_env } else { &frame.env };
            let v = env.get(n)?.borrow().clone();
            let xs = match &v { V::A(xs) => xs, V::L(xs) => xs, _ => return None };
            xs.get(idx as usize).and_then(as_int)
        }
        CE::LenC(n) => {
            let env = if old { &frame.old_env } else { &frame.env };
            let v = env.get(n)?.borrow().clone();
            Some(M::U(match v { V::A(xs) => xs.len() as u128, V::L(xs) => xs.len() as u128, _ => return None }))
        }
        CE::SumOf(v, i, lo, hi) => {
            let (l, h) = (eval_ce(p, ctx, frame, lo, old)?.as_i128()?, eval_ce(p, ctx, frame, hi, old)?.as_i128()?);
            if h - l > 10000 || l > h { return if l > h { Some(M::S(0)) } else { None }; }
            let env = if old { &frame.old_env } else { &frame.env };
            let base = env.get(v)?.borrow().clone();
            let xs = match &base { V::A(xs) => xs, V::L(xs) => xs, _ => return None };
            let mut sum: i128 = 0;
            for k in l..h {
                let el = xs.get(k as usize).and_then(as_int)?.as_i128()?;
                sum = sum.checked_add(el)?;
                let _ = i;
            }
            Some(M::S(sum))
        }
        CE::Written(n) => frame.written.get(n).map(|w| M::U(*w as u128)),
        CE::SameBitsC(a, b) => {
            let (x, y) = (eval_ce(p, ctx, frame, a, old)?, eval_ce(p, ctx, frame, b, old)?);
            Some(M::U(if x == y { 1 } else { 0 }))
        }
        CE::Smallest => frame.gt.map(mmin),
        CE::Largest => frame.gt.map(mmax),
        CE::Width => frame.gt.map(|t| M::U(ibits(t) as u128)),
    }
}
fn eval_ce_prog(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, e: &E) -> Option<M> {
    // A clause reads values; a program expression read here is a variable, field, index or length
    // in what the generator writes, so its overflow rules do not apply a second time.
    match e {
        E::Var(n) => frame.env.get(n).and_then(|c| match &*c.borrow() { V::B(b) => Some(M::U(if *b { 1 } else { 0 })), v => as_int(v) }),
        E::Field(n, f) => eval_ce(p, ctx, frame, &CE::Field(n.clone(), *f), false),
        E::Index(n, i) => {
            let iv = eval(p, ctx, frame, i).ok()?;
            let idx = as_int(&iv)?.as_u128()?;
            let v = frame.env.get(n)?.borrow().clone();
            let xs = match &v { V::A(xs) => xs, V::L(xs) => xs, _ => return None };
            xs.get(idx as usize).and_then(as_int)
        }
        E::Len(n) => eval_ce(p, ctx, frame, &CE::LenC(n.clone()), false),
        E::Lit(v, _) => Some(*v),
        _ => { let v = eval(p, ctx, frame, e).ok()?; if let V::B(b) = v { Some(M::U(if b { 1 } else { 0 })) } else { as_int(&v) } }
    }
}
fn clause_bin(o: &str, a: M, b: M) -> Option<M> {
    match o {
        "<<" | ">>" => {
            let c = b.as_u128()? as u32;
            if c > 127 { return None; }
            if o == "<<" { return math_bin(BinOp::Mul, a, M::U(1u128.checked_shl(c)?)); }
            return match a { M::S(x) => Some(M::S(x >> c)), M::U(x) => Some(M::U(x >> c)) };
        }
        "+" => math_bin(BinOp::Add, a, b),
        "-" => math_bin(BinOp::Sub, a, b),
        "*" => math_bin(BinOp::Mul, a, b),
        "/" => { if b == M::U(0) || b == M::S(0) { None } else { math_bin(BinOp::Div, a, b) } }
        "%" => { if b == M::U(0) || b == M::S(0) { None } else { math_bin(BinOp::Mod, a, b) } }
        "&" => Some(wrap_m(M::U(bits_of(a) & bits_of(b)), 4)),
        "|" => Some(wrap_m(M::U(bits_of(a) | bits_of(b)), 4)),
        _ => None,
    }
}
fn eval_c(p: &Prog, ctx: &mut Ctx, frame: &mut Frame, c: &C, _oldflag: bool) -> Option<bool> {
    match c {
        C::Cmp(o, a, b) => {
            let (x, y) = (eval_ce(p, ctx, frame, a, false)?, eval_ce(p, ctx, frame, b, false)?);
            let ord = x.cmp_m(y);
            Some(match *o {
                "<" => ord == std::cmp::Ordering::Less, "<=" => ord != std::cmp::Ordering::Greater,
                ">" => ord == std::cmp::Ordering::Greater, ">=" => ord != std::cmp::Ordering::Less,
                "==" => ord == std::cmp::Ordering::Equal, "!=" => ord != std::cmp::Ordering::Equal,
                _ => return None,
            })
        }
        C::And(a, b) => {
            let (x, y) = (eval_c(p, ctx, frame, a, false), eval_c(p, ctx, frame, b, false));
            match (x, y) { (Some(false), _) | (_, Some(false)) => Some(false), (Some(true), Some(true)) => Some(true), _ => None }
        }
        C::Or(a, b) => {
            let (x, y) = (eval_c(p, ctx, frame, a, false), eval_c(p, ctx, frame, b, false));
            match (x, y) { (Some(true), _) | (_, Some(true)) => Some(true), (Some(false), Some(false)) => Some(false), _ => None }
        }
        C::Not(a) => eval_c(p, ctx, frame, a, false).map(|x| !x),
        C::Imp(a, b) => {
            let (x, y) = (eval_c(p, ctx, frame, a, false), eval_c(p, ctx, frame, b, false));
            match (x, y) { (Some(false), _) => Some(true), (_, Some(true)) => Some(true), (Some(true), Some(false)) => Some(false), _ => None }
        }
        C::Forall(v, lo, hi, body) | C::Exists(v, lo, hi, body) => {
            let forall = matches!(c, C::Forall(..));
            let (l, h) = (eval_ce(p, ctx, frame, lo, false)?.as_i128()?, eval_ce(p, ctx, frame, hi, false)?.as_i128()?);
            if h - l > 10000 { return None; }
            let had = frame.env.get(v).cloned();
            let mut acc = forall;
            let mut unknown = false;
            for k in l..h {
                frame.env.insert(v.clone(), cell(V::I(M::S(k))));
                let r = eval_c(p, ctx, frame, body, false);
                if forall && r == Some(false) { acc = false; break; }
                if !forall && r == Some(true) { acc = true; break; }
                if r.is_none() { unknown = true; }
            }
            restore_var(frame, v, had);
            if unknown && ((forall && acc) || (!forall && !acc)) { None } else { Some(acc) }
        }
        C::Truthy(x) => eval_ce(p, ctx, frame, x, false).map(|m| m != M::U(0) && m != M::S(0)),
    }
}
// ---------------- generation ----------------

fn li(t: u8, v: i128) -> E { E::Lit(wrap_m(if isigned(t) { M::S(v) } else { M::U(v.max(0) as u128) }, t), t) }
fn lu(t: u8, v: u128) -> E { E::Lit(wrap_m(M::U(v), t), t) }
fn ev(n: &str) -> E { E::Var(n.into()) }
fn lit_only_all(e: &E) -> bool {
    match e {
        E::Lit(..) | E::LitB(_) | E::LitF(..) => true,
        E::Bin(_, _, _, a, b) | E::Cmp(_, a, b) | E::Logic(_, a, b) | E::SameBits(a, b) | E::Min(a, b) | E::Max(a, b) | E::OptOr(a, b) => lit_only_all(a) && lit_only_all(b),
        E::Not(a) | E::Neg(_, _, a) | E::BitNot(_, a) | E::As(a, _) | E::WrapTo(a, _) | E::SatTo(a, _) | E::ConvertTo(a, _) | E::BitsAs(a, _) | E::OptSome(a) | E::Abs(a, _) | E::ApplyCap(a, _) | E::Try(a) | E::RoundFloat(a, _) | E::FloatOf(a, _) | E::SatFloat(a, _) | E::RoundInt(a, _) => lit_only_all(a),
        E::IfE(c, a, b) => lit_only_all(c) && lit_only_all(a) && lit_only_all(b),
        _ => false,
    }
}
fn ebin(op: BinOp, frm: Frm, t: u8, a: E, b: E) -> E { E::Bin(op, frm, t, Box::new(a), Box::new(b)) }
fn ecmp(op: BinOp, a: E, b: E) -> E { E::Cmp(op, Box::new(a), Box::new(b)) }
fn mask_expr(t: u8, a: E, bits: u32) -> E {
    let m = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
    ebin(BinOp::And, Frm::Exact, t, a, lu(t, m))
}
fn mask_mod(t: u8, a: E, k: u128) -> E { ebin(BinOp::Mod, Frm::Exact, t, a, lu(t, k)) }
fn clit(v: i128) -> CE { CE::Lit(M::S(v)) }
fn cc(cl: &'static str, a: CE, b: CE) -> C { C::Cmp(cl, a, b) }
fn cvar(n: &str) -> CE { CE::Prog(ev(n)) }
fn pick_t(r: &mut Rng) -> u8 {
    const POOL: [u8; 20] = [0, 0, 1, 2, 2, 2, 3, 3, 10, 10, 5, 5, 7, 7, 8, 12, 13, 14, 15, 6];
    POOL[r.to(POOL.len())]
}
fn small_k(r: &mut Rng, t: u8) -> i128 {
    let cand = [3i128, 7, 9, 15, 16, 31, 63, 100, 255, 1000];
    let k = cand[r.to(cand.len())];
    let mx = mmax(t).as_i128().unwrap_or(i128::MAX);
    k.min(mx.max(1))
}
fn req_clause(r: &mut Rng, params: &[Param], t: u8) -> (Option<C>, u8) {
    let kind = r.to(10);
    if kind < 3 { return (None, 0); }
    let has_xs = params.iter().any(|p| matches!(p.ty, Ty::Slice(_) | Ty::Arr(_, _)));
    match kind {
        3 | 4 => {
            let k = small_k(r, t);
            let mut parts = vec![cc("<=", cvar("x"), clit(k)), cc("<=", cvar("y"), clit(k))];
            if isigned(t) { parts.push(cc(">=", cvar("x"), clit(-k))); parts.push(cc(">=", cvar("y"), clit(-k))); }
            (Some(parts.into_iter().rev().reduce(|a, b| C::And(Box::new(b), Box::new(a))).unwrap()), 1)
        }
        5 | 6 => {
            let k = small_k(r, t);
            let c = C::And(Box::new(cc("!=", cvar("y"), clit(0))), Box::new(cc("<=", cvar("x"), clit(k))));
            (Some(c), 2)
        }
        7 => {
            let c = C::Or(Box::new(cc("<", cvar("x"), clit(10))), Box::new(cc(">", cvar("x"), clit(-10))));
            let _ = params;
            (Some(c), 1)
        }
        8 if has_xs => {
            let xs = params.iter().find(|p| matches!(p.ty, Ty::Slice(_))).map(|p| p.name.clone()).unwrap_or_else(|| "xs".into());
            (Some(cc("<=", CE::LenC(xs), clit(6))), 3)
        }
        _ => (None, 0),
    }
}
fn core_sig(r: &mut Rng, idx: usize, pidx: usize, class: Class) -> FnSig {
    let t = pick_t(r);
    let mut params = vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(t), mode: Mode::ByVal }, Param { mutable: false, name: "y".into(), ty: Ty::Int(t), mode: Mode::ByVal }];
    if r.x(0.45) { params.push(Param { mutable: false, name: "p".into(), ty: Ty::Bool, mode: Mode::ByVal }); }
    if r.x(0.3) { params.push(Param { mutable: false, name: "o".into(), ty: Ty::Opt(Box::new(Ty::Int(t))), mode: Mode::ByVal }); }
    if r.x(0.3) { params.push(Param { mutable: false, name: "r".into(), ty: Ty::Rec, mode: Mode::ByVal }); }
    if r.x(0.18) { params.push(Param { mutable: false, name: "o2".into(), ty: Ty::Opt(Box::new(Ty::Rec)), mode: Mode::ByVal }); }
    if r.x(0.3) {
        let e = [0u8, 2, 0, 1][r.to(4)];
        if r.x(0.7) { params.push(Param { mutable: false, name: "xs".into(), ty: Ty::Slice(e), mode: Mode::Ref }); }
        else { params.push(Param { mutable: false, name: "xs".into(), ty: Ty::Arr(e, 4), mode: Mode::Ref }); }
    }
    if r.x(0.45) { params[0].mutable = true; }
    if r.x(0.3) { params[1].mutable = true; }
    let ret = match r.to(24) {
        0..=11 => Ty::Int(t),
        12..=15 => Ty::Bool,
        16..=17 => Ty::Opt(Box::new(Ty::Int(t))),
        18 => Ty::Rec,
        19 => Ty::Opt(Box::new(Ty::Rec)),
        20 => Ty::ArrRec(2),
        21 => Ty::Wrap,
        _ => Ty::Int(10),
    };
    let pub_ = r.x(0.55) || idx == 0;
    let has_else = r.x(0.4);
    let (requires, req_kind) = if class == Class::Core { req_clause(r, &params, t) } else { (None, 0) };
    FnSig {
        name: format!("f{pidx}_{idx}"), params, ret, pub_, has_else, requires, ensures: vec![], ensures_else: vec![],
        decreases: None, uses_alloc: false, class, main_t: t, generic: None, req_kind, gen_bound: 0,
    }
}
fn special_sig(r: &mut Rng, idx: usize, pidx: usize, class: Class) -> FnSig {
    let nm = format!("f{pidx}_{idx}");
    let inv_cty: Ty = [Ty::Opt(Box::new(Ty::Rec)), Ty::ArrRec(2), Ty::ArrRec(3), Ty::ListRec, Ty::Wrap][r.to(5) as usize].clone();
    let inv_mode = Mode::MutRef;
    let inv_ret = if inv_cty == Ty::ListRec { Ty::Int(2) } else if r.x(0.3) { inv_cty.clone() } else { Ty::Int(2) };
    let (params, ret, main_t): (Vec<Param>, Ty, u8) = match class {
        Class::InvCont => (vec![Param { mutable: false, name: "c".into(), ty: inv_cty.clone(), mode: inv_mode }, Param { mutable: false, name: "n".into(), ty: Ty::Int(10), mode: Mode::ByVal }], inv_ret, 2),
        Class::Generic => (vec![Param { mutable: false, name: "xs".into(), ty: Ty::Arr(2, 4), mode: Mode::Ref }, Param { mutable: false, name: "d".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::ClosureU => (vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "y".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::Floaty => (vec![Param { mutable: false, name: "a".into(), ty: Ty::Float(0), mode: Mode::ByVal }, Param { mutable: false, name: "b".into(), ty: Ty::Float(1), mode: Mode::ByVal }, Param { mutable: false, name: "n".into(), ty: Ty::Int(0), mode: Mode::ByVal }], Ty::Float(0), 0),
        Class::Listy => (vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "n".into(), ty: Ty::Int(10), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::Outy => (vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "dest".into(), ty: Ty::OutSlice(0), mode: Mode::OutRef }], Ty::Int(10), 2),
        Class::MutSlice => (vec![Param { mutable: false, name: "xs".into(), ty: Ty::MutSlice(2), mode: Mode::MutRef }, Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::Checky => (vec![Param { mutable: false, name: "n".into(), ty: Ty::Int(3), mode: Mode::ByVal }], Ty::Int(3), 3),
        Class::MutOld => (vec![Param { mutable: true, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "y".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::CheckFail => (vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(0), mode: Mode::ByVal }, Param { mutable: false, name: "y".into(), ty: Ty::Int(0), mode: Mode::ByVal }], Ty::Int(0), 0),
        Class::Recur => (vec![Param { mutable: false, name: "n".into(), ty: Ty::Int(10), mode: Mode::ByVal }, Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::Mutual => (vec![Param { mutable: false, name: "n".into(), ty: Ty::Int(10), mode: Mode::ByVal }, Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        // The parameters of a generic arithmetic function: `a` and `b` of the parameter type
        // (written Int(2) here, the instance the judge rewrites them to) and a count.
        Class::GenArith => (vec![Param { mutable: false, name: "a".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "b".into(), ty: Ty::Int(2), mode: Mode::ByVal }, Param { mutable: false, name: "n".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::SeeInv => (vec![Param { mutable: false, name: "x".into(), ty: Ty::Int(2), mode: Mode::ByVal }], Ty::Int(2), 2),
        Class::Core => unreachable!(),
    };
    let _ = r;
    let mut gen_bound = 0u8;
    let (requires, req_kind, decreases, generic, has_else) = match class {
        Class::GenArith => {
            // The variant is the req_kind: what the header owes says what the body may do.
            let variant = r.to(14) as u8;
            gen_bound = if r.x(0.35) { 2 } else { 1 };
            let rc = |c: C| Some(c);
            let (rc, els) = match variant {
                1 => (rc(cc("<=", cvar("a"), CE::Bin("-", Box::new(CE::Largest), Box::new(cvar("b"))))), false),
                2 | 12 => (rc(cc("<", cvar("n"), CE::Width)), false),
                6 => (rc(C::And(Box::new(cc("!=", cvar("b"), clit(0))), Box::new(C::Not(Box::new(C::And(Box::new(cc("==", cvar("a"), CE::Smallest)), Box::new(cc("==", cvar("b"), clit(-1))))))))), false),
                7 => (None, true),
                9 => (rc(C::And(Box::new(cc(">=", cvar("a"), clit(0))), Box::new(cc("<=", cvar("a"), clit(255))))), false),
                13 => (rc(cc("<", CE::Smallest, cvar("a"))), false),
                _ => (None, false),
            };
            (rc, variant, None, Some((u32::MAX, 2)), els)
        }
        Class::Generic => (Some(C::And(Box::new(cc("!=", cvar("d"), clit(0))), Box::new(cc("!=", cvar("d"), clit(-1))))), 2, None, Some((4, 2)), false),
        Class::Listy => (Some(cc("<=", cvar("n"), clit(8))), 1, None, None, true),
        Class::Outy => (None, 3, None, None, false),
        Class::Checky => (Some(C::And(Box::new(cc("!=", cvar("n"), clit(0))), Box::new(cc("==", CE::Bin("%", Box::new(cvar("n")), Box::new(clit(2))), clit(1))))), 2, None, None, true),
        Class::Recur | Class::Mutual => (Some(cc("<=", cvar("n"), clit(24))), 1, Some("n".into()), None, false),
        Class::MutOld => (Some(cc("<=", cvar("x"), clit(1000))), 1, None, None, false),
        Class::CheckFail => (None, 0, None, None, true),
        Class::Floaty => (None, 0, None, None, true),
        Class::InvCont => (None, 0, None, None, r.x(0.5)),
        _ => (None, 0, None, None, false),
    };
    let ensures = if class == Class::Outy {
        vec![C::And(Box::new(cc("==", CE::Written("dest".into()), cvar("result"))), Box::new(cc("<=", cvar("result"), CE::LenC("dest".into()))))]
    } else { vec![] };
    FnSig {
        name: nm, params, ret, pub_: true, has_else, requires, ensures, ensures_else: vec![],
        decreases, uses_alloc: class == Class::Listy || class == Class::InvCont, class, main_t, generic, req_kind, gen_bound,
    }
}
fn gen_sigs(r: &mut Rng, nfn: usize, pidx: usize, constructs: &mut BTreeSet<String>) -> Vec<FnSig> {
    let mut classes: Vec<Class> = vec![];
    let use_recur = r.x(0.35);
    let use_mutual = !use_recur && r.x(0.3) && nfn >= 3;
    if use_recur { classes.push(Class::Recur); }
    if use_mutual { classes.push(Class::Mutual); classes.push(Class::Mutual); constructs.insert("mutual-recursion".into()); }
    let specials = [Class::Generic, Class::ClosureU, Class::Floaty, Class::Listy, Class::Outy, Class::MutSlice, Class::Checky, Class::MutOld, Class::CheckFail, Class::GenArith, Class::InvCont];
    if r.x(0.5) && classes.len() + 1 < nfn && !classes.contains(&Class::InvCont) { classes.push(Class::InvCont); }
    let nspec = if r.x(0.55) { 1 } else { 2 };
    let mut spec_pool: Vec<Class> = specials.to_vec();
    for _ in 0..nspec {
        if classes.len() + 1 >= nfn { break; }
        let i = r.to(spec_pool.len());
        classes.push(spec_pool.remove(i));
    }
    while classes.len() < nfn { classes.push(Class::Core); }
    if use_recur { constructs.insert("recursion".into()); }
    for c in &classes {
        match c {
            Class::Generic => { constructs.insert("generic-const".into()); }
            Class::GenArith => { constructs.insert("generic-arith".into()); }
            Class::ClosureU => { constructs.insert("closure".into()); }
            Class::Floaty => { constructs.insert("float-convert".into()); }
            Class::Listy => { constructs.insert("list".into()); }
            Class::Outy => { constructs.insert("written".into()); }
            Class::MutSlice => { constructs.insert("mut-slice".into()); }
            Class::Checky => { constructs.insert("check-else".into()); }
            Class::CheckFail => { constructs.insert("arith-checked".into()); constructs.insert("ensures-else".into()); }
            Class::MutOld => { constructs.insert("old-clause".into()); constructs.insert("mut-param".into()); }
            Class::InvCont => { constructs.insert("record-in-container".into()); }
            Class::CheckFail => { constructs.insert("arith-checked".into()); constructs.insert("ensures-else".into()); }
            _ => {}
        }
    }
    classes.iter().enumerate().map(|(i, c)| {
        if *c == Class::Core { core_sig(r, i, pidx, Class::Core) } else { special_sig(r, i, pidx, *c) }
    }).collect()
}
fn wrap_invariant(r: &mut Rng) -> C {
    let (a, b) = (cvar("a"), cvar("b"));
    let inner_b = CE::Prog(E::Field("a".into(), 1));
    let inner_a = CE::Prog(E::Field("a".into(), 0));
    match r.to(4) {
        0 => cc("<=", b, inner_b),
        1 => cc("<=", inner_a, b),
        2 => cc("<=", inner_b, CE::Bin("+", Box::new(b), Box::new(clit(1)))),
        _ => cc("==", b, inner_a),
    }
}
fn rec_invariant(r: &mut Rng, t: u8) -> C {
    let (a, b) = (CE::Prog(ev("a")), CE::Prog(ev("b")));
    match r.to(5) {
        0 => cc("<=", a, b),
        1 => cc("<=", CE::Bin("+", Box::new(a), Box::new(b)), clit(small_k(r, t).max(7))),
        2 => cc("<=", b, clit(small_k(r, t).max(3))),
        3 => cc("<=", a, clit(small_k(r, t).max(3))),
        _ => C::And(Box::new(cc("<=", a, b.clone())), Box::new(cc("<=", b, clit(1000)))),
    }
}
struct BG<'a> {
    r: &'a mut Rng, sigs: &'a [FnSig], me: usize, constructs: &'a mut BTreeSet<String>,
    vars: Vec<(String, Ty)>, mutvars: Vec<(String, u8)>, arrays: Vec<(String, u8, usize)>, mut_arrays: Vec<String>, mut_recs: Vec<String>,
    counter: usize, risk: u8, rect: u8, has_else: bool, main_t: u8, deref_vars: BTreeSet<String>, in_loop: usize,
}
impl<'a> BG<'a> {
    fn fresh(&mut self, c: &str) -> String { self.counter += 1; format!("{c}{}", self.counter) }
    fn vref(&self, n: &str) -> E { if self.deref_vars.contains(n) { E::DerefVar(n.into()) } else { ev(n) } }
    fn mark(&mut self, c: &str) { self.constructs.insert(c.into()); }
    fn ivars(&self, t: u8) -> Vec<String> { self.vars.iter().filter(|(_, ty)| *ty == Ty::Int(t)).map(|(n, _)| n.clone()).collect() }
    fn lit_for(&mut self, t: u8) -> E {
        let vals: Vec<M> = {
            let mut v = vec![M::U(0), M::U(1), M::U(2), M::U(3), M::U(5), M::U(7), M::U(10), M::U(15), M::U(16), M::U(100)];
            if !isigned(t) { v.push(mmax(t)); if ibits(t) > 4 { v.push(M::U((1u128 << (ibits(t) - 1)))); } }
            if isigned(t) { v.extend([M::S(-1), M::S(-2), M::S(-7), mmin(t)]); }
            v.into_iter().filter(|m| in_range(*m, t)).collect()
        };
        let m = dom(vals[self.r.to(vals.len())], t);
        E::Lit(m, t)
    }
    fn leaf_int(&mut self, t: u8) -> E {
        let mut opts: Vec<E> = vec![self.lit_for(t)];
        let iv = self.ivars(t);
        if !iv.is_empty() { let v = iv[self.r.to(iv.len())].clone(); opts.push(self.vref(&v)); }
        for (n, ty) in self.vars.clone() {
            if ty == Ty::Rec && t == self.rect { opts.push(E::Field(n.clone(), self.r.to(2) as u8)); let _ = &n; }
        }
        for (n, e, len) in self.arrays.clone() {
            if len > 0 && e == t { opts.push(E::Index(n.clone(), Box::new(lu(10, self.r.to(len) as u128)))); }
        }
        opts[self.r.to(opts.len())].clone()
    }
    fn masked(&mut self, t: u8, a: E, bits: u32) -> E { self.mark("mask"); mask_expr(t, a, bits.min(ibits(t).saturating_sub(1).max(1)).min(16)) }
    fn nz_divisor(&mut self, t: u8) -> E {
        match self.r.to(3) {
            0 => li(t, [1, 2, 3, 5, 7][self.r.to(5)]),
            1 => { let v = self.leaf_int(t); ebin(BinOp::Add, Frm::Wrap, t, self.masked(t, v, 3), li(t, 1)) }
            _ => { let v = self.leaf_int(t); ebin(BinOp::Add, Frm::Exact, t, mask_mod(t, v, 5), li(t, 1)) }
        }
    }
    fn expr_int(&mut self, t: u8, depth: usize, allow_fail: bool, top: bool) -> E {
        if depth == 0 || self.r.x(0.32) { return self.leaf_int(t); }
        match self.r.to(100) {
            0..=24 => {
                let (a, b) = (self.expr_int(t, depth - 1, allow_fail, false), self.expr_int(t, depth - 1, allow_fail, false));
                let b = if lit_only_all(&a) && lit_only_all(&b) { let vs = self.ivars(t); if vs.is_empty() { b } else { self.vref(&vs[0]) } } else { b };
                let op = [BinOp::Add, BinOp::Sub, BinOp::Mul][self.r.to(3)];
                let mk = match self.r.to(4) { 0 => "arith-wrapping", 1 => "arith-saturating", 2 => "arith-exact", _ => "arith-checked" }; self.mark(mk);
                let frm = match (self.risk, self.r.to(10)) {
                    (0, 0..=3) => Frm::Wrap,
                    (0, 4..=6) => Frm::Sat,
                    (0, 7) if self.has_else => Frm::Checked,
                    (0, _) => Frm::Exact,
                    (2, 0..=7) => Frm::Exact,
                    (2, 8) if self.has_else => Frm::Checked,
                    (2, _) => Frm::Wrap,
                    _ => [Frm::Exact, Frm::Wrap, Frm::Sat, Frm::Checked][self.r.to(4)],
                };
                let frm = if frm == Frm::Checked && !(self.has_else && allow_fail) { Frm::Exact } else { frm };
                ebin(op, frm, t, a, b)
            }
            25..=36 => {
                self.mark("div-mod");
                let a = self.expr_int(t, depth - 1, allow_fail, false);
                let d = if self.risk == 2 && self.r.x(0.5) { self.leaf_int(t) } else { self.nz_divisor(t) };
                ebin(if self.r.x(0.5) { BinOp::Div } else { BinOp::Mod }, Frm::Exact, t, a, d)
            }
            37..=46 => {
                self.mark("shift-mask");
                let a = self.expr_int(t, depth - 1, allow_fail, false);
                let w = ibits(t).min(127);
                let cnt = if self.r.x(0.6) { mask_expr(t, self.leaf_int(t), (w as f64).log2().ceil() as u32) } else { lu(t, self.r.to((w.min(16)) as usize) as u128) };
                if self.r.x(0.55) { ebin(BinOp::Shl, if self.risk == 2 { Frm::Exact } else { Frm::Wrap }, t, a, cnt) }
                else { ebin(BinOp::Shr, Frm::Exact, t, a, cnt) }
            }
            47..=55 => {
                let a = self.expr_int(t, depth - 1, allow_fail, false);
                match self.r.to(5) {
                    0 => { self.mark("bit-ops"); E::BitNot(t, Box::new(a)) }
                    1 => { self.mark("bit-ops"); if isigned(t) { E::Neg(Frm::Exact, t, Box::new(a)) } else { E::BitNot(t, Box::new(a)) } }
                    2 => { self.mark("bit-ops"); ebin(BinOp::And, Frm::Exact, t, a, self.leaf_int(t)) }
                    3 => { self.mark("bit-ops"); ebin(BinOp::Xor, Frm::Exact, t, a, self.leaf_int(t)) }
                    _ => { self.mark("bit-ops"); ebin(BinOp::Or, Frm::Exact, t, a, self.leaf_int(t)) }
                }
            }
            56..=64 => {
                let a = self.expr_int(t, depth - 1, allow_fail, false);
                match self.r.to(3) {
                    0 => { self.mark("min-max"); let a = if matches!(a, E::Lit(..)) { E::As(Box::new(a), t) } else { a }; E::Min(Box::new(a), Box::new(self.leaf_int(t))) }
                    1 => { self.mark("min-max"); let a = if matches!(a, E::Lit(..)) { E::As(Box::new(a), t) } else { a }; E::Max(Box::new(a), Box::new(self.leaf_int(t))) }
                    _ if top && isigned(t) => { self.mark("abs"); let a = if lit_only_all(&a) { E::As(Box::new(a), t) } else { a }; E::Abs(Box::new(a), t) }
                    _ => { self.mark("min-max"); let a = if matches!(a, E::Lit(..)) { E::As(Box::new(a), t) } else { a }; if !isigned(t) && top && self.r.x(0.3) { a } else { E::Min(Box::new(a), Box::new(self.leaf_int(t))) } }
                }
            }
            65..=74 => { self.convert_expr(t, allow_fail) }
            75..=84 => self.call_expr(t, allow_fail).unwrap_or_else(|| self.leaf_int(t)),
            85..=91 => {
                let cand: Vec<(String, u8, usize)> = self.arrays.iter().filter(|(_, e, _)| *e == t).cloned().collect();
                if cand.is_empty() { return self.leaf_int(t); }
                self.mark("array-index");
                let (n, _e, len) = cand[self.r.to(cand.len())].clone();
                let idx = if len > 0 && self.r.x(0.5) { lu(10, self.r.to(len) as u128) }
                    else if self.r.x(0.6) { mask_mod(10, self.ivars(10).into_iter().next().map(|s| ev(&s)).unwrap_or_else(|| ev("x")), len.max(1) as u128).pipe_usize(self) }
                    else { ev("x").pipe_usize(self) };
                if top && self.r.x(0.5) && len == 0 { E::GetOr(n, Box::new(idx.clone()), Box::new(self.lit_for(t))) }
                else if top && len == 0 { self.mark("index-le-guard"); E::GetOrLe(n, Box::new(idx.clone()), Box::new(self.lit_for(t))) }
                else { E::Index(n, Box::new(idx)) }
            }
            92..=95 if top => {
                self.mark("if-expr");
                let c = self.expr_bool(depth - 1);
                E::IfE(Box::new(c), Box::new(self.expr_int(t, depth - 1, allow_fail, false)), Box::new(self.expr_int(t, depth - 1, allow_fail, false)))
            }
            _ => {
                let opts: Vec<String> = self.vars.iter().filter(|(_, ty)| matches!(ty, Ty::Opt(_))).map(|(n, _)| n.clone()).collect();
                if top && !opts.is_empty() && self.r.x(0.6) {
                    self.mark("match-opt");
                    let v = opts[self.r.to(opts.len())].clone().clone();
                    let sv = self.fresh("ov");
                    return E::MatchOpt(v, sv.clone(), Box::new(self.expr_int(t, depth - 1, allow_fail, false)), Box::new(self.leaf_int(t)));
                }
                self.leaf_int(t)
            }
        }
    }
    fn convert_expr(&mut self, t: u8, allow_fail: bool) -> E {
        let others: Vec<u8> = self.vars.iter().filter_map(|(_, ty)| ty_int(ty)).filter(|x| *x != t).collect();
        let s = if others.is_empty() { t } else { others[self.r.to(others.len())] };
        let src = if s == t { self.leaf_int(t) } else if self.ivars(s).is_empty() { E::As(Box::new(self.leaf_int(t)), s) } else { ev(&self.ivars(s)[0]) };
        self.mark("conversions");
        let src_lit = if let E::Lit(m, _) = &src { Some(*m) } else { None };
        match self.r.to(6) {
            0 => {
                if let Some(m) = src_lit { if !in_range(m, t) { let alt = self.ivars(s).into_iter().next().map(|n| ev(&n)).unwrap_or_else(|| li(s, 0)); return E::As(Box::new(alt), t); } }
                E::As(Box::new(src), t)
            }
            1 => E::WrapTo(Box::new(if src_lit.is_some() { E::As(Box::new(src), s) } else { src }), t),
            2 => E::SatTo(Box::new(if src_lit.is_some() { E::As(Box::new(src), s) } else { src }), t),
            3 if self.has_else && allow_fail => E::ConvertTo(Box::new(if src_lit.is_some() { E::As(Box::new(src), s) } else { src }), t),
            4 if ibits(s) == ibits(t) && s != t => E::BitsAs(Box::new(if src_lit.is_some() { E::As(Box::new(src), s) } else { src }), t),
            _ => E::As(Box::new(src), t),
        }
    }
    fn arg_for(&mut self, callee: &FnSig, prm: &Param, allow_fail: bool) -> E {
        match &prm.ty {
            Ty::Slice(_) | Ty::MutSlice(_) | Ty::OutSlice(_) | Ty::Arr(_, _) => {
                if let Some((n, _, _)) = self.arrays.iter().find(|(n, _, _)| n == &prm.name).or_else(|| self.arrays.first()).cloned() {
                    return ev(&n);
                }
                return ev("x");
            }
            _ => {}
        }
        let e = self.expr_ty(&prm.ty, 1, allow_fail, false);
        let t = match prm.ty { Ty::Int(i) => i, _ => return e };
        match callee.req_kind {
            1 => {
                if prm.name == "n" { mask_mod(t, e, 25) }
                else if prm.name == "x" || prm.name == "y" || prm.name == "d" { self.masked(t, e, 2) }
                else { e }
            }
            2 => {
                if prm.name == "y" || prm.name == "d" { ebin(BinOp::Add, Frm::Wrap, t, self.masked(t, e, 3), li(t, 1)) }
                else if prm.name == "n" { ebin(BinOp::Add, Frm::Exact, t, mask_mod(t, e, 24), li(t, 1)) }
                else { self.masked(t, e, 2) }
            }
            _ => e,
        }
    }
    fn call_expr(&mut self, t: u8, allow_fail: bool) -> Option<E> {
        let mut cands: Vec<usize> = (0..self.sigs.len()).filter(|&i| {
            let s = &self.sigs[i];
            i != self.me && ty_int(&s.ret) == Some(t) && !(s.has_else && !allow_fail) && !(s.has_else && !self.has_else) && s.class != Class::Listy && s.class != Class::GenArith
                && !(s.class == Class::Generic && self.arrays.is_empty())
                && !matches!(s.class, Class::Outy) && !matches!(s.class, Class::MutSlice)
        }).collect();
        if cands.is_empty() { return None; }
        let f = cands.remove(self.r.to(cands.len()));
        self.mark("call");
        let sig = self.sigs[f].clone();
        let mut args = vec![];
        for prm in &sig.params { args.push(self.arg_for(&sig, prm, allow_fail)); }
        let call = E::Call(f, args, sig.generic.map(|(n, e)| (n, ity(e))));
        Some(if sig.has_else { E::Try(Box::new(call)) } else { call })
    }
    fn expr_bool(&mut self, depth: usize) -> E {
        if depth == 0 { return self.bool_leaf(depth); }
        match self.r.to(100) {
            0..=39 => {
                let t = self.main_t;
                let (a, b) = (self.expr_int(t, depth - 1, true, false), self.expr_int(t, depth - 1, true, false));
                let b = if lit_only_all(&a) && lit_only_all(&b) { let vs = self.ivars(t); if vs.is_empty() { b } else { self.vref(&vs[0]) } } else { b };
                let op = [BinOp::Lt, BinOp::Le, BinOp::Eq, BinOp::Ne, BinOp::Gt, BinOp::Ge][self.r.to(6)];
                self.mark("comparison");
                if self.r.x(0.25) {
                    self.mark("compare-chain");
                    let c = self.expr_int(t, depth - 1, true, false);
                    return E::Logic(BinOp::AndB, Box::new(ecmp(BinOp::Lt, a.clone(), b.clone())), Box::new(ecmp(BinOp::Lt, b, c)));
                }
                ecmp(op, a, b)
            }
            40..=54 => E::Logic(if self.r.x(0.5) { BinOp::AndB } else { BinOp::OrB }, Box::new(self.expr_bool(depth - 1)), Box::new(self.expr_bool(depth - 1))),
            55..=64 => E::Not(Box::new(self.expr_bool(depth - 1))),
            65..=74 => { self.mark("same-bits"); let a = self.expr_int(self.main_t, 0, true, false); let b = self.leaf_int(self.main_t); let b = if lit_only_all(&a) && lit_only_all(&b) { let vs = self.ivars(self.main_t); if vs.is_empty() { b } else { self.vref(&vs[0]) } } else { b }; E::SameBits(Box::new(a), Box::new(b)) }
            75..=84 => {
                let opts: Vec<String> = self.vars.iter().filter(|(_, ty)| matches!(ty, Ty::Opt(_))).map(|(n, _)| n.clone()).collect();
                if opts.is_empty() { return self.bool_leaf(depth); }
                self.mark("opt-is-some");
                E::OptIsSome(opts[self.r.to(opts.len())].clone().clone())
            }
            _ => self.bool_leaf(depth),
        }
    }
    fn bool_leaf(&mut self, _depth: usize) -> E {
        let bs: Vec<String> = self.vars.iter().filter(|(_, ty)| *ty == Ty::Bool).map(|(n, _)| n.clone()).collect();
        if !bs.is_empty() && self.r.x(0.7) { return ev(&bs[self.r.to(bs.len())]); }
        E::LitB(self.r.x(0.5))
    }
    fn expr_ty(&mut self, ty: &Ty, depth: usize, allow_fail: bool, top: bool) -> E {
        match ty {
            Ty::Int(t) => self.expr_int(*t, depth, allow_fail, top),
            Ty::Bool => self.expr_bool(depth),
            Ty::Opt(inner) => match self.r.to(4) {
                0 => E::OptNone((**inner).clone()),
                1 => E::OptSome(Box::new(self.expr_ty(inner, depth, allow_fail, false))),
                _ => {
                    let opts: Vec<String> = self.vars.iter().filter(|(n, x)| x == ty && n != "o").map(|(n, _)| n.clone()).collect();
                    if opts.is_empty() { E::OptSome(Box::new(self.expr_ty(inner, depth, allow_fail, false))) } else { ev(&opts[0]) }
                }
            },
            Ty::Rec => {
                self.mark("record-lit");
                let inner_leaf = self.leaf_int(self.rect); let a = self.masked(self.rect, inner_leaf, 4);
                let b = ebin(BinOp::Add, Frm::Wrap, self.rect, a.clone(), li(self.rect, self.r.to(10) as i128));
                E::RecLit(Box::new(a), Box::new(b))
            }
            Ty::Float(f) => E::LitF([0.0, 1.0, 1.5, -2.5, 100.0][self.r.to(5)], *f),
            Ty::Arr(e, n) => E::ArrLit((0..*n).map(|_| self.leaf_int(*e)).collect(), *e),
            Ty::ArrRec(n) => E::ArrLit((0..*n).map(|_| self.expr_ty(&Ty::Rec, depth, allow_fail, false)).collect(), 2),
            Ty::Wrap => E::WrapLit(Box::new(self.expr_ty(&Ty::Rec, depth, allow_fail, false)), Box::new(self.leaf_int(self.rect))),
            Ty::ListRec => E::ListCreate(Box::new(lu(10, 4)), 2),
            Ty::Slice(_) | Ty::MutSlice(_) | Ty::OutSlice(_) | Ty::List(_) => self.leaf_int(2),
        }
    }
}
trait PipeUsize { fn pipe_usize(self, bg: &mut BG) -> E; }
impl PipeUsize for E {
    fn pipe_usize(self, bg: &mut BG) -> E {
        match self {
            E::Var(ref n) if bg.vars.iter().any(|(x, t)| x == n && *t == Ty::Int(10)) => self,
            E::Var(_) => E::As(Box::new(self), 10),
            e => E::As(Box::new(e), 10),
        }
    }
}
impl<'a> BG<'a> {
    fn ret_default(&mut self) -> E { self.expr_ty(&self.sigs[self.me].ret.clone(), 1, true, true) }
    fn block(&mut self, n: usize, depth: usize) -> Vec<S> {
        let (sv, sm, sa, sma, sr) = (self.vars.len(), self.mutvars.len(), self.arrays.len(), self.mut_arrays.len(), self.mut_recs.len());
        let sderef = self.deref_vars.clone();
        let mut ss: Vec<S> = (0..n).map(|_| self.stmt(depth)).collect();
        let fresh_vars: Vec<(String, Ty)> = self.vars[sv..].to_vec();
        for (name, ty) in fresh_vars {
            match ty {
                Ty::Int(_) | Ty::Bool | Ty::Opt(_) => { self.mark("local-use"); ss.push(S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev(&name)), Box::new(ev(&name))))))); }
                Ty::Rec => { ss.push(S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(E::Field(name.clone(), 0)), Box::new(E::Field(name.clone(), 0))))))); }
                _ => {}
            }
        }
        self.vars.truncate(sv); self.mutvars.truncate(sm); self.arrays.truncate(sa); self.mut_arrays.truncate(sma); self.mut_recs.truncate(sr); self.deref_vars = sderef;
        ss
    }
    fn assert_stmt(&mut self) -> S {
        self.mark("assert");
        match self.r.to(5) {
            0 => {
                self.mark("mask-assert");
                let vs = self.ivars(self.main_t);
                let inner_leaf = if vs.is_empty() { self.leaf_int(self.main_t) } else { ev(&vs[self.r.to(vs.len())]) }; let e = self.masked(self.main_t, inner_leaf, 4);
                S::Assert(cc("<=", CE::Prog(e), clit(15)))
            }
            1 => {
                let pick_var = |bg: &mut BG<'a>| -> E {
                    let vs = bg.ivars(bg.main_t);
                    if vs.is_empty() { bg.leaf_int(bg.main_t) } else { ev(&vs[bg.r.to(vs.len())]) }
                };
                let a = pick_var(self);
                let b = pick_var(self);
                S::Assert(C::Or(Box::new(cc("<=", CE::Prog(a.clone()), CE::Prog(b.clone()))), Box::new(cc("<", CE::Prog(b), CE::Prog(a)))))
            }
            2 => {
                let slices: Vec<(String, u8, usize)> = self.arrays.clone();
                if slices.is_empty() { return S::Assert(cc("<=", CE::Prog(self.leaf_int(self.main_t)), CE::Prog(self.leaf_int(self.main_t)))); }
                let (n, e, _len) = slices[self.r.to(slices.len())].clone();
                let mk = if self.r.x(0.5) { "forall" } else { "exists" }; self.mark(mk);
                let k = if ibits(e) <= 8 { 255 } else if isigned(e) { 1000 } else { 1000 };
                let body = cc("<=", CE::IndexC(n.clone(), Box::new(CE::Prog(ev("q")))), clit(k));
                if self.r.x(0.5) { S::Assert(C::Forall("q".into(), clit(0), CE::LenC(n), Box::new(body))) }
                else {
                    let b2 = cc("==", CE::IndexC(n.clone(), Box::new(CE::Prog(ev("q")))), CE::IndexC(n, Box::new(clit(0))));
                    S::Assert(C::Exists("q".into(), clit(0), clit(4), Box::new(b2)))
                }
            }
            3 => {
                let vs = self.ivars(self.main_t);
                let vi = if vs.is_empty() { 0 } else { self.r.to(vs.len()) };
                let wi = if vs.is_empty() { 0 } else { self.r.to(vs.len()) };
                let v = if vs.is_empty() { self.leaf_int(self.main_t) } else { self.vref(&vs[vi]) };
                let w = if vs.is_empty() { self.leaf_int(self.main_t) } else { self.vref(&vs[wi]) };
                S::Assert(C::Truthy(CE::SameBitsC(Box::new(CE::Prog(v)), Box::new(CE::Prog(w)))))
            }
            _ => {
                let vs = self.ivars(self.main_t);
                let inner_leaf = if vs.is_empty() { self.leaf_int(self.main_t) } else { ev(&vs[self.r.to(vs.len())]) }; let e = self.masked(self.main_t, inner_leaf, 3);
                S::Assert(cc("<", CE::Prog(e), clit(9)))
            }
        }
    }
    fn for_stmt(&mut self, depth: usize) -> S {
        self.mark("for-range");
        let v = self.fresh("i");
        let hi_kind = self.r.to(3);
        let (hi, hi_c): (E, CE) = match hi_kind {
            0 => { let k = 2 + self.r.to(7) as i128; (lu(10, k as u128), clit(k)) }
            1 => {
                let cand: Vec<String> = self.vars.iter().filter(|(_, t)| *t == Ty::Int(10)).map(|(n, _)| n.clone()).collect();
                if cand.is_empty() { (lu(10, 4), clit(4)) } else { let n = cand[0].clone(); (ev(&n), cvar(&n)) }
            }
            _ => { let k = 3 + self.r.to(5) as i128; (mask_mod(10, self.leaf_int(10), k as u128), clit(k)) }
        };
        self.vars.push((v.clone(), Ty::Int(10)));
        self.in_loop += 1;
        let nb = 1 + self.r.to(2); let body = self.block(nb, depth + 1);
        self.in_loop -= 1;
        self.vars.retain(|(n, _)| n != &v);
        let inv = if self.r.x(0.6) { self.mark("loop-invariant"); Some(cc("<=", cvar(&v), hi_c)) } else { None };
        S::For(v, lu(10, 0), hi, false, inv, body)
    }
    fn while_stmt(&mut self, depth: usize) -> S {
        let w = self.fresh("w");
        let bound = 2 + self.r.to(7);
        let bound_e = lu(10, bound as u128);
        self.vars.push((w.clone(), Ty::Int(10)));
        self.mutvars.push((w.clone(), 10));
        self.in_loop += 1;
        let nb = 1 + self.r.to(2); let mut body = self.block(nb, depth + 1);
        self.in_loop -= 1;
        if self.r.x(0.4) { body.push(S::Aug(w.clone(), "+=", 10, li(10, 1 + self.r.to(3) as i128))); }
        body.push(S::Aug(w.clone(), "+=", 10, li(10, 1)));
        self.vars.retain(|(n, _)| n != &w);
        self.mutvars.retain(|(n, _)| n != &w);
        let cond = ecmp(BinOp::Lt, ev(&w), bound_e.clone());
        if self.r.x(0.35) {
            self.mark("bounded-loop");
            let els: Vec<S> = if self.r.x(0.5) { vec![S::Return(self.ret_default())] } else { vec![] };
            S::Block(vec![S::LetMut(w.clone(), Ty::Int(10), lu(10, 0)), S::While(w.clone(), cond, None, None, body, Some((bound_e, els)))])
        } else {
            self.mark("while-loop");
            let inv = if self.r.x(0.7) { self.mark("loop-invariant"); Some(cc("<=", cvar(&w), clit(bound as i128))) } else { None };
            let dec = E::Bin(BinOp::Sub, Frm::Exact, 10, Box::new(bound_e.clone()), Box::new(ev(&w)));
            S::Block(vec![S::LetMut(w.clone(), Ty::Int(10), lu(10, 0)), S::While(w.clone(), cond, inv, Some(dec), body, None)])
        }
    }
    fn stmt(&mut self, depth: usize) -> S {
        let nested_ok = depth < 2;
        match self.r.to(100) {
            0..=13 => {
                let t = if self.r.x(0.7) { self.main_t } else { pick_t(self.r) };
                let n = self.fresh("v");
                let val = self.expr_int(t, 2, true, true);
                self.vars.push((n.clone(), Ty::Int(t)));
                if self.r.x(0.6) { self.mutvars.push((n.clone(), t)); S::LetMut(n.clone(), Ty::Int(t), val) }
                else { S::Let(n.clone(), Ty::Int(t), val) }
            }
            14..=19 => {
                if self.mutvars.is_empty() { return self.assert_stmt(); }
                let (n, t) = self.mutvars[self.r.to(self.mutvars.len())].clone();
                match self.r.to(5) {
                    0 => S::Assign(n, self.expr_int(t, 2, true, true)),
                    1 => S::Aug(n, ["+=", "+%=", "+|=", "-=", "*="][self.r.to(5)], t, self.expr_int(t, 1, true, true)),
                    2 => { let inner_e = self.expr_int(t, 1, true, false); S::Assign(n, self.masked(t, inner_e, 4)) },
                    3 if self.has_else => {
                        let cands: Vec<usize> = (0..self.sigs.len()).filter(|&i| i != self.me && self.sigs[i].has_else && ty_int(&self.sigs[i].ret) == Some(t) && self.sigs[i].class != Class::GenArith).collect();
                        if cands.is_empty() { S::LetMut(self.fresh("v"), Ty::Int(t), self.leaf_int(t)) } else {
                            let f = cands[self.r.to(cands.len())];
                            let sig = self.sigs[f].clone();
                            let mut args = vec![];
                            for prm in &sig.params { args.push(self.arg_for(&sig, prm, true)); }
                            S::LetQ(self.fresh("q"), Ty::Int(t), E::Call(f, args, sig.generic.map(|(n, e)| (n, ity(e)))))
                        }
                    }
                    _ => S::Assign(n, self.convert_expr(t, self.has_else)),
                }
            }
            20..=24 => {
                let recs: Vec<String> = self.vars.iter().filter(|(_, t)| *t == Ty::Rec).map(|(n, _)| n.clone()).collect();
                if recs.is_empty() { return self.assert_stmt(); }
                let n = recs[self.r.to(recs.len())].clone();
                let f = self.r.to(2) as u8;
                if self.mut_recs.contains(&n) {
                    S::AssignField(n, f, self.expr_int(self.rect, 1, true, true))
                } else { S::Let(self.fresh("v"), Ty::Int(self.rect), E::Field(n, f)) }
            }
            25..=31 => {
                if self.mut_arrays.is_empty() { return self.assert_stmt(); }
                let n = self.mut_arrays[self.r.to(self.mut_arrays.len())].clone();
                let e = self.arrays.iter().find(|(x, _, _)| *x == n).map(|(_, e, _)| *e).unwrap_or(0);
                let len = 4usize;
                let idx = if len > 0 && self.r.x(0.6) { lu(10, self.r.to(len) as u128) } else { mask_mod(10, ev("x").pipe_usize(self), 4) };
                self.mark("array-store");
                S::AssignIndex(n, idx, self.expr_int(e, 1, true, true))
            }
            32..=44 if nested_ok => {
                self.mark("if-stmt");
                let c = self.expr_bool(2);
                let nb = 1 + self.r.to(2); let a = self.block(nb, depth + 1);
                let nb2 = 1 + self.r.to(2); let b = if self.r.x(0.6) { self.block(nb2, depth + 1) } else { vec![] };
                if self.r.x(0.18) { let mut a2 = a; a2.push(S::Return(self.ret_default())); S::IfS(c, a2, b) } else { S::IfS(c, a, b) }
            }
            45..=48 if nested_ok => {
                let opts: Vec<String> = self.vars.iter().filter(|(_, t)| matches!(t, Ty::Opt(_))).map(|(n, _)| n.clone()).collect();
                if opts.is_empty() { return self.assert_stmt(); }
                let v = opts[self.r.to(opts.len())].clone().clone();
                if self.r.x(0.5) {
                    self.mark("optional-unwrap");
                    let n = self.fresh("u");
                    let ty = self.vars.iter().find(|(x, _)| x == &v).map(|(_, t)| t.clone()).unwrap_or(Ty::Int(self.main_t));
                    let inner = if let Ty::Opt(i) = &ty { ty_int(i).unwrap_or(self.main_t) } else { self.main_t };
                    self.vars.push((n.clone(), Ty::Int(inner)));
                    S::LetSome(n, v)
                } else {
                    self.mark("match-opt");
                    let sv = self.fresh("m");
                    let inner = self.main_t;
                    self.vars.push((sv.clone(), Ty::Int(inner)));
                    let a = self.block(1, depth + 1);
                    self.vars.retain(|(x, _)| x != &sv);
                    let b = self.block(1, depth + 1);
                    S::MatchOptStmt(v, sv, a, b)
                }
            }
            49..=58 if nested_ok => self.for_stmt(depth),
            59..=66 if nested_ok => self.while_stmt(depth),
            67..=71 if nested_ok => {
                let slices: Vec<(String, u8, usize)> = self.arrays.iter().filter(|(_, _, l)| *l > 0).cloned().collect();
                if slices.is_empty() { return self.assert_stmt(); }
                self.mark("for-elem");
                let (src, e, _len) = slices[self.r.to(slices.len())].clone();
                let v = self.fresh("e");
                self.vars.push((v.clone(), Ty::Int(e)));
                self.deref_vars.insert(v.clone());
                self.in_loop += 1;
                let nb = 1 + self.r.to(2); let body = self.block(nb, depth + 1);
                self.in_loop -= 1;
                self.deref_vars.remove(&v);
                self.vars.retain(|(n, _)| n != &v);
                S::ForElem(v, src, None, body)
            }
            72..=78 => self.assert_stmt(),
            79..=82 => {
                self.mark("check-stmt");
                let vs = self.ivars(self.main_t);
                let inner_leaf = if vs.is_empty() { self.leaf_int(self.main_t) } else { ev(&vs[self.r.to(vs.len())]) }; let e = self.masked(self.main_t, inner_leaf, 4);
                let c = ecmp(BinOp::Le, e, li(self.main_t, 15));
                S::Check(c, vec![S::Return(self.ret_default())])
            }
            83..=86 if nested_ok => {
                if self.mutvars.is_empty() { return self.assert_stmt(); }
                self.mark("defer");
                let (n, t) = self.mutvars[self.r.to(self.mutvars.len())].clone();
                S::Defer(vec![S::Aug(n, "+%=", t, li(t, 1))])
            }
            87..=90 => {
                if self.mut_arrays.is_empty() { return self.assert_stmt(); }
                let n = self.mut_arrays[self.r.to(self.mut_arrays.len())].clone();
                let _e = self.arrays.iter().find(|(x, _, _)| *x == n).map(|(_, e, _)| *e).unwrap_or(0);
                let len = 4usize;
                if self.r.x(0.5) { S::SwapIdx(n.clone(), lu(10, 0), lu(10, (len.max(2) - 1) as u128)) }
                else { S::SliceFill(n, lu(10, 0), lu(10, len.min(4) as u128), self.lit_for(_e)) }
            }
            91..=94 if nested_ok => { let nb = 1 + self.r.to(2); S::Block(self.block(nb, depth + 1)) },
            95..=98 if self.in_loop > 0 => {
                self.mark("break-continue");
                let c = self.expr_bool(1);
                let jump = if self.r.x(0.5) { S::Break } else { S::Continue };
                S::IfS(c, vec![jump], vec![])
            }
            _ => {
                let n = self.fresh("v");
                let t = self.main_t;
                let val = self.expr_int(t, 2, true, true);
                self.vars.push((n.clone(), Ty::Int(t)));
                self.mutvars.push((n.clone(), t));
                S::LetMut(n.clone(), Ty::Int(t), val)
            }
        }
    }
}
fn core_body(r: &mut Rng, sigs: &[FnSig], me: usize, constructs: &mut BTreeSet<String>, rect: u8) -> Vec<S> {
    let sig = sigs[me].clone();
    let risk = match r.to(10) { 0..=4 => 0, 5..=7 => 1, _ => 2 };
    let make_arr = r.x(0.35);
    let arr_e = [0u8, 2, 1][r.to(3)];
    let nstmt_r = 2 + r.to(4);
    let mut bg = BG {
        r, sigs, me, constructs, vars: vec![], mutvars: vec![], arrays: vec![], mut_arrays: vec![], mut_recs: vec![], counter: 0, risk, rect,
        has_else: sig.has_else, main_t: sig.main_t, deref_vars: BTreeSet::new(), in_loop: 0,
    };
    for p in &sig.params {
        match p.mode {
            Mode::ByVal => { if p.ty == Ty::Rec { bg.vars.push((p.name.clone(), Ty::Rec)); } else { bg.vars.push((p.name.clone(), p.ty.clone())); } if p.mutable { if let Ty::Int(t) = p.ty { bg.mutvars.push((p.name.clone(), t)); } } }
            Mode::Ref => { bg.vars.push((p.name.clone(), p.ty.clone())); match &p.ty { Ty::Slice(e) => bg.arrays.push((p.name.clone(), *e, 0)), Ty::Arr(e, n) => bg.arrays.push((p.name.clone(), *e, *n)), _ => {} } }
            _ => { bg.vars.push((p.name.clone(), p.ty.clone())); }
        }
    }
    let mut body: Vec<S> = vec![];
    if make_arr {
        let e = arr_e;
        let n = bg.fresh("arr");
        let vals: Vec<E> = (0..4).map(|_| bg.lit_for(e)).collect();
        body.push(S::LetMut(n.clone(), Ty::Arr(e, 4), E::ArrLit(vals, e)));
        bg.arrays.push((n.clone(), e, 4));
        bg.mut_arrays.push(n.clone());
        bg.vars.push((n.clone(), Ty::Arr(e, 4)));
        bg.mark("local-array");
    }
    if sig.params.iter().any(|p| p.ty == Ty::Rec) {
        let a_name = bg.fresh("r");
        let inner_leaf = bg.leaf_int(rect);
        let a = bg.masked(rect, inner_leaf, 3);
        let b = ebin(BinOp::Add, Frm::Wrap, rect, a.clone(), li(rect, 2));
        body.push(S::LetMut(a_name.clone(), Ty::Rec, E::RecLit(Box::new(a), Box::new(b))));
        bg.vars.push((a_name.clone(), Ty::Rec));
        bg.mut_recs.push(a_name.clone());
        body.push(S::AssignField(a_name.clone(), 0, bg.expr_int(rect, 1, true, true)));
    }
    if bg.r.x(0.45) {
        if let Some((sname, selem, _)) = bg.arrays.iter().find(|(_, _, l)| *l == 0).cloned() {
            let at = [0u128, 1, 4][bg.r.to(3)];
            let gv = bg.fresh("gv");
            bg.mark("index-le-guard");
            body.push(S::LetMut(gv.clone(), Ty::Int(selem), E::GetOrLe(sname, Box::new(lu(10, at)), Box::new(li(selem, 0)))));
            bg.vars.push((gv, Ty::Int(selem)));
        }
    }
    let nstmt = nstmt_r;
    let pre_vars: Vec<(String, Ty)> = bg.vars.iter().filter(|(n, t)| sig.params.iter().all(|prm| prm.name != *n) && matches!(t, Ty::Int(_) | Ty::Bool)).cloned().collect();
    let top_stmts = bg.block(nstmt, 0);
    body.extend(top_stmts);
    for (name, _t) in pre_vars { body.push(S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev(&name)), Box::new(ev(&name))))))); }
    let tail = bg.expr_ty(&sig.ret.clone(), 2, true, true);
    body.push(S::Return(tail));
    body
}
/// A function over a container of records with an invariant: break the record inside it (and in most runs restore
/// it before the event), then reach one event of the rule - a call, a return, a fail, the end of a pass, break,
/// continue, a defer, or the result - where the invariant is owed again.
fn inv_body(r: &mut Rng, sigs: &[FnSig], me: usize, probe: &Prog) -> Vec<S> {
    let sig = &sigs[me];
    let rect = probe.rec_t;
    let mut cand: Vec<M> = edge_vals(rect);
    for v in [100i128, 1000] {
        let m = if isigned(rect) { M::S(v) } else { M::U(v as u128) };
        if in_range(m, rect) && !cand.contains(&m) {
            cand.push(m);
        }
    }
    let holds = |a: M, b: M| -> Option<bool> {
        let mut env: Env = BTreeMap::new();
        env.insert("a".into(), cell(V::I(a)));
        env.insert("b".into(), cell(V::I(b)));
        let mut ctx = Ctx { depth: 0, budget: 10000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
        let mut fr = Frame { fnidx: 0, env: env.clone(), old_env: env, defers: vec![], written: BTreeMap::new(), gt: None };
        eval_c(probe, &mut ctx, &mut fr, &probe.rec_inv, true)
    };
    let mut clean = (dom(M::U(0), rect), dom(M::U(3), rect));
    let mut broken = (dom(M::U(3), rect), dom(M::U(0), rect));
    for &a in &cand {
        for &b in &cand {
            if holds(a, b) == Some(true) {
                clean = (a, b);
                break;
            }
        }
        if holds(clean.0, clean.1) == Some(true) {
            break;
        }
    }
    for &a in &cand {
        for &b in &cand {
            if (a, b) != clean && holds(a, b) == Some(false) {
                broken = (a, b);
                break;
            }
        }
        if holds(broken.0, broken.1) == Some(false) {
            break;
        }
    }
    let clean_v = V::R(Box::new(V::I(clean.0)), Box::new(V::I(clean.1)));
    let mut clean_b = dom(M::U(0), rect);
    let mut broken_b = dom(M::U(3), rect);
    for &b in &cand {
        if wrap_ok(probe, &V::R(Box::new(clean_v.clone()), Box::new(V::I(b)))) {
            clean_b = b;
            break;
        }
    }
    for &b in &cand {
        if b != clean_b && !wrap_ok(probe, &V::R(Box::new(clean_v.clone()), Box::new(V::I(b)))) {
            broken_b = b;
            break;
        }
    }
    let lit = |m: M| -> E {
        match m {
            M::S(v) => li(rect, v),
            M::U(v) => li(rect, v.min(i128::MAX as u128) as i128),
        }
    };
    let clean_rec = || E::RecLit(Box::new(lit(clean.0)), Box::new(lit(clean.1)));
    let cty = sig.params[0].ty.clone();
    let cmode = sig.params[0].mode.clone();
    let restore = r.x(0.35);
    let fields = |t: &str, pr: (M, M)| {
        vec![S::AssignField(t.into(), 0, lit(pr.0)), S::AssignField(t.into(), 1, lit(pr.1))]
    };
    let break_on = |r: &mut Rng, vname: &str, restore: bool| -> Vec<S> {
        let tn = if vname == "lc" { "w" } else { "t" };
        let mut ss = vec![];
        match &cty {
            Ty::Opt(_) => {
                ss.push(S::LetMut(tn.into(), Ty::Rec, E::OptOr(Box::new(ev(vname)), Box::new(clean_rec()))));
                ss.extend(fields(tn, broken));
                if restore {
                    ss.extend(fields(tn, clean));
                }
                ss.push(S::Assign(vname.into(), E::OptSome(Box::new(ev(tn)))));
            }
            Ty::ArrRec(n) => {
                let i = lu(10, r.to((*n).max(1)) as u128);
                ss.push(S::LetMut(tn.into(), Ty::Rec, E::Index(vname.into(), Box::new(i.clone()))));
                ss.extend(fields(tn, broken));
                if restore {
                    ss.extend(fields(tn, clean));
                }
                ss.push(S::AssignIndex(vname.into(), i, ev(tn)));
            }
            Ty::ListRec => {
                ss.push(S::LetMut(tn.into(), Ty::Rec, clean_rec()));
                ss.extend(fields(tn, broken));
                if restore {
                    ss.extend(fields(tn, clean));
                }
                ss.push(S::ListPush(vname.into(), ev(tn)));
            }
            Ty::Wrap => {
                if r.x(0.5) {
                    ss.push(S::LetMut(tn.into(), Ty::Rec, E::Field(vname.into(), 0)));
                    ss.extend(fields(tn, broken));
                    if restore {
                        ss.extend(fields(tn, clean));
                    }
                    ss.push(S::AssignField(vname.into(), 0, ev(tn)));
                } else {
                    ss.push(S::AssignField(vname.into(), 1, lit(broken_b)));
                    if restore {
                        ss.push(S::AssignField(vname.into(), 1, lit(clean_b)));
                    }
                }
            }
            _ => {}
        }
        ss
    };
    let clean_container = |cty: &Ty| -> Option<E> {
        match cty {
            Ty::Opt(_) => Some(E::OptSome(Box::new(clean_rec()))),
            Ty::ArrRec(n) => Some(E::ArrLit((0..*n).map(|_| clean_rec()).collect(), 2)),
            Ty::Wrap => Some(E::WrapLit(Box::new(clean_rec()), Box::new(lit(clean_b)))),
            _ => None,
        }
    };
    let ret_int = || E::As(Box::new(ebin(BinOp::Mod, Frm::Wrap, 10, ev("n"), lu(10, 7))), 2);
    let mut ss: Vec<S> = vec![];
    let mut ev_kind = r.to(9);
    if matches!(cty, Ty::ListRec) && cmode == Mode::MutRef && sig.has_else && r.x(0.6) {
        ev_kind = 5;
    }
    if matches!(cty, Ty::Wrap) && cmode != Mode::ByVal && r.x(0.5) {
        ev_kind = 5;
    }
    let mut ended = false;
    match ev_kind {
        1 if sig.has_else => {
            ss.extend(break_on(r, "c", restore));
            ss.push(S::Fail);
            ended = true;
        }
        2 | 3 | 4 => {
            let mut body = break_on(r, "c", restore);
            if ev_kind == 3 {
                body.push(S::Break);
            }
            if ev_kind == 4 {
                body.push(S::Continue);
            }
            ss.push(S::For(
                "j".into(),
                lu(10, 0),
                ebin(BinOp::Add, Frm::Wrap, 10, ev("n"), lu(10, 2)),
                false,
                None,
                body,
            ));
        }
        5 if matches!(cty, Ty::ListRec) && cmode == Mode::MutRef && sig.has_else => {
            ss.push(S::LetMut("t".into(), Ty::Rec, clean_rec()));
            ss.extend(fields("t", broken));
            ss.push(S::ListPush("c".into(), ev("t")));
            ss.push(S::ListClear("c".into()));
        }
        5 if matches!(cty, Ty::Wrap) => {
            ss.push(S::AssignField("c".into(), 1, lit(broken_b)));
            let helper = (0..sigs.len()).find(|&i| {
                i != me
                    && cmode != Mode::ByVal
                    && sigs[i].params.iter().any(|pr| pr.ty == cty && matches!(pr.mode, Mode::Ref | Mode::MutRef))
            });
            if let Some(h) = helper {
                let mut args: Vec<E> = vec![];
                let mut ok = true;
                for prm in &sigs[h].params {
                    if prm.ty == cty {
                        args.push(ev("c"));
                    } else {
                        match &prm.ty {
                            Ty::Int(t) => args.push(li(*t, 1)),
                            Ty::Bool => args.push(E::LitB(true)),
                            Ty::Rec => args.push(clean_rec()),
                            Ty::Opt(inner) => {
                                if **inner == Ty::Rec {
                                    args.push(E::OptSome(Box::new(clean_rec())));
                                } else {
                                    args.push(E::OptNone((**inner).clone()));
                                }
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok {
                    ss.push(S::CallStmt(h, args, None));
                }
            }
            ss.push(S::AssignField("c".into(), 1, lit(clean_b)));
        }
        5 => {
            ss.extend(break_on(r, "c", restore));
            let helper = (0..sigs.len()).find(|&i| {
                i != me
                    && cmode != Mode::ByVal
                    && sigs[i].params.iter().any(|pr| pr.ty == cty && matches!(pr.mode, Mode::Ref | Mode::MutRef))
            });
            let mut called = false;
            if let Some(h) = helper {
                let mut args: Vec<E> = vec![];
                let mut ok = true;
                for prm in &sigs[h].params {
                    if prm.ty == cty {
                        args.push(ev("c"));
                    } else {
                        match &prm.ty {
                            Ty::Int(t) => args.push(li(*t, 1)),
                            Ty::Bool => args.push(E::LitB(true)),
                            Ty::Rec => args.push(clean_rec()),
                            Ty::Opt(inner) => {
                                if **inner == Ty::Rec {
                                    args.push(E::OptSome(Box::new(clean_rec())));
                                } else {
                                    args.push(E::OptNone((**inner).clone()));
                                }
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok {
                    ss.push(S::CallStmt(h, args, None));
                    called = true;
                }
            }
            if !called {
                // No helper takes this container: the return is the event.
            }
        }
        6 if matches!(cty, Ty::Wrap) && sig.ret == Ty::Int(2) => {
            ss.push(S::Defer(break_on(r, "c", false)));
        }
        7 if sig.ret != cty && !matches!(cty, Ty::ListRec) => {
            ss.push(S::LetMut("t".into(), Ty::Rec, clean_rec()));
            ss.extend(fields("t", broken));
            let built = match &cty {
                Ty::Opt(_) => E::OptSome(Box::new(ev("t"))),
                Ty::ArrRec(n) => {
                    let mut xs = vec![ev("t")];
                    for _ in 1..*n {
                        xs.push(clean_rec());
                    }
                    E::ArrLit(xs, 2)
                }
                Ty::Wrap => E::WrapLit(Box::new(ev("t")), Box::new(lit(clean_b))),
                _ => E::OptNone(Ty::Int(2)),
            };
            ss.push(S::LetMut("lc".into(), cty.clone(), built));
        }
        8 if matches!(cty, Ty::Opt(_) | Ty::ArrRec(_) | Ty::Wrap) => {
            // A broken value moved into the container, then a clean one into the same place: the move is the event.
            ss.extend(break_on(r, "c", false));
            match &cty {
                Ty::Opt(_) => {
                    ss.push(S::LetMut("u".into(), Ty::Rec, E::OptOr(Box::new(ev("c")), Box::new(clean_rec()))));
                    ss.extend(fields("u", clean));
                    ss.push(S::Assign("c".into(), E::OptSome(Box::new(ev("u")))));
                }
                Ty::ArrRec(n) => {
                    let i = lu(10, r.to((*n).max(1)) as u128);
                    ss.push(S::LetMut("u".into(), Ty::Rec, E::Index("c".into(), Box::new(i.clone()))));
                    ss.extend(fields("u", clean));
                    ss.push(S::AssignIndex("c".into(), i, ev("u")));
                }
                _ => {
                    ss.push(S::LetMut("u".into(), Ty::Rec, E::Field("c".into(), 0)));
                    ss.extend(fields("u", clean));
                    ss.push(S::AssignField("c".into(), 0, ev("u")));
                }
            }
        }
        7 if sig.ret == cty => {
            if let Some(init) = clean_container(&cty) {
                ss.push(S::LetMut("lc".into(), cty.clone(), init));
                ss.extend(break_on(r, "lc", restore));
                ss.push(S::Return(ev("lc")));
                ended = true;
            }
        }
        _ => {
            ss.extend(break_on(r, "c", restore));
        }
    }
    if !ended {
        if sig.ret == cty && cmode == Mode::ByVal {
            ss.push(S::Return(ev("c")));
        } else if sig.ret == cty {
            match clean_container(&cty) {
                Some(init) => {
                    ss.push(S::LetMut("lc".into(), cty.clone(), init));
                    ss.extend(break_on(r, "lc", restore));
                    ss.push(S::Return(ev("lc")));
                }
                None => ss.push(S::Return(ret_int())),
            }
        } else {
            ss.push(S::Return(ret_int()));
        }
    }
    ss
}
fn template_body(r: &mut Rng, sigs: &[FnSig], me: usize, constructs: &mut BTreeSet<String>, probe: &Prog) -> Vec<S> {
    let sig = &sigs[me];
    match sig.class {
        Class::Generic => {
            constructs.insert("generic-const".into());
            let t = 2u8;
            vec![
                S::IfS(ecmp(BinOp::Eq, ev("d"), li(t, 0)), vec![S::Return(li(t, 0))], vec![]),
                S::Return(ebin(BinOp::Add, Frm::Wrap, t,
                    ebin(BinOp::Div, Frm::Exact, t, E::Index("xs".into(), Box::new(ebin(BinOp::Sub, Frm::Exact, 10, ev("N"), li(10, 1)))), ev("d")),
                    ebin(BinOp::Mod, Frm::Exact, t, E::Index("xs".into(), Box::new(lu(10, 0))), li(t, 3)))),
            ]
        }
        Class::GenArith => {
            constructs.insert("generic-arith".into());
            let (a, b, n) = (ev("a"), ev("b"), ev("n"));
            let e = match sig.req_kind {
                2 => ebin(BinOp::Shr, Frm::Exact, 255, a, n),
                3 => ebin(BinOp::Mul, Frm::Exact, 255, a, b),
                4 => E::Neg(Frm::Exact, 255, Box::new(a)),
                5 => ebin(BinOp::Add, Frm::Wrap, 255, a, b),
                6 => ebin(BinOp::Div, Frm::Exact, 255, a, b),
                7 => ebin(BinOp::Add, Frm::Checked, 255, a, b),
                8 => ebin(BinOp::Mul, Frm::Exact, 255, a, li(2, 2)),
                9 | 10 => E::As(Box::new(a), 0),
                11 => E::WrapTo(Box::new(n), 255),
                12 => ebin(BinOp::Shl, Frm::Exact, 255, a, n),
                13 => E::Abs(Box::new(a), 255),
                _ => ebin(BinOp::Add, Frm::Exact, 255, a, b),
            };
            vec![S::Return(e)]
        }
        Class::ClosureU => {
            constructs.insert("closure".into());
            vec![
                S::LetMut("v1".into(), Ty::Int(2), E::ApplyCap(Box::new(ebin(BinOp::Add, Frm::Wrap, 2, ev("v"), ev("x"))), Box::new(ev("y")))),
                S::Return(ebin(BinOp::Add, Frm::Wrap, 2, ev("v1"), E::ApplyCap(Box::new(ebin(BinOp::Mul, Frm::Wrap, 2, ev("v"), li(2, 2))), Box::new(li(2, 3))))),
            ]
        }
        Class::Floaty => {
            constructs.insert("float-convert".into());
            vec![
                S::Let("s".into(), Ty::Float(0), ebin(BinOp::Add, Frm::Exact, 0, ev("a"), E::RoundFloat(Box::new(ev("b")), 0))),
                S::Let("m".into(), Ty::Float(0), E::Min(Box::new(ev("a")), Box::new(E::LitF(0.0, 0)))),
                S::Let("i".into(), Ty::Int(0), E::SatFloat(Box::new(ev("a")), 0)),
                S::Let("j".into(), Ty::Int(7), E::RoundInt(Box::new(ev("a")), 7)),
                S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev("i")), Box::new(ev("i")))))),
                S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev("j")), Box::new(ev("j")))))),
                S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev("s")), Box::new(ev("s")))))),
                S::Return(E::IfE(Box::new(ecmp(BinOp::Lt, ev("a"), E::LitF(0.0, 0))), Box::new(E::Min(Box::new(ev("s")), Box::new(ev("m")))), Box::new(E::Max(Box::new(ev("a")), Box::new(ev("s")))))),
            ]
        }
        Class::Listy => {
            constructs.insert("list".into());
            vec![
                S::LetElse("l".into(), Ty::List(2), E::ListCreate(Box::new(lu(10, 4)), 2), vec![S::Return(li(2, 0))]),
                S::Defer(vec![S::ListFree("l".into())]),
                S::ListPush("l".into(), ev("x")),
                S::ListPush("l".into(), ebin(BinOp::Add, Frm::Wrap, 2, ev("x"), li(2, 1))),
                S::ListPop("v".into(), "l".into(), vec![S::Return(li(2, 0))]),
                S::Assert(cc("<=", CE::LenC("l".into()), clit(2))),
                S::IfS(ecmp(BinOp::Gt, E::ListLen("l".into()), li(10, 0)), vec![S::LetMut("w".into(), Ty::Int(2), E::ListItem("l".into(), Box::new(lu(10, 0)))), S::Assert(C::Truthy(CE::Prog(E::SameBits(Box::new(ev("w")), Box::new(ev("w"))))))], vec![]),
                S::ListClear("l".into()),
                S::Return(ebin(BinOp::Add, Frm::Wrap, 2, ev("v"), ev("x"))),
            ]
        }
        Class::Outy => {
            constructs.insert("written".into());
            vec![
                S::LetMut("k".into(), Ty::Int(10), E::As(Box::new(mask_mod(2, ev("x"), 5)), 10)),
                S::Assign("k".into(), E::Min(Box::new(ev("k")), Box::new(E::Len("dest".into())))),
                S::SliceFill("dest".into(), lu(10, 0), ev("k"), li(0, 1)),
                S::IfS(ecmp(BinOp::Gt, ev("k"), li(10, 3)), vec![S::SliceFill("dest".into(), lu(10, 3), ev("k"), li(0, 2))], vec![]),
                S::Return(ev("k")),
            ]
        }
        Class::MutSlice => {
            constructs.insert("mut-slice".into());
            vec![
                S::IfS(ecmp(BinOp::Eq, E::Len("xs".into()), lu(10, 0)), vec![S::Return(li(2, 0))], vec![]),
                S::For("i".into(), lu(10, 0), E::Len("xs".into()), false, None, vec![
                    S::AssignIndex("xs".into(), ev("i"), ebin(BinOp::Add, Frm::Wrap, 2, E::Index("xs".into(), Box::new(ev("i"))), ev("x"))),
                ]),
                S::Return(E::Index("xs".into(), Box::new(lu(10, 0)))),
            ]
        }
        Class::Checky => {
            constructs.insert("check-else".into());
            vec![
                S::LetMut("x".into(), Ty::Int(3), ev("n")),
                S::For("i".into(), lu(10, 0), lu(10, 5), false, None, vec![
                    S::Assign("x".into(), ebin(BinOp::Mul, Frm::Wrap, 3, ev("x"), ebin(BinOp::Sub, Frm::Wrap, 3, li(3, 2), ebin(BinOp::Mul, Frm::Wrap, 3, ev("n"), ev("x"))))),
                ]),
                S::Check(ecmp(BinOp::Eq, ebin(BinOp::Mul, Frm::Wrap, 3, ev("n"), ev("x")), lu(3, 1)), vec![S::Fail]),
                S::Return(ev("x")),
            ]
        }
        Class::CheckFail => {
            vec![S::Return(ebin(BinOp::Add, Frm::Checked, 0, ev("x"), ev("y")))]
        }
        Class::MutOld => {
            vec![
                S::Aug("x".into(), "+=", 2, li(2, 1)),
                S::Return(ev("x")),
            ]
        }
        Class::Recur => {
            constructs.insert("recursion".into());
            let t = sig.main_t;
            let prev = ebin(BinOp::Sub, Frm::Exact, 10, ev("n"), li(10, 1));
            let call = E::Call(me, vec![prev, ebin(BinOp::Add, Frm::Wrap, t, ev("x"), li(t, 1))], None);
            let step = ebin([BinOp::Add, BinOp::Mul, BinOp::Xor][r.to(3)], if r.x(0.5) { Frm::Wrap } else { Frm::Sat }, t, call, li(t, 1));
            vec![
                S::IfS(ecmp(BinOp::Eq, ev("n"), lu(10, 0)), vec![S::Return(ev("x"))], vec![S::Return(step)]),
            ]
        }
        Class::Mutual => {
            constructs.insert("mutual-recursion".into());
            let other = (0..sigs.len()).find(|&i| i != me && sigs[i].class == Class::Mutual).unwrap_or(me);
            let t = sig.main_t;
            let prev = ebin(BinOp::Sub, Frm::Exact, 10, ev("n"), li(10, 1));
            let call = E::Call(other, vec![prev, ebin(BinOp::Add, Frm::Wrap, t, ev("x"), li(t, 1))], None);
            vec![
                S::IfS(ecmp(BinOp::Eq, ev("n"), lu(10, 0)), vec![S::Return(ev("x"))], vec![S::Return(ebin(BinOp::Add, Frm::Wrap, t, call, li(t, 1)))]),
            ]
        }
        Class::InvCont => {
            constructs.insert("record-in-container".into());
            inv_body(r, sigs, me, probe)
        }
        Class::SeeInv => vec![S::Return(li(2, 0))],
        Class::Core => unreachable!(),
    }
}
pub(crate) fn gen_program(seed: u64, idx: usize) -> Prog {
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add((idx as u64).wrapping_mul(0x2545_F491_4F6C_DD1D).wrapping_add(0xC04D_u64)));
    let nfn = 2 + r.to(5);
    let mut constructs: BTreeSet<String> = BTreeSet::new();
    let mut sigs = gen_sigs(&mut r, nfn, idx, &mut constructs);
    if let Some(ic) = sigs
        .iter()
        .position(|x| x.class == Class::InvCont && x.params[0].ty == Ty::Wrap)
        .or_else(|| sigs.iter().position(|x| x.class == Class::InvCont))
    {
        let cty = sigs[ic].params[0].ty.clone();
        let have = sigs.iter().enumerate().any(|(i, x)| i != ic && x.params.iter().any(|pr| pr.ty == cty && matches!(pr.mode, Mode::Ref | Mode::MutRef)));
        if !have {
            if let Some(h) = sigs.iter().position(|x| x.class == Class::Core) {
                sigs[h].class = Class::SeeInv;
                sigs[h].params = vec![Param { mutable: false, name: "c".into(), ty: cty, mode: Mode::Ref }];
                sigs[h].ret = Ty::Int(2);
                sigs[h].has_else = false;
                sigs[h].requires = None;
                sigs[h].ensures = vec![];
                sigs[h].ensures_else = vec![];
                sigs[h].decreases = None;
                sigs[h].generic = None;
                sigs[h].pub_ = true;
            }
        }
    }
    let rec_t = [2u8, 7, 0, 5, 10][r.to(5)];
    let rec_inv = rec_invariant(&mut r, rec_t);
    let wrap_inv = Some(wrap_invariant(&mut r));
    let use_rec = sigs.iter().any(|s| s.params.iter().any(|pr| ty_has_rec(&pr.ty)) || ty_has_rec(&s.ret));
    let use_wrap = sigs.iter().any(|s| s.params.iter().any(|pr| ty_has_wrap(&pr.ty)) || ty_has_wrap(&s.ret));
    let probe = Prog { idx, rec_t, rec_inv: rec_inv.clone(), use_rec, fns: vec![], constructs: constructs.clone(), wrap_inv: wrap_inv.clone(), use_wrap };
    let mut fns = vec![];
    for (i, sig) in sigs.iter().enumerate() {
        let body = if sig.class == Class::Core { core_body(&mut r, &sigs, i, &mut constructs, rec_t) } else { template_body(&mut r, &sigs, i, &mut constructs, &probe) };
        fns.push(FnDef { sig: sig.clone(), body });
    }
    // A fn no pub entry reaches would never run in the judge; make it pub so it is run (and
    // checked as an entry) rather than silently untested.
    let mut prog = Prog { idx, rec_t, rec_inv, use_rec, fns, constructs, wrap_inv, use_wrap };
    let mut reach: BTreeSet<usize> = (0..prog.fns.len()).filter(|&i| prog.fns[i].sig.pub_).collect();
    let mut frontier: Vec<usize> = reach.iter().copied().collect();
    while let Some(f) = frontier.pop() {
        let mut called: BTreeSet<usize> = BTreeSet::new();
        for st in &prog.fns[f].body { calls_in_s(st, &mut called); }
        for c in called { if reach.insert(c) { frontier.push(c); } }
    }
    for i in 0..prog.fns.len() { if !reach.contains(&i) { prog.fns[i].sig.pub_ = true; } }
    prog
}
// ---------------- inputs and judging ----------------

fn edge_vals(t: u8) -> Vec<M> {
    let mut v: Vec<M> = vec![mmin(t), M::U(0), M::U(1), M::U(2), M::U(3), M::U(7), M::U(15), mmax(t)];
    if isigned(t) { v.extend([M::S(-1), M::S(-2), M::S(-7)]); }
    v.retain(|m| in_range(*m, t));
    v.sort(); v.dedup();
    v
}
fn full_vals(t: u8) -> Vec<M> {
    let (lo, hi) = (mmin(t).as_i128().unwrap_or(0), mmax(t).as_i128().unwrap_or(0));
    if hi - lo > 65535 { return edge_vals(t); }
    (lo..=hi).map(|x| dom(if isigned(t) { M::S(x) } else { M::U(x as u128) }, t)).collect()
}
fn slice_patterns(e: u8) -> Vec<V> {
    let mk = |xs: Vec<M>| V::A(xs.into_iter().map(V::I).collect());
    let z = mmin(e);
    let seq: Vec<M> = (0..4u128).map(|i| dom(M::U(i), e)).collect();
    let seq6: Vec<M> = (0..6u128).map(|i| dom(M::U(i), e)).collect();
    let mx = mmax(e);
    vec![mk(vec![]), mk(vec![z]), mk(seq), mk(vec![mx, z, mx, z]), mk(seq6)]
}
fn rec_patterns(p: &Prog) -> Vec<V> {
    let mut out = vec![];
    for a in edge_vals(p.rec_t).into_iter().take(4) {
        for b in [a, dom(M::U(3), p.rec_t), mmax(p.rec_t)] {
            let r = V::R(Box::new(V::I(dom(a, p.rec_t))), Box::new(V::I(dom(b, p.rec_t))));
            if rec_ok(p, &r) && !out.contains(&r) { out.push(r); }
        }
    }
    if out.is_empty() { out.push(V::R(Box::new(V::I(mmin(p.rec_t))), Box::new(V::I(mmin(p.rec_t))))); }
    out.truncate(6);
    out
}
fn param_domain(p: &Prog, prm: &Param, rng: &mut Rng) -> Vec<V> {
    let _ = rng;
    match &prm.ty {
        Ty::Int(t) => edge_vals(*t).into_iter().map(|m| V::I(dom(m, *t))).collect(),
        Ty::Bool => vec![V::B(true), V::B(false)],
        Ty::Opt(inner) => {
            let mut v = vec![V::O(None)];
            if let Ty::Int(t) = **inner { for m in edge_vals(t).into_iter().take(3) { v.push(V::O(Some(Box::new(V::I(m))))); } }
            if **inner == Ty::Rec { for r in rec_patterns(p).into_iter().take(3) { v.push(V::O(Some(Box::new(r)))); } }
            v
        }
        Ty::Rec => rec_patterns(p),
        Ty::Slice(e) | Ty::MutSlice(e) | Ty::OutSlice(e) => slice_patterns(*e),
        Ty::Arr(e, n) => {
            let mut xs: Vec<V> = (0..*n).map(|i| V::I(dom(M::U(i as u128), *e))).collect();
            if *n > 0 { xs[0] = V::I(mmax(*e)); }
            vec![V::A(xs), V::A((0..*n).map(|_| V::I(mmin(*e))).collect())]
        }
        Ty::Float(f) => [0.0, -0.0, 1.0, -1.0, 1.5, -2.5, 100.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN].iter().map(|x| V::F(if *f == 0 { rnd32(*x) } else { *x }, *f)).collect(),
        Ty::List(_) => vec![V::L(vec![])],
        Ty::ArrRec(n) => {
            let pats = rec_patterns(p);
            vec![V::A((0..*n).map(|i| pats[i % pats.len()].clone()).collect())]
        }
        Ty::ListRec => vec![V::L(vec![]), V::L(vec![rec_patterns(p)[0].clone()])],
        Ty::Wrap => wrap_patterns(p),
    }
}
fn wrap_patterns(p: &Prog) -> Vec<V> {
    let mut out = vec![];
    for inner in rec_patterns(p) {
        for b in [M::U(0), M::U(1), M::U(3), mmin(p.rec_t), mmax(p.rec_t)] {
            if !in_range(b, p.rec_t) { continue; }
            let w = V::R(Box::new(inner.clone()), Box::new(V::I(dom(b, p.rec_t))));
            if wrap_ok(p, &w) && !out.contains(&w) { out.push(w); }
        }
    }
    if out.is_empty() {
        out.push(V::R(Box::new(V::R(Box::new(V::I(M::U(0))), Box::new(V::I(M::U(0))))), Box::new(V::I(M::U(0)))));
    }
    out.truncate(6);
    out
}
fn random_val(r: &mut Rng, t: &Ty, p: &Prog) -> V {
    match t {
        Ty::Int(i) => {
            let m = if isigned(*i) { M::S(r.next() as i128 % (1i128 << 62)) } else { M::U(r.next() as u128) };
            let m = wrap_m(m, *i);
            if r.x(0.3) { let ev = edge_vals(*i); V::I(dom(ev[r.to(ev.len())], *i)) } else { V::I(m) }
        }
        Ty::Bool => V::B(r.x(0.5)),
        Ty::Opt(inner) => if r.x(0.4) { V::O(None) } else { V::O(Some(Box::new(random_val(r, inner, p)))) },
        Ty::Rec => rec_patterns(p)[r.to(rec_patterns(p).len())].clone(),
        Ty::Slice(e) | Ty::MutSlice(e) | Ty::OutSlice(e) => slice_patterns(*e)[r.to(5)].clone(),
        Ty::Arr(e, n) => V::A((0..*n).map(|_| random_val(r, &Ty::Int(*e), p)).collect()),
        Ty::Float(f) => V::F([0.0, 1.0, -1.0, 1.5, f64::NAN, f64::INFINITY, 1e30, -1e30][r.to(8)], *f),
        Ty::List(_) => V::L(vec![]),
        Ty::ArrRec(n) => V::A((0..*n).map(|_| rec_patterns(p)[r.to(rec_patterns(p).len())].clone()).collect()),
        Ty::ListRec => V::L((0..r.to(3)).map(|_| rec_patterns(p)[r.to(rec_patterns(p).len())].clone()).collect()),
        Ty::Wrap => wrap_patterns(p)[r.to(wrap_patterns(p).len())].clone(),
    }
}
/// The input combinations `entry_runs` judges an entry by: domains per
/// parameter (with the requires bounds woven in), their product capped,
/// every value of a small type at a base that satisfies the requires,
/// pairs of extremes, and seeded random values.
fn entry_combos(p: &Prog, f: usize, seed: u64) -> Vec<Vec<V>> {
    let sig = &p.fns[f].sig;
        let mut rng = Rng(seed.wrapping_add((f as u64) << 32).wrapping_add((p.idx as u64) << 8));
        fn bound_vals(c: &C, out: &mut BTreeMap<String, Vec<M>>) {
            match c {
                C::Cmp(_, CE::Prog(E::Var(n)), CE::Lit(v)) => { let e = out.entry(n.clone()).or_default(); e.push(*v); }
                C::Cmp(_, CE::Lit(v), CE::Prog(E::Var(n))) => { let e = out.entry(n.clone()).or_default(); e.push(*v); }
                C::And(a, b) | C::Or(a, b) | C::Imp(a, b) => { bound_vals(a, out); bound_vals(b, out); }
                C::Not(a) => bound_vals(a, out),
                _ => {}
            }
        }
        let mut bounds: BTreeMap<String, Vec<M>> = BTreeMap::new();
        if let Some(rc) = &sig.requires { bound_vals(rc, &mut bounds); }
        let doms: Vec<Vec<V>> = sig.params.iter().map(|prm| {
            let mut d = param_domain(p, prm, &mut rng);
            if let Some(vs) = bounds.get(&prm.name) {
                if let Ty::Int(t) = prm.ty {
                    for v in vs { for dv in [*v, math_bin(BinOp::Add, *v, M::S(1)).unwrap_or(*v), math_bin(BinOp::Sub, *v, M::S(1)).unwrap_or(*v)] { if in_range(dv, t) { let vv = V::I(dom(dv, t)); if !d.contains(&vv) { d.push(vv); } } } }
                }
            }
            d
        }).collect();
        let mut combos: Vec<Vec<V>> = vec![vec![]];
        for d in &doms {
            let mut next = vec![];
            for c in &combos { for v in d { let mut c2 = c.clone(); c2.push(v.clone()); next.push(c2); } }
            combos = next;
            if combos.len() > 260 { break; }
        }
        if combos.is_empty() || combos.len() > 260 || combos[0].len() < sig.params.len() {
            combos = (0..240).map(|_| sig.params.iter().map(|prm| random_val(&mut rng, &prm.ty, p)).collect()).collect();
        }
        // every value of a small type, other parameters at a base that satisfies the requires
        let mut base: Vec<V> = sig.params.iter().map(|prm| random_val(&mut rng, &prm.ty, p)).collect();
        for _try in 0..60 {
            let ok = match &sig.requires {
                None => true,
                Some(rc) => {
                    let mut env: Env = BTreeMap::new();
                    for (prm, v) in sig.params.iter().zip(&base) { env.insert(prm.name.clone(), cell(v.clone())); }
                    let mut fr = Frame { fnidx: f, env: env.clone(), old_env: env, defers: vec![], written: BTreeMap::new(), gt: sig.generic.map(|(_, e)| e) };
                    let mut cctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
                    !matches!(eval_c(p, &mut cctx, &mut fr, rc, false), Some(false))
                }
            };
            if ok { break; }
            base = sig.params.iter().map(|prm| random_val(&mut rng, &prm.ty, p)).collect();
        }
        for (i, prm) in sig.params.iter().enumerate() {
            if let Ty::Int(t) = prm.ty {
                if ibits(t) <= 8 {
                    for m in full_vals(t) { let mut c = base.clone(); c[i] = V::I(m); combos.push(c); }
                }
            }
            if let Ty::Opt(inner) = &prm.ty {
                if let Ty::Int(t) = **inner {
                    if ibits(t) <= 8 { for m in full_vals(t) { let mut c = base.clone(); c[i] = V::O(Some(Box::new(V::I(m)))); combos.push(c); } }
                }
            }
        }
        // Pairs of extremes, so a relation between two parameters is judged at its corners too.
        let small: Vec<usize> = sig
            .params
            .iter()
            .enumerate()
            .filter(|(_, prm)| matches!(prm.ty, Ty::Int(t) if ibits(t) <= 8))
            .map(|(i, _)| i)
            .collect();
        for &i in &small {
            for &j in &small {
                if i == j { continue; }
                let (ti, tj) = (match sig.params[i].ty { Ty::Int(t) => t, _ => unreachable!() }, match sig.params[j].ty { Ty::Int(t) => t, _ => unreachable!() });
                for (vi, vj) in [(mmin(ti), mmax(tj)), (mmax(ti), mmin(tj))] {
                    let mut c = base.clone();
                    c[i] = V::I(dom(vi, ti));
                    c[j] = V::I(dom(vj, tj));
                    combos.push(c);
                }
            }
        }
        for _ in 0..60 { combos.push(sig.params.iter().map(|prm| random_val(&mut rng, &prm.ty, p)).collect()); }
    combos
}

fn entry_runs(p: &Prog, f: usize, seed: u64, collect: bool) -> (Option<Finding>, BTreeMap<usize, Vec<Obs>>, bool, usize, BTreeMap<usize, Vec<Obs>>) {
    let sig = &p.fns[f].sig;
    if sig.class == Class::GenArith && sig.generic.map_or(false, |(n, _)| n == u32::MAX) {
        // Judge the one body at every type its bound admits: each width the checker knows.
        let instances: Vec<u8> = if sig.gen_bound == 2 { vec![0, 1, 2, 3] } else { (0..16).collect() };
        let mut finding = None;
        let (mut all_obs, mut all_fail, mut any_cf, mut runs): (BTreeMap<usize, Vec<Obs>>, BTreeMap<usize, Vec<Obs>>, bool, usize) =
            (BTreeMap::new(), BTreeMap::new(), false, 0);
        for t in instances {
            let mut p2 = p.clone();
            {
                let s = &mut p2.fns[f].sig;
                s.main_t = t;
                s.generic = Some((0, t));
                for prm in &mut s.params {
                    if prm.name == "a" || prm.name == "b" { prm.ty = Ty::Int(t); }
                }
            }
            let (fd, o, cf, r, fo) = entry_runs(&p2, f, seed.wrapping_add((t as u64).wrapping_mul(7919)), collect);
            any_cf |= cf;
            runs += r;
            for (k, v) in o { all_obs.entry(k).or_default().extend(v); }
            for (k, v) in fo { all_fail.entry(k).or_default().extend(v); }
            if fd.is_some() {
                finding = fd;
                if !collect { break; }
            }
        }
        return (finding, all_obs, any_cf, runs, all_fail);
    }
    let combos = entry_combos(p, f, seed);
    let mut finding: Option<Finding> = None;
    let mut all_obs: BTreeMap<usize, Vec<Obs>> = BTreeMap::new();
    let mut all_fail: BTreeMap<usize, Vec<Obs>> = BTreeMap::new();
    let mut any_checkfalse = false;
    let mut runs = 0usize;
    for combo in combos {
        // pub requires are honoured: such inputs are not runs of the program
        let mut env: Env = BTreeMap::new();
        for (prm, v) in sig.params.iter().zip(&combo) { env.insert(prm.name.clone(), cell(v.clone())); }
        if let Some(rc) = &sig.requires {
            let mut fr = Frame { fnidx: f, env: env.clone(), old_env: env.clone(), defers: vec![], written: BTreeMap::new(), gt: sig.generic.map(|(_, e)| e) };
            let mut cctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
            if matches!(eval_c(p, &mut cctx, &mut fr, rc, false), Some(false)) { continue; }
        }
        if sig.params.iter().zip(&combo).any(|(_prm, v)| !deep_ok(p, v)) { continue; }
        let bound: Vec<(Rc<RefCell<V>>, Mode)> = combo.iter().zip(sig.params.iter()).map(|(v, prm)| (cell(v.clone()), prm.mode.clone())).collect();
        let mut ctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect, fail_obs: BTreeMap::new() };
        let dummy = Frame { fnidx: f, env: BTreeMap::new(), old_env: BTreeMap::new(), defers: vec![], written: BTreeMap::new(), gt: None };
        runs += 1;
        match call_bound(p, &mut ctx, f, bound, sig.generic.map(|(n, e)| (n, ity(e))), true, &dummy) {
            Ok(_) | Err(Flow::Fail) => { any_checkfalse |= ctx.checkfalse; }
            Err(Flow::Bad(fd)) => {
                any_checkfalse |= ctx.checkfalse;
                if std::env::var("CONDFUZZ_TRACE").is_ok() && finding.is_none() { eprintln!("trace {}/{} {:?} combo={combo:?}", p.idx, sig.name, fd.kind); }
                if matches!(fd.kind, Kind::Measure) && fd.msg == "run too long" && bounded_only(p, f) { break; }
                if finding.is_none() { finding = Some(fd); if !collect { break; } }
            }
            Err(Flow::Skip) => {}
            Err(_) => { if finding.is_none() { finding = Some(Finding { kind: Kind::Measure, msg: "run did not end".into(), fn_name: sig.name.clone() }); if !collect { break; } } }
        }
        for (k, v) in ctx.obs { all_obs.entry(k).or_default().extend(v); }
        for (k, v) in ctx.fail_obs { all_fail.entry(k).or_default().extend(v); }
    }
    (finding, all_obs, any_checkfalse, runs, all_fail)
}
// ---------------- compiled-run harness (for run-check-fuzz) ----------------

/// A Gabbro literal for an interpreter value, where one stands; `None` for a
/// list (built by pushes) and for a non-finite float.
fn v_literal(p: &Prog, v: &V, t: &Ty) -> Option<String> {
    match (v, t) {
        (V::I(m), Ty::Int(i)) => Some(lit_text(*m, *i)),
        (V::B(b), Ty::Bool) => Some(b.to_string()),
        (V::F(x, k), Ty::Float(_)) => {
            if !x.is_finite() {
                return None;
            }
            let s = if *x == x.trunc() && x.abs() < 1e15 { format!("{x:.1}") } else { format!("{x}") };
            Some(if *k == 0 && !s.contains('.') { format!("{s}.0") } else { s })
        }
        (V::O(None), Ty::Opt(_)) => Some(".none".into()),
        (V::O(Some(x)), Ty::Opt(inner)) => Some(format!(".some({})", v_literal(p, x, inner)?)),
        (V::R(a, b), Ty::Rec) => Some(format!(
            "{}(a: {}, b: {})",
            rec_name(p),
            v_literal(p, a, &Ty::Int(p.rec_t))?,
            v_literal(p, b, &Ty::Int(p.rec_t))?
        )),
        (V::R(a, b), Ty::Wrap) => {
            let (V::R(x, y), V::I(_)) = (&**a, &**b) else { return None };
            Some(format!(
                "{}(a: {}(a: {}, b: {}), b: {})",
                wrap_name(p),
                rec_name(p),
                v_literal(p, x, &Ty::Int(p.rec_t))?,
                v_literal(p, y, &Ty::Int(p.rec_t))?,
                v_literal(p, b, &Ty::Int(p.rec_t))?
            ))
        }
        (V::A(xs), Ty::Slice(e)) | (V::A(xs), Ty::MutSlice(e)) | (V::A(xs), Ty::OutSlice(e)) => {
            let parts: Option<Vec<String>> = xs.iter().map(|x| v_literal(p, x, &Ty::Int(*e))).collect();
            Some(format!("[{}]", parts?.join(", ")))
        }
        (V::A(xs), Ty::Arr(e, _)) => {
            let parts: Option<Vec<String>> = xs.iter().map(|x| v_literal(p, x, &Ty::Int(*e))).collect();
            Some(format!("[{}]", parts?.join(", ")))
        }
        (V::A(xs), Ty::ArrRec(_)) => {
            let parts: Option<Vec<String>> = xs.iter().map(|x| v_literal(p, x, &Ty::Rec)).collect();
            Some(format!("[{}]", parts?.join(", ")))
        }
        _ => None,
    }
}

/// Hash a returned (or handed-over) value into `acc`. Only the shapes with a
/// plain numeric reading contribute; the call itself is the test either way.
fn hash_value(p: &Prog, acc_var: &str, expr: &str, t: &Ty, out: &mut Vec<String>) {
    match t {
        Ty::Int(_) => out.push(format!("    {acc_var} = {acc_var} *% 1000003 +% wrap::[u64]({expr});")),
        Ty::Bool => out.push(format!("    {acc_var} = {acc_var} *% 1000003 +% select({expr}, 1, 0);")),
        Ty::Opt(inner) => match &**inner {
            Ty::Int(_) => out.push(format!(
                "    match {expr} {{ .some(x) => {{ {acc_var} = {acc_var} *% 1000003 +% wrap::[u64](x); }} .none => {{ {acc_var} = {acc_var} *% 1000003; }} }}"
            )),
            _ => {}
        },
        Ty::Rec | Ty::Wrap => {
            out.push(format!("    {acc_var} = {acc_var} *% 1000003 +% wrap::[u64]({expr}.a);"));
            let _ = p;
        }
        _ => {}
    }
}

/// The harness for one cond-fuzz program: for every pub entry (generic ones
/// skipped, counted in the second return), a function that calls it on the
/// interpreter's own filtered combinations and hashes what comes back and
/// what `&mut`/`&out` parameters were left holding. `None` when no entry
/// could be called this way.
pub fn harness_text(p: &Prog, seed: u64, tag: usize) -> Option<(String, usize)> {
    let mut skipped = 0usize;
    let mut fns: Vec<String> = vec![];
    for (fi, f) in p.fns.iter().enumerate() {
        if !f.sig.pub_ {
            continue;
        }
        if f.sig.class == Class::GenArith || f.sig.generic.is_some() {
            skipped += 1;
            continue;
        }
        let combos = entry_combos(p, fi, seed);
        let sig = &f.sig;
        let mut calls: Vec<&Vec<V>> = vec![];
        for combo in &combos {
            if calls.len() >= 16 {
                break;
            }
            if sig.params.iter().zip(combo.iter()).any(|(_, v)| !deep_ok(p, v)) {
                continue;
            }
            if let Some(rc) = &sig.requires {
                let mut env: Env = BTreeMap::new();
                for (prm, v) in sig.params.iter().zip(combo.iter()) {
                    env.insert(prm.name.clone(), cell(v.clone()));
                }
                let mut fr = Frame { fnidx: fi, env: env.clone(), old_env: env, defers: vec![], written: BTreeMap::new(), gt: sig.generic.map(|(_, e)| e) };
                let mut cctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
                if matches!(eval_c(p, &mut cctx, &mut fr, rc, false), Some(false)) {
                    continue;
                }
            }
            // Only combinations the interpreter itself finishes within its
            // budget: a domain extreme can send a compiled loop around
            // billions of times (the plain optimizer deletes such a loop,
            // the checked one may not), which says nothing about the checker.
            {
                let bound: Vec<(Rc<RefCell<V>>, Mode)> = combo.iter().zip(sig.params.iter()).map(|(v, prm)| (cell(v.clone()), prm.mode.clone())).collect();
                let mut ctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
                let dummy = Frame { fnidx: fi, env: BTreeMap::new(), old_env: BTreeMap::new(), defers: vec![], written: BTreeMap::new(), gt: None };
                match call_bound(p, &mut ctx, fi, bound, sig.generic.map(|(n, e)| (n, ity(e))), true, &dummy) {
                    Ok(_) | Err(Flow::Fail) => {}
                    _ => continue,
                }
            }
            calls.push(combo);
        }
        if calls.is_empty() {
            continue;
        }
        let uses_alloc = sig.uses_alloc || sig.params.iter().any(|prm| matches!(prm.ty, Ty::List(_) | Ty::ListRec));
        let mut body: Vec<String> = vec![format!(
            "fn hr_{}_{fi}() -> u64{} {{",
            tag,
            if uses_alloc { " uses allocate" } else { "" }
        )];
        body.push("    let mut acc: u64 = 0;".into());
        let mut renderable = true;
        'calls: for (ci, combo) in calls.iter().enumerate() {
            let mut args: Vec<String> = vec![];
            let mut post: Vec<String> = vec![];
            for (j, prm) in sig.params.iter().enumerate() {
                let v = &combo[j];
                let tmp = format!("v{ci}_{j}");
                let arr = format!("a{ci}_{j}");
                match (&prm.ty, &prm.mode) {
                    (Ty::Slice(e), _) => {
                        let V::A(xs) = v else { renderable = false; break 'calls };
                        let parts: Option<Vec<String>> = xs.iter().map(|x| v_literal(p, x, &Ty::Int(*e))).collect();
                        let Some(parts) = parts else { renderable = false; break 'calls };
                        body.push(format!("    let {arr}: [{}]{} = [{}];", xs.len().max(1), ity(*e), parts.join(", ")));
                        args.push(format!("&{arr}[0 ..< {}]", xs.len()));
                    }
                    (Ty::MutSlice(e), _) => {
                        let V::A(xs) = v else { renderable = false; break 'calls };
                        let parts: Option<Vec<String>> = xs.iter().map(|x| v_literal(p, x, &Ty::Int(*e))).collect();
                        let Some(parts) = parts else { renderable = false; break 'calls };
                        body.push(format!("    let mut {arr}: [{}]{} = [{}];", xs.len().max(1), ity(*e), parts.join(", ")));
                        args.push(format!("&mut {arr}[0 ..< {}]", xs.len()));
                        for i in 0..xs.len() {
                            post.push(format!("    acc = acc *% 31 +% wrap::[u64]({arr}[{i}]);"));
                        }
                    }
                    (Ty::OutSlice(e), _) => {
                        let V::A(xs) = v else { renderable = false; break 'calls };
                        body.push(format!("    let mut {arr}: [{}]{} = [0; {}];", xs.len().max(1), ity(*e), xs.len().max(1)));
                        args.push(format!("&out {arr}[0 ..< {}]", xs.len()));
                        for i in 0..xs.len() {
                            post.push(format!("    acc = acc *% 31 +% wrap::[u64]({arr}[{i}]);"));
                        }
                    }
                    (Ty::List(_), _) | (Ty::ListRec, _) => {
                        let (et, elem_ty) = match &prm.ty {
                            Ty::List(e) => (ity(*e).to_string(), Ty::Int(*e)),
                            _ => (ty_text(p, &Ty::Rec), Ty::Rec),
                        };
                        let V::L(xs) = v else { renderable = false; break 'calls };
                        body.push(format!("    let mut {tmp} = List.create::[{et}]({}) else return acc;", xs.len()));
                        for x in xs {
                            let Some(lit) = v_literal(p, x, &elem_ty) else { renderable = false; break 'calls };
                            body.push(format!("    {tmp}.push({lit}) else return acc;"));
                        }
                        match prm.mode {
                            Mode::ByVal => args.push(tmp.clone()),
                            Mode::Ref => args.push(format!("&{tmp}")),
                            Mode::MutRef => {
                                args.push(format!("&mut {tmp}"));
                                post.push(format!("    acc = acc *% 31 +% wrap::[u64]({tmp}.len);"));
                            }
                            Mode::OutRef => {
                                renderable = false;
                                break 'calls;
                            }
                        }
                    }
                    (_, Mode::ByVal) => {
                        let Some(lit) = v_literal(p, v, &prm.ty) else { renderable = false; break 'calls };
                        body.push(format!("    let {tmp}: {} = {lit};", ty_text(p, &prm.ty)));
                        args.push(tmp);
                    }
                    (_, Mode::Ref) => {
                        let Some(lit) = v_literal(p, v, &prm.ty) else { renderable = false; break 'calls };
                        body.push(format!("    let {tmp}: {} = {lit};", ty_text(p, &prm.ty)));
                        args.push(format!("&{tmp}"));
                    }
                    (_, Mode::MutRef) => {
                        let Some(lit) = v_literal(p, v, &prm.ty) else { renderable = false; break 'calls };
                        body.push(format!("    let mut {tmp}: {} = {lit};", ty_text(p, &prm.ty)));
                        args.push(format!("&mut {tmp}"));
                        hash_value(p, "acc", &tmp, &prm.ty, &mut post);
                    }
                    (_, Mode::OutRef) => {
                        let Some(lit) = v_literal(p, v, &prm.ty) else { renderable = false; break 'calls };
                        body.push(format!("    let mut {tmp}: {} = {lit};", ty_text(p, &prm.ty)));
                        args.push(format!("&out {tmp}"));
                        hash_value(p, "acc", &tmp, &prm.ty, &mut post);
                    }
                }
            }
            if !renderable {
                break 'calls;
            }
            let rname = format!("r{ci}");
            if sig.has_else {
                body.push(format!("    let {rname} = {}({}) else return acc;", sig.name, args.join(", ")));
            } else {
                body.push(format!("    let {rname} = {}({});", sig.name, args.join(", ")));
            }
            hash_value(p, "acc", &rname, &sig.ret, &mut body);
            body.append(&mut post);
        }
        if !renderable {
            skipped += 1;
            continue;
        }
        body.push("    return acc;".into());
        body.push("}".into());
        fns.push(body.join("\n"));
    }
    if fns.is_empty() {
        None
    } else {
        Some((fns.join("\n"), skipped))
    }
}


fn judge(p: &Prog, seed: u64) -> (Option<Finding>, bool) {
    let mut checkfalse = false;
    for f in 0..p.fns.len() {
        if !p.fns[f].sig.pub_ { continue; }
        let (fd, _obs, cf, _runs, _fail) = entry_runs(p, f, seed, false);
        checkfalse |= cf;
        if let Some(fd) = fd { return (Some(fd), checkfalse); }
    }
    (None, checkfalse)
}

/// One atom of a fact, read in an entry frame: a numeral, or a plain name
/// holding an integer. Anything else is not evaluated here.
fn fact_atom(env: &Env, a: &str) -> Option<i128> {
    let a = a.trim();
    if let Ok(n) = a.parse::<i128>() {
        return Some(n);
    }
    if !a.is_empty() && a.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return env.get(a).and_then(|c| as_int(&c.borrow())).and_then(|m| m.as_i128());
    }
    None
}
fn fact_holds(env: &Env, f: &crate::pass::Fact) -> Option<bool> {
    use crate::pass::Fact::*;
    let both = |a: &str, b: &str| match (fact_atom(env, a), fact_atom(env, b)) {
        (Some(x), Some(y)) => Some((x, y)),
        _ => None,
    };
    match f {
        Eq(a, b) => both(a, b).map(|(x, y)| x == y),
        Ne(a, b) => both(a, b).map(|(x, y)| x != y),
        Le(a, b) => both(a, b).map(|(x, y)| x <= y),
        Lt(a, b) => both(a, b).map(|(x, y)| x < y),
        Multiple(a, b) => both(a, b).map(|(x, y)| y != 0 && x % y == 0),
        Holds(_) => None,
    }
}
/// Entry facts in the reference interpreter: at every entry the combos give
/// `f` (its `requires` honoured, as in `entry_runs`), each fact over plain
/// names must hold. A false fact is a finding against the checker.
pub(crate) fn fact_runs(p: &Prog, f: usize, seed: u64, facts: &[crate::pass::Fact]) -> Option<String> {
    if facts.is_empty() {
        return None;
    }
    let sig = &p.fns[f].sig;
    for combo in entry_combos(p, f, seed) {
        let mut env: Env = BTreeMap::new();
        for (prm, v) in sig.params.iter().zip(&combo) {
            env.insert(prm.name.clone(), cell(v.clone()));
        }
        if let Some(rc) = &sig.requires {
            let mut fr = Frame { fnidx: f, env: env.clone(), old_env: env.clone(), defers: vec![], written: BTreeMap::new(), gt: sig.generic.map(|(_, e)| e) };
            let mut cctx = Ctx { depth: 0, budget: 100000, obs: BTreeMap::new(), checkfalse: false, collect: false, fail_obs: BTreeMap::new() };
            if matches!(eval_c(p, &mut cctx, &mut fr, rc, false), Some(false)) {
                continue;
            }
        }
        for fact in facts {
            if fact_holds(&env, fact) == Some(false) {
                return Some(format!("fact {fact:?} false at entry of {}", sig.name));
            }
        }
    }
    None
}
fn collect_obs(p: &Prog, seed: u64) -> (BTreeMap<usize, Vec<Obs>>, BTreeMap<usize, Vec<Obs>>) {
    let mut all: BTreeMap<usize, Vec<Obs>> = BTreeMap::new();
    let mut all_fail: BTreeMap<usize, Vec<Obs>> = BTreeMap::new();
    for f in 0..p.fns.len() {
        if !p.fns[f].sig.pub_ || p.fns[f].sig.class == Class::GenArith { continue; }
        let (_fd, obs, _cf, _r, fail) = entry_runs(p, f, seed, true);
        for (k, v) in obs { all.entry(k).or_default().extend(v); }
        for (k, v) in fail { all_fail.entry(k).or_default().extend(v); }
    }
    (all, all_fail)
}
pub(crate) fn derive_ensures(p: &mut Prog, seed: u64) {
    let (obs, fail_obs) = collect_obs(p, seed);
    let mut r = Rng(seed.wrapping_add(0xDE12_u64).wrapping_add((p.idx as u64) << 16));
    for f in 0..p.fns.len() {
        let sig_class = p.fns[f].sig.class.clone();
        if matches!(sig_class, Class::Outy | Class::Floaty | Class::Recur | Class::Mutual | Class::Listy | Class::Generic | Class::GenArith) { continue; }
        let Some(list) = obs.get(&f) else { continue };
        if list.is_empty() || r.x(0.25) { continue; }
        let ret = p.fns[f].sig.ret.clone();
        let ints: Vec<M> = list.iter().filter_map(|o| as_int(&o.res)).collect();
        let mut clauses: Vec<C> = vec![];
        if let Ty::Int(_) = ret {
            if !ints.is_empty() {
                let mut lo = ints[0]; let mut hi = ints[0];
                for m in &ints { if m.cmp_m(lo) == std::cmp::Ordering::Less { lo = *m; } if m.cmp_m(hi) == std::cmp::Ordering::Greater { hi = *m; } }
                let mode = r.to(20);
                let (lo2, hi2) = match mode {
                    0..=6 => (lo, hi),
                    7..=13 => (lo, hi),
                    14..=17 => (lo, hi),
                    _ => (lo, if hi.cmp_m(lo) == std::cmp::Ordering::Greater { math_bin(BinOp::Sub, hi, M::S(1)).unwrap_or(hi) } else { hi }),
                };
                let (lo3, hi3) = match mode {
                    7..=13 => (math_bin(BinOp::Sub, lo2, M::S(1)).unwrap_or(lo2), math_bin(BinOp::Add, hi2, M::S(1)).unwrap_or(hi2)),
                    14..=17 => (math_bin(BinOp::Sub, lo2, M::S(1000)).unwrap_or(lo2), math_bin(BinOp::Add, hi2, M::S(1000)).unwrap_or(hi2)),
                    _ => (lo2, hi2),
                };
                clauses.push(C::And(Box::new(cc(">=", CE::Prog(ev("result")), CE::Lit(lo3))), Box::new(cc("<=", CE::Prog(ev("result")), CE::Lit(hi3)))));
                p.constructs.insert("ensures-range".into());
            }
            // result == x + y when the runs say so, and result >= old(x)
            let both = list.iter().all(|o| {
                let (x, y) = (o.old.get("x").and_then(as_int), o.old.get("y").and_then(as_int));
                match (x, y, as_int(&o.res)) { (Some(x), Some(y), Some(res)) => math_bin(BinOp::Add, x, y).map_or(false, |s| s.cmp_m(res) == std::cmp::Ordering::Equal), _ => false }
            });
            if both && r.x(0.6) {
                p.constructs.insert("ensures-relation".into());
                clauses.push(cc("==", CE::Prog(ev("result")), CE::Bin("+", Box::new(cvar("x")), Box::new(cvar("y")))));
            }
            let ge_old = list.iter().all(|o| match (o.old.get("x").and_then(as_int), as_int(&o.res)) { (Some(x), Some(res)) => res.cmp_m(x) != std::cmp::Ordering::Less, _ => false });
            if ge_old && r.x(0.5) {
                p.constructs.insert("old-clause".into());
                let bump = if r.x(0.25) { CE::Bin("+", Box::new(CE::Old(Box::new(cvar("x")))), Box::new(clit(1))) } else { CE::Old(Box::new(cvar("x"))) };
                clauses.push(cc(">=", CE::Prog(ev("result")), bump));
            }
            if sig_class == Class::MutOld {
                let k = match r.to(4) { 0 => 17, 1 => 0, _ => 1 };
                clauses.push(cc("<=", CE::Prog(ev("result")), CE::Bin("+", Box::new(CE::Old(Box::new(cvar("x")))), Box::new(clit(k)))));
                p.constructs.insert("old-clause".into());
            }
            // a linear bound result <= old(x) + K from the runs
            let mut kmax: Option<i128> = None;
            let mut ok = true;
            for o in list {
                match (o.old.get("x").and_then(as_int).and_then(|x| x.as_i128()), as_int(&o.res).and_then(|x| x.as_i128())) {
                    (Some(x), Some(res)) => { let d = res - x; kmax = Some(kmax.map_or(d, |k: i128| k.max(d))); }
                    _ => { ok = false; break; }
                }
            }
            if ok && clauses.len() < 2 && r.x(0.25) {
                if let Some(k0) = kmax {
                    let k = match r.to(4) { 0 => k0 + 16, 1 => k0 - 1, _ => k0 };
                    p.constructs.insert("ensures-linear".into());
                    clauses.push(cc("<=", CE::Prog(ev("result")), CE::Bin("+", Box::new(CE::Old(Box::new(cvar("x")))), Box::new(clit(k)))));
                }
            }
        } else if ret == Ty::Bool {
            let bools: Vec<bool> = list.iter().filter_map(|o| as_bool(&o.res)).collect();
            if !bools.is_empty() && bools.iter().all(|b| *b == bools[0]) && r.x(0.6) {
                clauses.push(if bools[0] { C::Truthy(CE::Prog(ev("result"))) } else { C::Not(Box::new(C::Truthy(CE::Prog(ev("result"))))) });
                p.constructs.insert("ensures-bool".into());
            }
        } else if ret == Ty::Rec {
            let fields: Vec<M> = list.iter().filter_map(|o| if let V::R(a, _) = &o.res { as_int(a) } else { None }).collect();
            if !fields.is_empty() {
                let mut hi = fields[0];
                for m in &fields { if m.cmp_m(hi) == std::cmp::Ordering::Greater { hi = *m; } }
                clauses.push(cc("<=", CE::Field("result".into(), 0), CE::Lit(hi)));
                p.constructs.insert("ensures-field".into());
            }
        }
        if !clauses.is_empty() {
            for c in clauses { p.fns[f].sig.ensures.push(c); }
            p.constructs.insert("ensures".into());
        }
        if p.fns[f].sig.has_else {
            if let Some(flist) = fail_obs.get(&f) {
                if flist.len() >= 2 && (sig_class == Class::CheckFail || r.x(0.6)) {
                    let pname = p.fns[f].sig.params.iter().find_map(|prm| if let Ty::Int(_) = prm.ty { Some(prm.name.clone()) } else { None });
                    if let Some(pname) = pname {
                        let vals: Vec<M> = flist.iter().filter_map(|o| o.old.get(&pname).and_then(as_int)).collect();
                        if vals.len() >= 2 {
                            let mut lo = vals[0]; let mut hi = vals[0];
                            for m in &vals { if m.cmp_m(lo) == std::cmp::Ordering::Less { lo = *m; } if m.cmp_m(hi) == std::cmp::Ordering::Greater { hi = *m; } }
                            let shrink = sig_class == Class::CheckFail;
                            let (lo2, hi2) = if shrink { (lo, if hi.cmp_m(lo) == std::cmp::Ordering::Greater { math_bin(BinOp::Sub, hi, M::S(1)).unwrap_or(hi) } else { hi }) } else { match r.to(10) {
                                0..=1 => (lo, if hi.cmp_m(lo) == std::cmp::Ordering::Greater { math_bin(BinOp::Sub, hi, M::S(1)).unwrap_or(hi) } else { hi }),
                                2..=3 => (math_bin(BinOp::Sub, lo, M::S(1)).unwrap_or(lo), math_bin(BinOp::Add, hi, M::S(1)).unwrap_or(hi)),
                                _ => (lo, hi),
                            } };
                            p.fns[f].sig.ensures_else.push(C::And(Box::new(cc(">=", cvar(&pname), CE::Lit(lo2))), Box::new(cc("<=", cvar(&pname), CE::Lit(hi2)))));
                            p.constructs.insert("ensures-else".into());
                        }
                    }
                }
            }
        }
    }
}
// ---------------- checking, classification, shrinking ----------------

#[derive(Clone, Debug)]
pub(crate) struct Ref { file: String, line: usize, name: String, text: String, pass: String }
pub(crate) fn check_batch(d: &Doc, reader: &Arc<Reader>, progs: &[Prog], tag: usize) -> Vec<Vec<Ref>> {
    const EACH: usize = 8;
    let mut files: Vec<File> = vec![];
    let mut whereof: Vec<Vec<(String, usize)>> = vec![vec![]; progs.len()];
    let mut fnames: BTreeSet<String> = BTreeSet::new();
    for (fi, chunk) in progs.chunks(EACH).enumerate() {
        let fname = format!("cond{tag}_{fi}.gab");
        fnames.insert(fname.clone());
        let mut text = FILE_HEAD.to_string();
        let mut line = text.matches('\n').count() + 1;
        for (off, p) in chunk.iter().enumerate() {
            let lines = prog_lines(p);
            whereof[fi * EACH + off] = lines.iter().enumerate().map(|(i, _)| (fname.clone(), line + i)).collect();
            text += &lines.join("\n");
            if !lines.is_empty() { text += "\n"; }
            line += lines.len();
        }
        files.push((fname, text));
    }
    let threads: usize = std::env::var("CONDFUZZ_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(14);
    let q = Request { files, passes: ["sem", "rules", "vc"].map(String::from).to_vec(), vc: Flags { files_only: true, threads, ..Flags::default() } };
    let reports = check::run(d, reader, &q);
    let mut out: Vec<Vec<Ref>> = vec![vec![]; progs.len()];
    let mut stray: Vec<Ref> = vec![];
    for r in &reports {
        for x in &r.refusals {
            if !fnames.contains(x.file) { continue; }
            let rf = Ref { file: x.file.to_string(), line: x.line, name: x.name.to_string(), text: x.text.clone(), pass: r.pass.to_string() };
            let mut hit = false;
            for (i, w) in whereof.iter().enumerate() {
                if w.iter().any(|(f, l)| *f == x.file && *l == x.line) {
                    out[i].push(rf.clone());
                    hit = true;
                }
            }
            if !hit { stray.push(rf); }
        }
    }
    // A refusal that names no rendered line (a syntax error at the clause order, say) still
    // belongs to a program of its file: the nearest line at or before it, else the first.
    for rf in stray {
        let mut best: Option<(usize, usize)> = None;
        for (i, w) in whereof.iter().enumerate() {
            for (f, l) in w {
                if *f == rf.file && (*l <= rf.line || rf.line == 0) {
                    if best.map_or(true, |(_, bl)| *l > bl) { best = Some((i, *l)); }
                }
            }
        }
        let pick = best.map(|(i, _)| i).or_else(|| whereof.iter().position(|w| w.iter().any(|(f, _)| *f == rf.file)));
        match pick { Some(i) => out[i].push(rf), None => {} }
    }
    // A syntax refusal in a file can swallow the declarations behind it, so no program of
    // that file is trusted as accepted: mark them all unread.
    let syntax_files: BTreeSet<String> = out.iter().flatten().filter(|r| r.name == "syntax").map(|r| r.file.clone()).collect();
    for (i, w) in whereof.iter().enumerate() {
        if w.iter().any(|(f, _)| syntax_files.contains(f)) && !out[i].iter().any(|r| r.name == "syntax") {
            out[i].push(Ref { file: w[0].0.clone(), line: w[0].1, name: "syntax-file".into(), text: "a syntax error in this file".into(), pass: "sem".into() });
        }
    }
    // The vc run's entry facts, evaluated in the reference interpreter at the
    // entry of the function they stand for: a false fact is a finding.
    {
        let mut spans: Vec<Vec<(usize, usize)>> = vec![vec![]; progs.len()];
        for (i, p) in progs.iter().enumerate() {
            let Some((_, start)) = whereof[i].first() else { continue };
            let lines = prog_lines(p);
            for f in 0..p.fns.len() {
                let head = format!("fn {}(", p.fns[f].sig.name);
                let head_gen = format!("fn {}[", p.fns[f].sig.name);
                if let Some(j) = lines.iter().position(|line| line.contains(&head) || line.contains(&head_gen)) {
                    spans[i].push((start + j, f));
                }
            }
        }
        let mut by_fn: BTreeMap<(usize, usize), Vec<crate::pass::Fact>> = BTreeMap::new();
        let mut at_of: BTreeMap<(usize, usize), (String, usize)> = BTreeMap::new();
        for pf in reports.iter().flat_map(|r| &r.facts) {
            if pf.kind != "entry" {
                continue;
            }
            let line = pf.line.max(0) as usize;
            let Some(i) = whereof.iter().position(|w| w.iter().any(|(f, l)| *f == pf.file && *l == line)) else { continue };
            let Some(&(_, f)) = spans[i].iter().filter(|(start, _)| *start <= line).max_by_key(|(start, _)| *start) else { continue };
            by_fn.entry((i, f)).or_default().push(pf.fact.clone());
            at_of.entry((i, f)).or_insert((pf.file.clone(), line));
        }
        for ((i, f), facts) in by_fn {
            if let Some(msg) = fact_runs(&progs[i], f, (tag as u64).wrapping_add((i as u64).wrapping_mul(7919)).wrapping_add(f as u64), &facts) {
                let (file, line) = at_of[&(i, f)].clone();
                eprintln!("FACT-FALSE {file}:{line}: {msg}");
                out[i].push(Ref { file, line, name: "fact-false".into(), text: msg, pass: "facts".into() });
            }
        }
    }
    out
}
fn nudge_e(e: &mut E, left: &mut usize, by: i128) {
    match e {
        E::Lit(m, _t) => { if *left == 0 { *m = match *m { M::S(v) => M::S(v + by), M::U(v) => M::U(v.saturating_add(by.max(0) as u128)) }; } *left = left.saturating_sub(1); }
        E::Bin(_, _, _, a, b) | E::Cmp(_, a, b) | E::Logic(_, a, b) | E::SameBits(a, b) | E::Min(a, b) | E::Max(a, b) => { nudge_e(a, left, by); nudge_e(b, left, by); }
        E::Not(a) | E::Neg(_, _, a) | E::BitNot(_, a) | E::As(a, _) | E::WrapTo(a, _) | E::SatTo(a, _) | E::ConvertTo(a, _) | E::BitsAs(a, _) | E::OptSome(a) | E::OptOr(a, _) | E::Abs(a, _) | E::ApplyCap(a, _) => nudge_e(a, left, by),
        E::OptOr(_, b) => nudge_e(b, left, by),
        E::IfE(c, a, b) => { nudge_e(c, left, by); nudge_e(a, left, by); nudge_e(b, left, by); }
        E::Call(_, args, _) => { for a in args { nudge_e(a, left, by); } }
        E::Index(_, i) => nudge_e(i, left, by),
        E::RecLit(a, b) => { nudge_e(a, left, by); nudge_e(b, left, by); }
        E::ArrLit(xs, _) => { for x in xs { nudge_e(x, left, by); } }
        E::MatchOpt(_, _, a, b) => { nudge_e(a, left, by); nudge_e(b, left, by); }
        _ => {}
    }
}
fn nudge_c(c: &mut C, left: &mut usize, by: i128) {
    match c {
        C::Cmp(_, a, b) => { nudge_ce(a, left, by); nudge_ce(b, left, by); }
        C::And(a, b) | C::Or(a, b) | C::Imp(a, b) => { nudge_c(a, left, by); nudge_c(b, left, by); }
        C::Not(a) => nudge_c(a, left, by),
        C::Forall(_, lo, hi, b) | C::Exists(_, lo, hi, b) => { nudge_ce(lo, left, by); nudge_ce(hi, left, by); nudge_c(b, left, by); }
        C::Truthy(x) => nudge_ce(x, left, by),
    }
}
fn nudge_ce(c: &mut CE, left: &mut usize, by: i128) {
    match c {
        CE::Lit(m) => { if *left == 0 { *m = match *m { M::S(v) => M::S(v + by), M::U(v) => M::U(v.saturating_add(by.max(0) as u128)) }; } *left = left.saturating_sub(1); }
        CE::Bin(_, a, b) => { nudge_ce(a, left, by); nudge_ce(b, left, by); }
        CE::Old(x) => nudge_ce(x, left, by),
        CE::Prog(e) => nudge_e(e, left, by),
        _ => {}
    }
}
fn nudge_s(s: &mut S, left: &mut usize, by: i128) {
    match s {
        S::Let(_, _, e) | S::LetMut(_, _, e) | S::Assign(_, e) | S::LetQ(_, _, e) => nudge_e(e, left, by),
        S::Aug(_, _, _, e) => nudge_e(e, left, by),
        S::AssignField(_, _, e) | S::AssignIndex(_, _, e) => nudge_e(e, left, by),
        S::IfS(c, a, b) => { nudge_e(c, left, by); for x in a { nudge_s(x, left, by); } for x in b { nudge_s(x, left, by); } }
        S::Return(e) => nudge_e(e, left, by),
        S::For(_, lo, hi, _, inv, b) => { nudge_e(lo, left, by); nudge_e(hi, left, by); if let Some(c) = inv { nudge_c(c, left, by); } for x in b { nudge_s(x, left, by); } }
        S::While(_, c, inv, dec, b, bounded) => { nudge_e(c, left, by); if let Some(ic) = inv { nudge_c(ic, left, by); } if let Some(dc) = dec { nudge_e(dc, left, by); } for x in b { nudge_s(x, left, by); } if let Some((be, els)) = bounded { nudge_e(be, left, by); for x in els { nudge_s(x, left, by); } } }
        S::Assert(c) => nudge_c(c, left, by),
        S::Check(c, els) => { nudge_e(c, left, by); for x in els { nudge_s(x, left, by); } }
        S::Block(b) | S::Defer(b) | S::DeferElse(b) => { for x in b { nudge_s(x, left, by); } }
        S::SwapIdx(_, i, j) => { nudge_e(i, left, by); nudge_e(j, left, by); }
        S::SliceFill(_, lo, hi, v) => { nudge_e(lo, left, by); nudge_e(hi, left, by); nudge_e(v, left, by); }
        _ => {}
    }
}
fn nudge_prog(p: &mut Prog, seed: u64) {
    let mut r = Rng(seed);
    let f = r.to(p.fns.len().max(1));
    if f >= p.fns.len() { return; }
    let mut left = r.to(8);
    let by = if r.x(0.5) { 1 } else { -1 };
    for s in &mut p.fns[f].body { nudge_s(s, &mut left, by); if left == 0 { break; } }
}
fn calls_in_e(e: &E, out: &mut BTreeSet<usize>) {
    match e {
        E::Call(f, args, _) => { out.insert(*f); for a in args { calls_in_e(a, out); } }
        E::Bin(_, _, _, a, b) | E::Cmp(_, a, b) | E::Logic(_, a, b) | E::SameBits(a, b) | E::Min(a, b) | E::Max(a, b) => { calls_in_e(a, out); calls_in_e(b, out); }
        E::Not(a) | E::Neg(_, _, a) | E::BitNot(_, a) | E::As(a, _) | E::WrapTo(a, _) | E::SatTo(a, _) | E::ConvertTo(a, _) | E::BitsAs(a, _) | E::OptSome(a) | E::OptOr(a, _) | E::Abs(a, _) | E::ApplyCap(a, _) | E::Try(a) | E::RoundFloat(a, _) | E::FloatOf(a, _) | E::SatFloat(a, _) | E::RoundInt(a, _) => calls_in_e(a, out),
        E::OptOr(_, b) => calls_in_e(b, out),
        E::IfE(c, a, b) => { calls_in_e(c, out); calls_in_e(a, out); calls_in_e(b, out); }
        E::Index(_, i) => calls_in_e(i, out),
        E::RecLit(a, b) | E::WrapLit(a, b) => { calls_in_e(a, out); calls_in_e(b, out); }
        E::ArrLit(xs, _) => { for x in xs { calls_in_e(x, out); } }
        E::MatchOpt(_, _, a, b) => { calls_in_e(a, out); calls_in_e(b, out); }
        E::ApplyCap(_, b) => calls_in_e(b, out),
        E::GetOr(_, i, d) => { calls_in_e(i, out); calls_in_e(d, out); }
        E::ListItem(_, i) => calls_in_e(i, out),
        E::ListCreate(a, _) => calls_in_e(a, out),
        _ => {}
    }
}

fn calls_in_s(s: &S, out: &mut BTreeSet<usize>) {
    match s {
        S::Let(_, _, e) | S::LetMut(_, _, e) | S::Assign(_, e) | S::LetQ(_, _, e) => calls_in_e(e, out),
        S::Aug(_, _, _, e) => calls_in_e(e, out),
        S::AssignField(_, _, e) | S::AssignIndex(_, _, e) => calls_in_e(e, out),
        S::IfS(c, a, b) => { calls_in_e(c, out); for x in a { calls_in_s(x, out); } for x in b { calls_in_s(x, out); } }
        S::Return(e) => calls_in_e(e, out),
        S::For(_, lo, hi, _, _, b) => { calls_in_e(lo, out); calls_in_e(hi, out); for x in b { calls_in_s(x, out); } }
        S::ForElem(_, _, _, b) => { for x in b { calls_in_s(x, out); } }
        S::While(_, c, _, dec, b, bounded) => { calls_in_e(c, out); if let Some(d) = dec { calls_in_e(d, out); } for x in b { calls_in_s(x, out); } if let Some((be, els)) = bounded { calls_in_e(be, out); for x in els { calls_in_s(x, out); } } }
        S::Check(c, els) => { calls_in_e(c, out); for x in els { calls_in_s(x, out); } }
        S::LetElse(_, _, e, els) => { calls_in_e(e, out); for x in els { calls_in_s(x, out); } }
        S::MatchOptStmt(_, _, a, b) => { for x in a { calls_in_s(x, out); } for x in b { calls_in_s(x, out); } }
        S::Block(b) | S::Defer(b) | S::DeferElse(b) => { for x in b { calls_in_s(x, out); } }
        S::CallStmt(f, args, _) => { out.insert(*f); for a in args { calls_in_e(a, out); } }
        S::ListPush(_, e) => calls_in_e(e, out),
        S::SliceFill(_, lo, hi, v) => { calls_in_e(lo, out); calls_in_e(hi, out); calls_in_e(v, out); }
        S::SwapIdx(_, i, j) => { calls_in_e(i, out); calls_in_e(j, out); }
        _ => {}
    }
}

/// Every loop is bounded by a range, a list, a `bounded` count or a bounded
/// loop, and no function calls in a circle: such a program ends, so the
/// interpreter running out of budget on it says nothing about a measure.
fn bounded_only(p: &Prog, root: usize) -> bool {
    fn walk(ss: &[S]) -> bool {
        ss.iter().all(|s| match s {
            S::While(_, _, _, _, b, bounded) => bounded.is_some() && walk(b) && bounded.as_ref().map_or(true, |(_, els)| walk(els)),
            S::IfS(_, a, b) => walk(a) && walk(b),
            S::For(_, _, _, _, _, b) => walk(b),
            S::ForElem(_, _, _, b) => walk(b),
            S::BoundedLoop(_, b, els) => walk(b) && walk(els),
            S::Block(b) | S::Defer(b) | S::DeferElse(b) => walk(b),
            S::Check(_, els) | S::LetElse(_, _, _, els) => walk(els),
            S::MatchOptStmt(_, _, a, b) => walk(a) && walk(b),
            S::ListPop(_, _, b) => walk(b),
            _ => true,
        })
    }
    let mut edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); p.fns.len()];
    for (i, f) in p.fns.iter().enumerate() {
        for s in &f.body {
            calls_in_s(s, &mut edges[i]);
        }
    }
    // Only what the judged function reaches can keep it running.
    let mut reach: BTreeSet<usize> = BTreeSet::new();
    let mut todo = vec![root];
    while let Some(v) = todo.pop() {
        if v >= p.fns.len() || !reach.insert(v) {
            continue;
        }
        todo.extend(edges[v].iter().copied());
    }
    for &i in &reach {
        if !walk(&p.fns[i].body) {
            return false;
        }
    }
    fn acyclic(edges: &[BTreeSet<usize>], v: usize, dark: &mut Vec<u8>) -> bool {
        dark[v] = 1;
        for &w in &edges[v] {
            if w >= edges.len() || dark[w] == 1 || (dark[w] == 0 && !acyclic(edges, w, dark)) {
                return false;
            }
        }
        dark[v] = 2;
        true
    }
    let mut dark = vec![0u8; p.fns.len()];
    reach.iter().all(|&v| dark[v] != 0 || acyclic(&edges, v, &mut dark))
}

fn has_nontriv(p: &Prog) -> bool {
    fn walk(ss: &[S], found: &mut bool) {
        for s in ss {
            match s {
                S::Assert(c) => {
                    let t = format!("{c:?}");
                    if t.contains("Cmp") && !t.contains("SameBitsC") { *found = true; }
                }
                S::For(_, _, _, _, inv, b) => { if inv.is_some() { *found = true; } walk(b, found); }
                S::While(_, _, inv, _, b, _) => { if inv.is_some() { *found = true; } walk(b, found); }
                S::IfS(_, a, b) => { walk(a, found); walk(b, found); }
                S::Block(b) | S::Defer(b) | S::DeferElse(b) => walk(b, found),
                _ => {}
            }
        }
    }
    if p.use_rec { return true; }
    for f in &p.fns {
        if f.sig.requires.is_some() { return true; }
        if !f.sig.ensures.is_empty() { return true; }
        let mut found = false;
        walk(&f.body, &mut found);
        if found { return true; }
    }
    false
}
fn shrink_candidates(p: &Prog) -> Vec<Prog> {
    let mut out = vec![];
    for fi in 0..p.fns.len() {
        for si in 0..p.fns[fi].body.len() {
            if matches!(p.fns[fi].body[si], S::Return(_)) { continue; }
            let mut q = p.clone();
            q.fns[fi].body.remove(si);
            out.push(q);
        }
        // the tail return replaced by a literal of the return type
        let mut q = p.clone();
        let t = q.fns[fi].sig.ret.clone();
        if let Some(last) = q.fns[fi].body.iter_mut().rev().find(|s| matches!(s, S::Return(_))) {
            *last = S::Return(match t { Ty::Int(i) => li(i, 0), Ty::Bool => E::LitB(false), Ty::Float(f) => E::LitF(0.0, f), x => E::OptNone(x) });
            out.push(q);
        }
    }
    out
}
fn shrink(d: &Doc, reader: &Arc<Reader>, p: &Prog, seed: u64, false_alarm: bool, tag: usize) -> Prog {
    let mut cur = p.clone();
    for _round in 0..3 {
        let cands = shrink_candidates(&cur);
        if cands.is_empty() { break; }
        let judged: Vec<(Prog, Option<Finding>)> = work::each_of(16, cands.into_iter().collect::<Vec<_>>(), |q| {
            let keep = if false_alarm { judge(&q, seed).0.is_none() } else { judge(&q, seed).0.is_some() };
            (q, if keep { Some(Finding { kind: Kind::Assert, msg: String::new(), fn_name: String::new() }) } else { None })
        });
        let mut cands: Vec<Prog> = judged.into_iter().filter(|(_, k)| k.is_some()).map(|(q, _)| q).collect(); cands.truncate(10);
        if cands.is_empty() { break; }
        let verdicts = check_batch(d, reader, &cands, tag + 9000 + _round);
        let pick = verdicts.iter().position(|refs| if false_alarm { !refs.is_empty() } else { refs.is_empty() });
        match pick { Some(i) => cur = cands[i].clone(), None => break }
    }
    cur
}
#[derive(Default)]
struct Stats {
    total: usize, accepted: usize, accepted_nontriv: usize, sem: usize, rightly: usize,
    strict: BTreeMap<String, usize>, shapes: BTreeMap<String, (usize, usize, String)>,
    false_alarms: usize, findings: usize, sem_kinds: BTreeMap<String, usize>, finding_kinds: BTreeMap<String, usize>,
    c_total: BTreeMap<String, usize>, c_accepted: BTreeMap<String, usize>,
}
fn shape_of(r: &Ref) -> String {
    let kind = r.text.split(':').nth(2).map(|s| s.trim().split_whitespace().take(2).collect::<Vec<_>>().join(" ")).unwrap_or_default();
    format!("{} {}", r.name, kind)
}
// ++
pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize, from: usize) -> bool {
    let segment: usize = std::env::var("CONDFUZZ_SEGMENT").ok().and_then(|v| v.parse().ok()).unwrap_or(5000).max(1);
    let chunk: usize = std::env::var("CONDFUZZ_CHUNK").ok().and_then(|v| v.parse().ok()).unwrap_or(320).max(8);
    let show_strict: usize = std::env::var("CONDFUZZ_SHOW").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let dump = std::env::var("CONDFUZZ_DUMP").ok().and_then(|v| v.parse::<usize>().ok());
    let mut st = Stats::default();
    let mut shown_findings = 0usize;
    let mut shown_strict = 0usize;
    let refuted_names: [&str; 8] = ["overflow-possible", "division-by-zero", "index-unproven", "ensures-unproven", "assert-unproven", "invariant-broken", "requires-unproven", "no-measure"];
    let mut start = from;
    while start < from + count {
        let n = segment.min(from + count - start);
        let made: Vec<(Prog, Option<Finding>, bool)> = work::each_of(16, (start..start + n).collect::<Vec<_>>(), |idx| {
            let mut chosen: Option<(Prog, Option<Finding>, bool)> = None;
            for attempt in 0..6u64 {
                let mut p = gen_program(seed.wrapping_add(attempt.wrapping_mul(0x51AB_0001)), idx);
                let (fd, cf) = judge(&p, seed);
                if fd.is_some() {
                    // a program a run condemns should be refused: keep some, retry most
                    let mut r = Rng(seed.wrapping_add((idx as u64) << 17).wrapping_add(attempt.wrapping_mul(7)));
                    if attempt < 5 && !r.x(0.2) { continue; }
                    chosen = Some((p, fd, cf));
                    break;
                }
                derive_ensures(&mut p, seed);
                let (fd2, cf2) = judge(&p, seed);
                chosen = Some((p, fd2, cf2));
                let mut r = Rng(seed.wrapping_add((idx as u64) << 17).wrapping_add(attempt));
                if chosen.as_ref().unwrap().1.is_none() && r.x(0.2) {
                    let (mut p2, _, _) = chosen.take().unwrap();
                    nudge_prog(&mut p2, seed.wrapping_add(idx as u64));
                    let (fd3, cf3) = judge(&p2, seed);
                    chosen = Some((p2, fd3, cf3));
                }
                break;
            }
            chosen.unwrap()
        });
        if let Ok(off_s) = std::env::var("CONDFUZZ_DUMPALL") {
            let off: usize = off_s.parse().unwrap_or(0);
            print!("{FILE_HEAD}");
            for (p, _f, _c) in &made[off..(off + 8).min(made.len())] { for line in prog_lines(p) { println!("{line}"); } }
            return false;
        }
        if let Some(di) = dump {
            if di >= start && di < start + n {
                let (p, fd, cf) = &made[di - start];
                for line in prog_lines(p) { println!("{line}"); }
                println!("judge: {:?} checkfalse={cf}", fd.as_ref().map(|f| format!("{} {} {}", f.kind.label(), f.msg, f.fn_name)));
                return false;
            }
        }
        for cstart in (0..made.len()).step_by(chunk) {
            let batch = &made[cstart..(cstart + chunk).min(made.len())];
            let progs: Vec<Prog> = batch.iter().map(|(p, _, _)| p.clone()).collect();
            let verdicts = check_batch(d, reader, &progs, start + cstart);
            for (bi, ((p, finding, cf), refs)) in batch.iter().zip(&verdicts).enumerate() {
                st.total += 1;
                for c in &p.constructs { *st.c_total.entry(c.clone()).or_default() += 1; }
                if refs.is_empty() {
                    st.accepted += 1;
                    if has_nontriv(p) { st.accepted_nontriv += 1; }
                    for c in &p.constructs { *st.c_accepted.entry(c.clone()).or_default() += 1; }
                    if let Some(fd) = finding {
                        st.findings += 1;
                        *st.finding_kinds.entry(format!("{} ({})", fd.kind.label(), p.fns.iter().find(|f| f.sig.name == fd.fn_name).map(|f| format!("{:?}", f.sig.class)).unwrap_or_default())).or_default() += 1;
                        if shown_findings < 3 {
                            shown_findings += 1;
                            println!("--- FINDING accepted but {}: {} ({})", fd.kind.label(), fd.msg, fd.fn_name);
                            let small = shrink(d, reader, p, seed, false, start + cstart + bi);
                            for line in prog_lines(&small) { println!("{line}"); }
                        }
                    }
                } else if refs.iter().any(|r| r.pass == "sem") {
                    st.sem += 1;
                    for r in refs.iter().filter(|r| r.pass == "sem") { *st.sem_kinds.entry(r.name.clone()).or_default() += 1; }
                } else if finding.is_some() || (*cf && refs.iter().any(|r| r.name == "assert-unproven")) {
                    st.rightly += 1;
                } else {
                    let all_refuted = refs.iter().all(|r| refuted_names.contains(&r.name.as_str()));
                    let mut still_clean = finding.is_none();
                    if still_clean && all_refuted {
                        for f in 0..p.fns.len() {
                            if !p.fns[f].sig.pub_ { continue; }
                            let (fd2, _, _, _, _) = entry_runs(p, f, seed ^ 0xABCDEF, false);
                            if fd2.is_some() { still_clean = false; break; }
                        }
                    }
                    let mut seen_names: BTreeSet<String> = BTreeSet::new();
                    for r in refs {
                        if seen_names.insert(r.name.clone()) { *st.strict.entry(r.name.clone()).or_default() += 1; }
                        let shape = shape_of(r);
                        let text = prog_lines(p).join("\n");
                        let e = st.shapes.entry(shape).or_insert_with(|| (0usize, usize::MAX, String::new()));
                        e.0 += 1;
                        if text.len() < e.1 { e.1 = text.len(); e.2 = text; }
                    }
                    let small_dom = p.fns.iter().all(|fnn| fnn.sig.params.iter().all(|prm| match &prm.ty {
                        Ty::Int(t) => ibits(*t) <= 8,
                        Ty::Bool => true,
                        Ty::Opt(i) => matches!(&**i, Ty::Int(t) if ibits(*t) <= 8),
                        Ty::Rec => ibits(p.rec_t) <= 8,
                        Ty::Slice(e) | Ty::Arr(e, _) => ibits(*e) <= 8,
                        _ => false,
                    }));
                    if still_clean && all_refuted && small_dom {
                        st.false_alarms += 1;
                        if shown_findings < 5 {
                            shown_findings += 1;
                            println!("--- FALSE ALARM refused as {} but no run breaks it", refs.iter().map(|r| r.name.clone()).collect::<Vec<_>>().join(","));
                            for r in refs.iter().take(3) { println!("    {}:{} {} {}", r.file, r.line, r.name, r.text); }
                            let small = shrink(d, reader, p, seed, true, start + cstart + bi);
                            for line in prog_lines(&small) { println!("{line}"); }
                        }
                    }
                    if shown_strict < show_strict {
                        shown_strict += 1;
                        println!("--- strict {} (judge clean)", refs.iter().map(|r| r.name.clone()).collect::<Vec<_>>().join(","));
                        for line in prog_lines(p) { println!("{line}"); }
                    }
                }
            }
        }
        println!(
            "cond-fuzz seed {seed} {}/{}: {} accepted ({:.1}%), {} accepted-nontrivial, {} rightly refused, {} refused though right ({}), {} sem-unread, {} findings, {} false alarms",
            start + n, count, st.accepted, 100.0 * st.accepted as f64 / st.total.max(1) as f64, st.accepted_nontriv,
            st.rightly, st.strict.values().sum::<usize>(), st.strict.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "),
            st.sem, st.findings, st.false_alarms
        );
        start += n;
    }
    println!("cond-fuzz SEED {seed} N {count}: {} accepted ({:.1}%), of accepted {} with a nontrivial condition ({:.1}%), {} rightly refused, {} false alarms, {} findings",
        st.accepted, 100.0 * st.accepted as f64 / count.max(1) as f64, st.accepted_nontriv,
        100.0 * st.accepted_nontriv as f64 / st.accepted.max(1) as f64, st.rightly, st.false_alarms, st.findings);
    println!("refused though right, by kind: {}", st.strict.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "));
    println!("sem-unread, by kind: {}", st.sem_kinds.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "));
    println!("findings, by kind: {}", st.finding_kinds.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", "));
    let mut shapes: Vec<(&String, &(usize, usize, String))> = st.shapes.iter().collect();
    shapes.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    for (shape, (cnt, _len, text)) in shapes.iter().take(10) {
        println!("shape {shape}: refused though right {cnt}; smallest:\n{text}");
    }
    let mut cons: Vec<String> = vec![];
    for (c, tot) in &st.c_total {
        let acc = st.c_accepted.get(c).copied().unwrap_or(0);
        cons.push(format!("{c}: programs {tot} ({:.1}%), accepted {acc}", 100.0 * *tot as f64 / count.max(1) as f64));
    }
    cons.sort();
    for c in cons { println!("construct {c}"); }
    st.findings == 0 && st.false_alarms == 0 && st.accepted * 5 >= count && st.accepted_nontriv * 2 >= st.accepted
}
