//! Seeded test cases for kernels: buffer lengths, scalar values and contents that
//! satisfy the kernel's `requires`, so a CPU/GPU comparison is not the vacuous
//! all-zeros one. Lengths are solved from the `requires` clauses (equalities
//! between `.len`/`extents`/`blocks`, modulo and bound clauses, evaluated with a
//! small host interpreter for the length expressions, helper calls included);
//! contents follow the `forall` bound clauses a kernel states (sorted row starts
//! bounded by a length, column indices below a length) and the shape of an
//! `offsets` parameter (the exclusive scan of digit counts its scan step made).
//! Everything is driven by a seed; different seeds give different lengths that do
//! not divide the group size unless a clause forces a multiple.
use super::cx::*;
use super::func::param_by_ptr;
use super::types::*;
use crate::vc::prog::*;
use std::collections::HashMap;
use std::sync::Arc;

/// SplitMix64: small, seedable, no dependencies.
#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed ^ 0x9E37_79B9_7F4A_7C15)
    }
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        if n == 0 {
            0
        } else {
            self.next() % n
        }
    }
}

#[derive(Clone)]
pub enum ParamShape {
    Scalar(Ty),
    Slice { elem: Ty },
    View { elem: Ty, rank: usize },
    Fixed { inner: Ty },
    Offsets,
    Appender { elem: Ty },
}

pub fn classify(p: &Prog, ty: &Ty) -> ParamShape {
    let pt = plain(ty);
    match &*pt {
        Tk::S(x) => return ParamShape::Slice { elem: x.clone() },
        Tk::R(_, x) => {
            let inner = plain(x);
            return match &*inner {
                Tk::S(e) => ParamShape::Slice { elem: e.clone() },
                Tk::N(n, a, _, _) if &**n == "view" && !a.is_empty() => ParamShape::View {
                    elem: a[0].clone(),
                    rank: a.get(1).and_then(|r| const_of(p, &show(r))).map(|v| v.max(0) as usize).unwrap_or(2),
                },
                Tk::N(n, _, _, _) if &**n == "offsets" => ParamShape::Offsets,
                Tk::N(n, a, _, _) if &**n == "appender" && !a.is_empty() => ParamShape::Appender { elem: a[0].clone() },
                _ => ParamShape::Fixed { inner },
            };
        }
        _ => {}
    }
    if let Some((h, fat)) = held(&pt) {
        let hi = plain(&h);
        match &*hi {
            Tk::S(e) if fat => return ParamShape::Slice { elem: e.clone() },
            Tk::N(n, a, _, _) if fat && &**n == "view" && !a.is_empty() => {
                return ParamShape::View {
                    elem: a[0].clone(),
                    rank: a.get(1).and_then(|r| const_of(p, &show(r))).map(|v| v.max(0) as usize).unwrap_or(2),
                }
            }
            Tk::N(n, _, _, _) if fat && &**n == "offsets" => return ParamShape::Offsets,
            Tk::N(n, a, _, _) if fat && &**n == "appender" && !a.is_empty() => return ParamShape::Appender { elem: a[0].clone() },
            Tk::N(n, _, _, _) if fat && &**n == "pages" => {
                return ParamShape::Slice { elem: Arc::new(Tk::N("u8".into(), vec![], None, None)) }
            }
            _ => return ParamShape::Fixed { inner: pt.clone() },
        }
    }
    if ntype(&pt) == "appender" {
        let elem = targs(&pt).first().cloned().unwrap_or_else(|| Arc::new(Tk::Any));
        return ParamShape::Appender { elem };
    }
    if ntype(&pt) == "offsets" {
        return ParamShape::Offsets;
    }
    if param_by_ptr(&pt) {
        return ParamShape::Fixed { inner: pt.clone() };
    }
    ParamShape::Scalar(ty.clone())
}

#[derive(Clone)]
pub struct ResolvedParam {
    pub name: String,
    pub shape: ParamShape,
    /// Slice length, view elements, offsets blocks, appender capacity.
    pub len: u64,
    pub extents: Vec<u64>,
    pub init: Vec<u8>,
    pub scalar: Vec<u8>,
    pub elem_bytes: usize,
    pub float_elem: bool,
}

impl ResolvedParam {
    pub fn segment_bytes(&self) -> usize {
        match &self.shape {
            ParamShape::Scalar(_) => 0,
            _ => self.init.len(),
        }
    }
}

#[derive(Clone)]
pub struct KernelCase {
    pub params: Vec<ResolvedParam>,
    pub total: u64,
    pub grid_dims: Vec<u64>,
    pub block: (u64, u64, u64),
    pub group_arr: bool,
    pub group_size: u64,
}

fn unwrap_elem(t: &Ty) -> Ty {
    let mut cur = plain(t);
    loop {
        let n = ntype(&cur).to_string();
        if n == "atomic" {
            if let Some(i) = atomic_inner(&cur) {
                cur = plain(&i);
                continue;
            }
        }
        if matches!(n.as_str(), "secret" | "le" | "be" | "inverted" | "smooth" | "flat" | "exposed" | "register" | "flushed" | "cleared")
            && !targs(&cur).is_empty()
        {
            cur = plain(&targs(&cur)[0]);
            continue;
        }
        return cur;
    }
}

fn elem_is_float(elem: &Ty) -> bool {
    is_float(ntype(&unwrap_elem(elem)))
}

fn f16_bits(v: f32) -> u16 {
    // Exact for the quarter values generated here; the general rounding path is the
    // standard binary32 -> binary16 narrowing.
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

fn gen_elem(rng: &mut Rng, elem: &Ty) -> Vec<u8> {
    let t = unwrap_elem(elem);
    let n = ntype(&t).to_string();
    match n.as_str() {
        "bool" => vec![(rng.next() & 1) as u8],
        "unit" | "never" => vec![0],
        "f32" => {
            let k = rng.below(20001) as i32 - 10000;
            (k as f32 / 1000.0).to_bits().to_le_bytes().to_vec()
        }
        "f64" => {
            let k = rng.below(20001) as i64 - 10000;
            (k as f64 / 100.0).to_bits().to_le_bytes().to_vec()
        }
        "f16" => {
            let k = rng.below(33) as i32 - 16;
            f16_bits(k as f32 / 4.0).to_le_bytes().to_vec()
        }
        "bf16" => {
            let k = rng.below(33) as i32 - 16;
            (((k as f32 / 4.0).to_bits()) >> 16).to_le_bytes()[..2].to_vec()
        }
        _ if is_int(&n) || n == "usize" || n == "isize" || n == "int" => {
            let w = if n == "usize" || n == "isize" || n == "int" { 64 } else { width(&n) };
            let signed = n.starts_with('i') || n == "isize";
            let v: u128 = if signed {
                let r = 10000i128;
                let x = rng.below((2 * r + 1) as u64) as i128 - r;
                x as u128
            } else {
                match w {
                    0..=8 => rng.below(256) as u128,
                    9..=16 => rng.below(60000) as u128,
                    17..=32 => rng.below(200000) as u128,
                    _ => rng.below(10_000_000) as u128,
                }
            };
            let nbytes = (w.div_ceil(8)).max(1);
            v.to_le_bytes()[..nbytes].to_vec()
        }
        _ => {
            let sz = elem_size_of(&t);
            (0..sz).map(|_| rng.next() as u8).collect()
        }
    }
}

fn elem_size_of(t: &Ty) -> usize {
    // Size without a Prog in scope is resolved by callers that pass bytes; this is only
    // the aggregate fallback inside gen_elem, where 8 bytes of seeded data is enough
    // for a record the comparison only echoes.
    let _ = t;
    8
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum VarKind {
    Len,
    Ext(usize),
    Blocks,
}

#[derive(Clone, Default)]
struct Env {
    assign: HashMap<(usize, VarKind), i128>,
    locals: HashMap<String, i128>,
}

struct Solver<'a> {
    p: &'a Prog,
    shapes: Vec<ParamShape>,
    names: HashMap<String, usize>,
    eqs: Vec<(usize, VarKind, Ex)>,
    mods: HashMap<(usize, VarKind), i128>,
    lbs: HashMap<(usize, VarKind), i128>,
    ubs: HashMap<(usize, VarKind), i128>,
    bounds: Vec<(usize, usize, bool)>,
}

impl<'a> Solver<'a> {
    fn var_of(&self, e: &Ex) -> Option<(usize, VarKind)> {
        match &e.k {
            K::As(x, _) | K::Gen(x, _) | K::Try(x) => self.var_of(x),
            K::Fld(base, f) => {
                if let K::Id(name) = &base.k {
                    let idx = *self.names.get(&name.to_string())?;
                    return match &**f {
                        "len" => Some((idx, VarKind::Len)),
                        "blocks" => Some((idx, VarKind::Blocks)),
                        _ => None,
                    };
                }
                None
            }
            K::Idx(base, ix) => {
                if let K::Fld(recv, f) = &base.k {
                    if &**f == "extents" {
                        if let K::Id(name) = &recv.k {
                            let idx = *self.names.get(&name.to_string())?;
                            let mut seen = vec![];
                            let i = const_int(self.p, ix, &mut seen)?;
                            return if i >= 0 { Some((idx, VarKind::Ext(i as usize))) } else { None };
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn eval(&self, e: &Ex, env: &Env, depth: usize) -> Option<i128> {
        if depth > 40 {
            return None;
        }
        let mut seen = vec![];
        if let Some(v) = const_int(self.p, e, &mut seen) {
            return Some(v);
        }
        match &e.k {
            K::Id(name) => env.locals.get(name.as_ref()).copied(),
            K::As(x, _) | K::Gen(x, _) | K::Try(x) => self.eval(x, env, depth + 1),
            K::Un(op, x) => {
                let v = self.eval(x, env, depth + 1)?;
                match &**op {
                    "-" => Some(-v),
                    "!" => Some(if v == 0 { 1 } else { 0 }),
                    "~" => Some(!v),
                    _ => None,
                }
            }
            K::Bin(op, a, b) => {
                if matches!(&**op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
                    let (x, y) = (self.eval(a, env, depth + 1)?, self.eval(b, env, depth + 1)?);
                    let r = match &**op {
                        "==" => x == y,
                        "!=" => x != y,
                        "<" => x < y,
                        "<=" => x <= y,
                        ">" => x > y,
                        _ => x >= y,
                    };
                    return Some(if r { 1 } else { 0 });
                }
                if &**op == "&&" || &**op == "||" {
                    let (x, y) = (self.eval(a, env, depth + 1)?, self.eval(b, env, depth + 1)?);
                    let r = if &**op == "&&" { x != 0 && y != 0 } else { x != 0 || y != 0 };
                    return Some(if r { 1 } else { 0 });
                }
                let (x, y) = (self.eval(a, env, depth + 1)?, self.eval(b, env, depth + 1)?);
                match &**op {
                    "+" => Some(x + y),
                    "-" => Some(x - y),
                    "*" => Some(x.checked_mul(y)?),
                    "/" => x.checked_div(y),
                    "%" => x.checked_rem(y),
                    "<<" => x.checked_shl(y as u32),
                    ">>" => x.checked_shr(y as u32),
                    "&" => Some(x & y),
                    "|" => Some(x | y),
                    _ => None,
                }
            }
            K::Fld(_, _) | K::Idx(_, _) => {
                let var = self.var_of(e)?;
                env.assign.get(&var).copied()
            }
            K::Call(c) => {
                // `matrix.rows::[...]()`: a Gen over a field of the matrix module.
                {
                    let mut fexpr = &c.f;
                    while matches!(&fexpr.k, K::Gen(_, _)) {
                        fexpr = match &fexpr.k {
                            K::Gen(x, _) => x,
                            _ => break,
                        };
                    }
                    if let K::Fld(base, op) = &fexpr.k {
                        if matches!(&**op, "rows" | "columns" | "inner") {
                            if let K::Id(m) = &base.k {
                                if &**m == "matrix" {
                                    let v: i128 = std::env::var("SHAPE").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
                                    return Some(v);
                                }
                            }
                        }
                    }
                }
                if let Some(drv) = &c.drv {
                    if matches!(&**drv, "rows" | "columns" | "inner") {
                        let v: i128 = std::env::var("SHAPE").ok().and_then(|s| s.parse().ok()).unwrap_or(16);
                        return Some(v);
                    }
                    if &**drv == "select" {
                        return self.eval_select(c, env, depth);
                    }
                }
                if let K::Id(n) = &c.f.k {
                    if &**n == "select" {
                        return self.eval_select(c, env, depth);
                    }
                }
                let di = c.fun?;
                let decl = self.p.d(di);
                let sig = decl.sig.as_ref()?;
                let mut locals: HashMap<String, i128> = env.locals.clone();
                for ((pname, _), arg) in sig.0.iter().zip(c.a.iter()) {
                    let found = c
                        .a
                        .iter()
                        .find(|(n, _)| n.as_ref().map(|x| &**x) == Some(&**pname))
                        .or(Some(arg));
                    let (_, ae) = found?;
                    locals.insert(pname.to_string(), self.eval(ae, env, depth + 1)?);
                }
                let body = decl.body.as_ref()?;
                let mut lenv = env.clone();
                lenv.locals = locals;
                self.eval_block(body, &lenv, depth + 1)
            }
            _ => None,
        }
    }

    fn eval_select(&self, c: &Call, env: &Env, depth: usize) -> Option<i128> {
        if c.a.len() < 3 {
            return None;
        }
        let cond = self.eval(&c.a[0].1, env, depth + 1)?;
        if cond != 0 {
            self.eval(&c.a[1].1, env, depth + 1)
        } else {
            self.eval(&c.a[2].1, env, depth + 1)
        }
    }

    fn eval_block(&self, blk: &Blk, env: &Env, depth: usize) -> Option<i128> {
        let mut cur = env.clone();
        for s in blk.iter() {
            match &s.k {
                Sk::Let(Bd::V(name), _, Some(v), _) => {
                    let val = self.eval(v, &cur, depth + 1)?;
                    cur.locals.insert(name.to_string(), val);
                }
                Sk::Return(Some(v), _, _, _) => return self.eval(v, &cur, depth + 1),
                Sk::Block(inner) => {
                    if let Some(r) = self.eval_block(inner, &cur, depth + 1) {
                        return Some(r);
                    }
                }
                Sk::Loop(_) => return None,
                _ => {}
            }
        }
        None
    }

    fn flatten_and(&self, e: &Ex, out: &mut Vec<Ex>) {
        match &e.k {
            K::Bin(op, a, b) if &**op == "&&" => {
                self.flatten_and(a, out);
                self.flatten_and(b, out);
            }
            _ => out.push(e.clone()),
        }
    }

    fn collect(&mut self, clauses: &[(Str, Ex)]) {
        let mut parts: Vec<Ex> = vec![];
        for (k, c) in clauses {
            if &**k == "requires" {
                self.flatten_and(c, &mut parts);
            }
        }
        for part in &parts {
            match &part.k {
                K::Bin(op, a, b) if &**op == "==" => {
                    if let Some(var) = self.var_of(a) {
                        self.eqs.push((var.0, var.1, b.clone()));
                    }
                    if let Some(var) = self.var_of(b) {
                        self.eqs.push((var.0, var.1, a.clone()));
                    }
                    // var % C == 0 and C == var % C forms, read off either side.
                    for (x, y) in [(a, b), (b, a)] {
                        if let K::Bin(mop, inner, cexpr) = &x.k {
                            if &**mop == "%" {
                                if let Some(var) = self.var_of(inner) {
                                    let mut seen = vec![];
                                    if let Some(c) = const_int(self.p, cexpr, &mut seen).filter(|v| *v > 0) {
                                        let mut seen2 = vec![];
                                        if const_int(self.p, y, &mut seen2) == Some(0) {
                                            self.mods.insert(var, c);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                K::Bin(op, a, b) if matches!(&**op, ">" | ">=" | "<" | "<=") => {
                    let (var_e, other) = if matches!(&**op, ">" | ">=") { (a, b) } else { (b, a) };
                    if let Some(var) = self.var_of(var_e) {
                        let mut seen = vec![];
                        if let Some(c) = const_int(self.p, other, &mut seen) {
                            let lb = c + if &**op == ">" || &**op == "<" { 1 } else { 0 };
                            let e = self.lbs.entry(var).or_insert(i128::MIN);
                            *e = (*e).max(lb);
                        }
                    }
                    let (var_e2, other2) = if matches!(&**op, ">" | ">=") { (b, a) } else { (a, b) };
                    if let Some(var) = self.var_of(var_e2) {
                        let mut seen = vec![];
                        if let Some(c) = const_int(self.p, other2, &mut seen) {
                            let ub = c - if &**op == ">" || &**op == "<" { 1 } else { 0 };
                            let e = self.ubs.entry(var).or_insert(i128::MAX);
                            *e = (*e).min(ub);
                        }
                    }
                }
                K::Quant(forall, _, _, body) if *forall => {
                    if let K::Bin(op, lhs, rhs) = &body.k {
                        if matches!(&**op, "<" | "<=") {
                            if let (Some(ai), Some(bi)) = (self.indexed_param(lhs), self.len_param(rhs)) {
                                self.bounds.push((ai, bi, &**op == "<"));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn indexed_param(&self, e: &Ex) -> Option<usize> {
        match &e.k {
            K::As(x, _) => self.indexed_param(x),
            K::Idx(base, _) => {
                if let K::Id(name) = &base.k {
                    self.names.get(name.as_ref()).copied()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn len_param(&self, e: &Ex) -> Option<usize> {
        self.var_of(e).map(|(i, _)| i)
    }

    fn propagate(&self, env: &mut Env) -> bool {
        let mut changed = false;
        for _ in 0..64 {
            let mut any = false;
            for (pi, kind, rhs) in &self.eqs {
                let key = (*pi, *kind);
                if !env.assign.contains_key(&key) {
                    if let Some(v) = self.eval(rhs, env, 0) {
                        if v >= 0 {
                            env.assign.insert(key, v);
                            any = true;
                            changed = true;
                        }
                    }
                }
            }
            if !any {
                break;
            }
        }
        changed
    }

    fn adjust(&self, var: (usize, VarKind), mut base: i128) -> Option<i128> {
        if let Some(&lb) = self.lbs.get(&var) {
            base = base.max(lb);
        }
        if let Some(&m) = self.mods.get(&var) {
            if m > 0 && base % m != 0 {
                base = base / m * m + m;
            }
            if base == 0 {
                base = m;
            }
            if let Some(&lb) = self.lbs.get(&var) {
                if base < lb {
                    base = ((lb + m - 1) / m) * m;
                    if base == 0 {
                        base = m;
                    }
                }
            }
        }
        if base <= 0 {
            base = 1;
            if let Some(&m) = self.mods.get(&var) {
                if m > 0 {
                    base = m;
                }
            }
        }
        if let Some(&ub) = self.ubs.get(&var) {
            if base > ub {
                base = ub;
                if let Some(&m) = self.mods.get(&var) {
                    if m > 0 {
                        base = ub / m * m;
                        if base == 0 {
                            base = m;
                            if base > ub {
                                return None;
                            }
                        }
                    }
                }
            }
        }
        Some(base)
    }
}


const SLICE_BASES: [i128; 8] = [64, 63, 65, 37, 255, 257, 1000, 3];
const EXTENT_BASES: [i128; 5] = [13, 29, 7, 17, 11];

/// Seed index of the large gpu-tests case: the first grid slice is sized to
/// LARGE_TOTAL lanes (200000 groups of 32) instead of a SLICE_BASES entry.
pub const LARGE_SEED: usize = 9999;
const LARGE_TOTAL: i128 = 6_400_000;

fn collect_vars(e: &Ex, s: &Solver, out: &mut Vec<(usize, VarKind)>) {
    if let Some(v) = s.var_of(e) {
        if !out.contains(&v) {
            out.push(v);
        }
    }
    match &e.k {
        K::Bin(_, a, b) | K::Rng(_, a, b) => {
            collect_vars(a, s, out);
            collect_vars(b, s, out);
        }
        K::Un(_, a) | K::As(a, _) | K::Gen(a, _) | K::Try(a) => collect_vars(a, s, out),
        K::Fld(a, _) => collect_vars(a, s, out),
        K::Idx(a, b) => {
            collect_vars(a, s, out);
            collect_vars(b, s, out);
        }
        K::Arr(v) | K::Idxn(_, v) => {
            for x in v {
                collect_vars(x, s, out);
            }
        }
        K::Call(c) => {
            collect_vars(&c.f, s, out);
            if let Some(r) = &c.recv {
                collect_vars(r, s, out);
            }
            for (_, a) in &c.a {
                collect_vars(a, s, out);
            }
        }
        _ => {}
    }
}

/// Build one seeded case for a kernel instance (already monomorphized in `info`).
pub fn make_case(p: &Prog, info: &FnInfo, seed_idx: usize, seed: u64) -> Result<KernelCase, String> {
    let decl = p.d(info.decl);
    let mut rng = Rng::new(seed);
    let shapes: Vec<ParamShape> = info.params.iter().map(|(_, t)| classify(p, t)).collect();
    let names: HashMap<String, usize> = info.params.iter().enumerate().map(|(i, (n, _))| (n.clone(), i)).collect();
    let mut solver = Solver { p, shapes: shapes.clone(), names: names.clone(), eqs: vec![], mods: HashMap::new(), lbs: HashMap::new(), ubs: HashMap::new(), bounds: vec![] };
    solver.collect(&decl.cl);
    // The CPU way groups flattened lanes; a two-dimensional group is a rectangle of
    // lanes on the card, and the two coincide only when each view extent is a
    // multiple of the group shape in that dimension. Cases keep that where the
    // kernel's clauses allow the choice.
    {
        let (ds0, group0, _) = super::func::kernel_grid_parts(p, info.decl);
        let _ = ds0;
        if let Some(gexpr) = &group0 {
            if let K::Arr(items) = &gexpr.k {
                let mut vals: Vec<i128> = vec![];
                let mut ok = true;
                for it in items {
                    let mut seen = vec![];
                    match const_int(p, it, &mut seen) {
                        Some(v) if v > 0 => vals.push(v),
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    for (i, sh) in shapes.iter().enumerate() {
                        if let ParamShape::View { rank, .. } = sh {
                            let rank = *rank;
                            for d in 0..rank {
                                if let Some(&g) = vals.get(d) {
                                    if g > 1 {
                                        solver.mods.insert((i, VarKind::Ext(d)), g);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // Vars in declaration order.
    let mut all_vars: Vec<(usize, VarKind)> = vec![];
    for (i, sh) in shapes.iter().enumerate() {
        match sh {
            ParamShape::Slice { .. } => all_vars.push((i, VarKind::Len)),
            ParamShape::View { rank, .. } => {
                for k in 0..*rank {
                    all_vars.push((i, VarKind::Ext(k)));
                }
            }
            ParamShape::Offsets => all_vars.push((i, VarKind::Blocks)),
            _ => {}
        }
    }
    let mut env = Env::default();
    solver.propagate(&mut env);
    // Seed grid vars first, propagating between seeds, then the rest.
    let mut grid_vars: Vec<(usize, VarKind)> = vec![];
    let (ds_exprs, group_expr, _) = super::func::kernel_grid_parts(p, info.decl);
    for e in &ds_exprs {
        collect_vars(e, &solver, &mut grid_vars);
    }
    let mut order = 0usize;
    let seed_var = |solver: &Solver, env: &mut Env, var: (usize, VarKind), order: &mut usize| -> Result<(), String> {
        if env.assign.contains_key(&var) {
            return Ok(());
        }
        let is_extent = matches!(var.1, VarKind::Ext(_));
        let bases: &[i128] = if is_extent { &EXTENT_BASES } else { &SLICE_BASES };
        let base = if seed_idx == LARGE_SEED && *order == 0 && !is_extent {
            LARGE_TOTAL
        } else {
            bases[(seed_idx + *order) % bases.len()]
        };
        *order += 1;
        let v = solver.adjust(var, base).ok_or_else(|| "no length satisfies the bounds".to_string())?;
        env.assign.insert(var, v);
        Ok(())
    };
    for v in &grid_vars {
        seed_var(&solver, &mut env, *v, &mut order)?;
        solver.propagate(&mut env);
    }
    for v in &all_vars {
        seed_var(&solver, &mut env, *v, &mut order)?;
        solver.propagate(&mut env);
    }
    solver.propagate(&mut env);
    // Verify every equality the solver recorded.
    for (pi, kind, rhs) in &solver.eqs {
        let want = env.assign.get(&(*pi, *kind)).copied().ok_or_else(|| "length not determined by requires".to_string())?;
        let got = solver.eval(rhs, &env, 0).ok_or_else(|| "requires expression not evaluable".to_string())?;
        if want != got {
            return Err(format!("length constraint mismatch: got {want}, requires {got}"));
        }
    }
    for v in &all_vars {
        if !env.assign.contains_key(v) {
            return Err("length not determined".to_string());
        }
    }
    // Grid dims and block dims.
    let mut grid_dims: Vec<u64> = vec![];
    for (di, e) in ds_exprs.iter().enumerate() {
        let v = solver.eval(e, &env, 0).ok_or_else(|| format!("grid extent {di} not evaluable"))?;
        if v < 0 {
            return Err("grid extent negative".to_string());
        }
        grid_dims.push(v as u64);
    }
    let total: u64 = grid_dims.iter().try_fold(1u64, |a, b| a.checked_mul(*b)).ok_or("grid total overflow")?;
    let cap: u64 = if seed_idx == LARGE_SEED { 64_000_000 } else { 2_000_000 };
    if total > cap {
        return Err(format!("grid total {total} out of range for a test case"));
    }
    let group_arr = matches!(group_expr.as_ref().map(|e| &e.k), Some(K::Arr(_)));
    let block: (u64, u64, u64) = match group_expr.as_ref().map(|e| &e.k) {
        Some(K::Arr(items)) => {
            let mut vals = vec![];
            for it in items {
                let mut seen = vec![];
                vals.push(const_int(p, it, &mut seen).ok_or("group shape not constant")? as u64);
            }
            match vals.len() {
                2 => (vals[1], vals[0], 1),
                3 => (vals[2], vals[1], vals[0]),
                _ => (vals.first().copied().unwrap_or(32), 1, 1),
            }
        }
        Some(_) => {
            let mut seen = vec![];
            let g = group_expr.as_ref().and_then(|e| const_int(p, e, &mut seen)).unwrap_or(32);
            (g.max(1) as u64, 1, 1)
        }
        None => (32, 1, 1),
    };
    let group_size = block.0 * block.1 * block.2;
    if group_size == 0 || group_size > 1024 {
        return Err(format!("group size {group_size} out of range"));
    }
    // Lengths per parameter.
    let get = |i: usize, k: VarKind| -> u64 { env.assign.get(&(i, k)).copied().unwrap_or(0) as u64 };
    let mut params: Vec<ResolvedParam> = vec![];
    for (i, (name, ty)) in info.params.iter().enumerate() {
        let shape = &shapes[i];
        let (len, extents, elem_bytes, float_elem) = match shape {
            ParamShape::Slice { elem } => {
                let eb = elem_storage_size(p, elem);
                (get(i, VarKind::Len), vec![], eb, elem_is_float(elem))
            }
            ParamShape::View { elem, rank } => {
                let ex: Vec<u64> = (0..*rank).map(|k| get(i, VarKind::Ext(k))).collect();
                let tot: u64 = ex.iter().product();
                (tot, ex, elem_storage_size(p, elem), elem_is_float(elem))
            }
            ParamShape::Offsets => (get(i, VarKind::Blocks), vec![], 4, false),
            ParamShape::Appender { elem } => (total.max(1), vec![], elem_storage_size(p, elem), elem_is_float(elem)),
            ParamShape::Fixed { inner } => {
                let sz = size_align(p, &plain(inner), 0).map(|x| x.0 as usize).unwrap_or(8);
                (0, vec![], sz, false)
            }
            ParamShape::Scalar(_) => {
                let sz = size_align(p, &plain(ty), 0).map(|x| x.0 as usize).unwrap_or(8);
                (0, vec![], sz, elem_is_float(ty))
            }
        };
        if len.saturating_mul(elem_bytes.max(1) as u64) > 64_000_000 {
            return Err(format!("parameter {name} too large for a test case"));
        }
        params.push(ResolvedParam {
            name: name.clone(),
            shape: shape.clone(),
            len,
            extents,
            init: vec![],
            scalar: vec![],
            elem_bytes,
            float_elem,
        });
    }
    // Contents, phase one: slices, views, fixed, scalars, appenders (zeros).
    for i in 0..params.len() {
        let (shape, len, eb) = (params[i].shape.clone(), params[i].len, params[i].elem_bytes);
        match &shape {
            ParamShape::Slice { elem } => {
                params[i].init = gen_slice(&mut rng, elem, len, eb, &solver, i, &params);
            }
            ParamShape::View { elem, .. } => {
                let mut v = Vec::with_capacity((len as usize) * eb);
                for _ in 0..len {
                    v.extend(gen_elem_sized(&mut rng, elem, eb));
                }
                params[i].init = v;
            }
            ParamShape::Fixed { inner } => {
                params[i].init = gen_fixed(&mut rng, p, inner);
            }
            ParamShape::Appender { .. } => {
                params[i].init = vec![0u8; (len as usize) * eb];
            }
            ParamShape::Scalar(ty) => {
                // The instance types have their ranges stripped by substitution;
                // the declaration signature still carries them (`u32 in 0 ..< 32`).
                let prog_bind: crate::vc::prog::Bind = info.bind.iter().map(|(k, v)| (Arc::<str>::from(k.as_str()), v.clone())).collect();
                let decl_ty = decl
                    .sig
                    .as_ref()
                    .and_then(|s| s.0.iter().find(|(n, _)| &**n == &params[i].name).map(|(_, t)| p.subst(t, &prog_bind)))
                    .unwrap_or_else(|| ty.clone());
                params[i].scalar = gen_scalar(&mut rng, p, &decl_ty, &solver, &env);
            }
            ParamShape::Offsets => {}
        }
    }
    // Phase two: offsets contents (needs the keys and the shift).
    for i in 0..params.len() {
        if matches!(params[i].shape, ParamShape::Offsets) {
            params[i].init = gen_offsets(p, &params, i, group_size, &mut rng);
        }
    }
    Ok(KernelCase { params, total, grid_dims, block, group_arr, group_size })
}

fn elem_storage_size(p: &Prog, elem: &Ty) -> usize {
    // Storage size of one element as emitted (atomic[T] is a {T} cell of T's size).
    let t = unwrap_elem(elem);
    size_align(p, &t, 0).map(|x| x.0 as usize).unwrap_or(4).max(1)
}

fn gen_elem_sized(rng: &mut Rng, elem: &Ty, want: usize) -> Vec<u8> {
    let mut v = gen_elem(rng, elem);
    v.resize(want, 0);
    v.truncate(want);
    v
}

fn gen_slice(rng: &mut Rng, elem: &Ty, len: u64, eb: usize, solver: &Solver, idx: usize, params: &[ResolvedParam]) -> Vec<u8> {
    let mut out = Vec::with_capacity((len as usize) * eb);
    // Forall bounds stated by the kernel on this parameter.
    let bound = solver.bounds.iter().find(|(a, _, _)| *a == idx).cloned();
    if let Some((_, bi, strict)) = bound {
        let blen = params[bi].len;
        let t = unwrap_elem(elem);
        let n = ntype(&t).to_string();
        if strict {
            for _ in 0..len {
                let v = if blen == 0 { 0u64 } else { rng.below(blen) };
                let mut b = v.to_le_bytes().to_vec();
                b.resize(eb, 0);
                out.extend_from_slice(&b[..eb]);
            }
            return out;
        }
        if is_int(&n) || n == "usize" || n == "u32" || n == "u64" {
            let step_max = if len == 0 { 0 } else { ((2 * blen) / (len + 1)).max(1) };
            let mut cur: u64 = 0;
            for i in 0..len {
                if i > 0 {
                    cur += rng.below(step_max + 1);
                }
                let v = cur.min(blen);
                let mut b = v.to_le_bytes().to_vec();
                b.resize(eb, 0);
                out.extend_from_slice(&b[..eb]);
            }
            return out;
        }
    }
    for _ in 0..len {
        out.extend(gen_elem_sized(rng, elem, eb));
    }
    out
}

fn gen_fixed(rng: &mut Rng, p: &Prog, inner: &Ty) -> Vec<u8> {
    let t = plain(inner);
    if let Tk::A(n, elem) = &*t {
        if let Some(cnt) = array_len(p, n) {
            let eb = elem_storage_size(p, elem);
            let mut v = Vec::with_capacity((cnt as usize) * eb);
            for _ in 0..cnt {
                v.extend(gen_elem_sized(rng, elem, eb));
            }
            return v;
        }
    }
    let sz = size_align(p, &t, 0).map(|x| x.0 as usize).unwrap_or(8);
    (0..sz).map(|_| rng.next() as u8).collect()
}

fn gen_scalar(rng: &mut Rng, p: &Prog, ty: &Ty, solver: &Solver, env: &Env) -> Vec<u8> {
    let pt = plain(ty);
    let sz = size_align(p, &pt, 0).map(|x| x.0 as usize).unwrap_or(8).max(1);
    // A stated range (`u32 in 0 ..< 32`) is owed to the kernel.
    if let Tk::N(_, _, _, Some(rt)) = &**ty {
        let mut seen = vec![];
        let lo = const_int(p, &rt.lo, &mut seen).or_else(|| solver.eval(&rt.lo, env, 0));
        let hi = const_int(p, &rt.hi, &mut seen).or_else(|| solver.eval(&rt.hi, env, 0));
        if let (Some(lo), Some(hi)) = (lo, hi) {
            let span = if rt.op.contains('=') { hi - lo + 1 } else { hi - lo };
            let v = if span > 0 { lo + (rng.next() % span as u64) as i128 } else { lo };
            let mut b = (v as u128).to_le_bytes().to_vec();
            b.resize(sz, 0);
            return b;
        }
    }
    let mut v = gen_elem_sized(rng, &pt, sz);
    v.resize(sz, 0);
    v
}

fn gen_offsets(p: &Prog, params: &[ResolvedParam], idx: usize, group_size: u64, rng: &mut Rng) -> Vec<u8> {
    let blocks = params[idx].len;
    // The radix shape: digit counts of a u32 slice, scanned, for a shift another
    // scalar parameter carries. Anything else gets a bounded sorted scan.
    let keys_i = params.iter().position(|rp| {
        matches!(&rp.shape, ParamShape::Slice { elem } if ntype(&plain(elem)) == "u32")
    });
    let shift_i = params.iter().position(|rp| matches!(rp.shape, ParamShape::Scalar(_)));
    if let (Some(ki), Some(si)) = (keys_i, shift_i) {
        let group = group_size.max(1);
        let key_len = params[ki].len;
        let groups = if group > 0 { key_len / group } else { 0 };
        let digits: u64 = if groups > 0 && blocks % groups == 0 {
            blocks / groups
        } else {
            p.decls_all()
                .iter()
                .find(|d| &*d.name == "DIGITS" && &*d.kind == "const")
                .and_then(|d| d.val.as_ref())
                .and_then(|v| {
                    let mut seen = vec![];
                    const_int(p, v, &mut seen)
                })
                .and_then(|v| u64::try_from(v).ok())
                .unwrap_or(16)
        };
        if digits > 0 && groups > 0 && blocks == digits * groups {
            let shift = u32::from_le_bytes(params[si].scalar[..4.min(params[si].scalar.len())].try_into().unwrap_or([0; 4]));
            let keys: Vec<u32> = params[ki]
                .init
                .chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .collect();
            let mut counts = vec![0u64; blocks as usize];
            for (gi, chunk) in keys.chunks(group as usize).enumerate() {
                if gi as u64 >= groups {
                    break;
                }
                for k in chunk {
                    let d = ((k >> (shift % 32)) % (digits as u32)) as usize;
                    counts[d * (groups as usize) + gi] += 1;
                }
            }
            let mut out = Vec::with_capacity(blocks as usize * 4);
            let mut run: u64 = 0;
            for c in counts {
                out.extend((run as u32).to_le_bytes());
                run += c;
            }
            return out;
        }
    }
    let bound = params.iter().map(|rp| rp.len).max().unwrap_or(0);
    let mut out = Vec::with_capacity(blocks as usize * 4);
    let mut cur: u64 = 0;
    let step_max = if blocks == 0 { 0 } else { ((2 * bound) / (blocks + 1)).max(1) };
    for i in 0..blocks {
        if i > 0 {
            cur += rng.below(step_max + 1);
        }
        out.extend((cur.min(bound) as u32).to_le_bytes());
    }
    out
}

/// The scalar argument text for the CPU harness: the seeded bytes as an LLVM operand.
pub fn scalar_arg_text(ty: &Ty, bytes: &[u8], lt: &str) -> String {
    let n = ntype(&plain(ty)).to_string();
    match lt {
        "float" => {
            let bits = u32::from_le_bytes(bytes[..4.min(bytes.len())].try_into().unwrap_or([0; 4]));
            format!("bitcast (i32 {} to float)", bits as i32)
        }
        "double" => {
            let bits = u64::from_le_bytes(bytes[..8.min(bytes.len())].try_into().unwrap_or([0; 8]));
            format!("bitcast (i64 {} to double)", bits as i64)
        }
        "half" => {
            let bits = u16::from_le_bytes(bytes[..2.min(bytes.len())].try_into().unwrap_or([0; 2]));
            format!("bitcast (i16 {} to half)", bits as i16)
        }
        "bfloat" => {
            let bits = u16::from_le_bytes(bytes[..2.min(bytes.len())].try_into().unwrap_or([0; 2]));
            format!("bitcast (i16 {} to bfloat)", bits as i16)
        }
        "i1" => {
            if bytes.first().copied().unwrap_or(0) != 0 { "true".into() } else { "false".into() }
        }
        _ => {
            let signed = n.starts_with('i') || n == "isize";
            let w = lt.trim_start_matches('i').parse::<usize>().unwrap_or(64);
            let mut buf = [0u8; 16];
            buf[..bytes.len().min(16)].copy_from_slice(&bytes[..bytes.len().min(16)]);
            if signed {
                let v = i128::from_le_bytes(buf);
                // Truncate to the width's range for a literal the verifier accepts.
                let masked = if w >= 128 { v } else { ((v as u128) & ((1u128 << w) - 1)) as i128 };
                let sv = if w < 128 && masked >= (1i128 << (w - 1)) { masked - (1i128 << w) } else { masked };
                sv.to_string()
            } else {
                let v = u128::from_le_bytes(buf);
                let masked = if w >= 128 { v } else { v & ((1u128 << w) - 1) };
                masked.to_string()
            }
        }
    }
}
