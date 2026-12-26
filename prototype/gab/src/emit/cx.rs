//! The compiler state: monomorphized functions, named types, and one function being emitted.
use std::sync::Arc;
use super::types::Bind;
use super::types::*;
use crate::base::name::Name;
use crate::sem::Sem;
use crate::vc::prog::*;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq)]
pub enum Target {
    X86,
    Ptx,
}

/// The order lanes are started in on the CPU way. A result that changes with it is a
/// finding: correct kernels give the same bytes in every order.
#[derive(Clone)]
pub enum LaneOrder {
    Forward,
    Backward,
    /// A permutation of `0..total` lanes, laid out group by group.
    Perm(Vec<i64>),
}

#[derive(Clone)]
pub struct Opts {
    pub check: bool,
    pub unchecked: bool,
    pub target: Target,
    pub optimize: bool,
    pub dump_buffers: bool,
    pub lane_order: LaneOrder,
    /// Run only this kernel instance on the CPU way, with these seeded parameters.
    pub case_kernel: Option<String>,
    pub case_params: Option<Vec<super::case::ResolvedParam>>,
}

pub type R<T> = Result<T, String>;
pub fn notr(form: &str, line: i64) -> String {
    format!("not translated: {form} at {line}")
}

#[derive(Clone)]
pub struct FnInfo {
    pub decl: usize,
    pub bind: Bind,
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub result: Ty,
    pub error: Option<Ty>,
    pub body: Option<String>,
    pub kernel: bool,
    pub env_ty: Option<Ty>,
    /// Bytes of stack this instance's frame takes, measured at emission (its allocas).
    pub frame_bytes: u64,
}

pub struct Cx {
    pub p: Prog,
    pub sem: Sem,
    pub opts: Opts,
    pub fns: Vec<FnInfo>,
    pub fn_index: HashMap<String, usize>,
    pub typedefs: Vec<String>,
    pub typedef_seen: HashMap<String, String>,
    pub helpers: Vec<String>,
    pub helper_seen: std::collections::HashSet<String>,
    pub globals: Vec<String>,
    pub global_seen: std::collections::HashSet<String>,
    pub strings: Vec<(String, String)>,
    pub binaries: Vec<(String, Vec<u8>)>,
    pub statics_used: Vec<usize>,
    pub errors: Vec<String>,
    pub notes: Vec<String>,
    pub vtables: Vec<String>,
    pub vtable_seen: std::collections::HashSet<String>,
    pub group_mems: Vec<(String, i64)>,
    pub group_bufs: Vec<(String, i64)>,
    /// Simulated device cell arrays (`@gab_dev_<decl>`), reset before every test.
    pub devices: Vec<String>,
    pub syscalls: HashMap<String, (i64, Vec<String>)>,
    pub platform_values: HashMap<String, i128>,
    pub trampolines: Vec<String>,
    /// Direct call edges by declaration, recorded at emission, for stack accounting.
    pub edges: std::collections::HashMap<usize, std::collections::BTreeSet<usize>>,
    /// Matrix tile shapes (rows, columns, deep) met at emission, for the
    /// launch comments at the head of the PTX: a host launcher cannot
    /// read a tile size out of the module text.
    pub tile_shapes: Vec<(u64, u64, u64)>,
    /// PTX grid-chain globals a host launcher must reset before a launch:
    /// (global name, byte size, initial bytes). The turn counters start at an
    /// aligned multiple of the group count, so a launch that follows another
    /// with a different group count resets them (see emit::gpu).
    pub chain_sites: Vec<(String, usize, Vec<u8>)>,
    /// Kernel instances whose body calls `grid.barrier` on PTX: the host must
    /// refuse a grid larger than the groups the card holds at once.
    pub grid_barrier_fns: std::collections::HashSet<String>,
}

impl Cx {
    pub fn new(p: Prog, sem: Sem, opts: Opts) -> Cx {
        Cx {
            p,
            sem,
            opts,
            fns: vec![],
            fn_index: HashMap::new(),
            typedefs: vec![],
            typedef_seen: HashMap::new(),
            helpers: vec![],
            helper_seen: Default::default(),
            globals: vec![],
            global_seen: Default::default(),
            strings: vec![],
            binaries: vec![],
            statics_used: vec![],
            errors: vec![],
            notes: vec![],
            vtables: vec![],
            vtable_seen: Default::default(),
            group_mems: vec![],
            group_bufs: vec![],
            devices: vec![],
            syscalls: HashMap::new(),
            platform_values: HashMap::new(),
            trampolines: vec![],
            edges: HashMap::new(),
            tile_shapes: vec![],
            chain_sites: vec![],
            grid_barrier_fns: Default::default(),
        }
    }

    pub fn is_ptx(&self) -> bool {
        self.opts.target == Target::Ptx
    }

    pub fn subst(&self, t: &Ty, b: &Bind) -> Ty {
        subst(&self.p, t, b)
    }

    /// The text of a trap message global for a check at a place.
    pub fn trap(&mut self, file: &str, line: i64, what: &str) -> String {
        let msg = format!("{file}:{line}: {what}\n");
        let name = format!("@.gab.msg{}", self.strings.len());
        self.strings.push((name.clone(), msg));
        name
    }

    pub fn string_global(&mut self, bytes: &[u8]) -> String {
        let name = format!("@.gab.str{}", self.strings.len());
        self.strings.push((name.clone(), String::from_utf8_lossy(bytes).into_owned()));
        name
    }

    /// A byte-exact constant for seeded case contents (strings go through lossy UTF-8).
    pub fn binary_global(&mut self, bytes: &[u8]) -> String {
        let name = format!("@.gab.bin{}", self.binaries.len());
        self.binaries.push((name.clone(), bytes.to_vec()));
        name
    }

    /// Register (or fetch) a monomorphized function; its body is emitted by the worklist.
    pub fn instance(&mut self, decl: usize, bind: &Bind) -> usize {
        let d = self.p.d(decl);
        let Some(sig) = &d.sig else {
            // A function type stands as a named type whose signature is on a synthetic declaration.
            self.errors.push(format!("not translated: signature of {} at {}", d.name, d.line));
            return usize::MAX;
        };
        let mut full: Bind = Bind::new();
        for (g, _) in &d.gens {
            if let Some(v) = bind.get(&**g) {
                full.insert(g.to_string(), v.clone());
            }
        }
        // `Self` and stray names the call bound travel with the instance.
        for (k, v) in bind {
            full.entry(k.clone()).or_insert_with(|| v.clone());
        }
        // Generic variables the signature mentions key the instance even when
        // the declaration does not spell them (implicit generics): two
        // substitutions of such a variable are two different functions.
        fn var_names(t: &Ty, out: &mut Vec<String>) {
            match &*plain(t) {
                Tk::G(g) | Tk::C(g) => {
                    let n = g.to_string();
                    if !out.contains(&n) {
                        out.push(n);
                    }
                }
                Tk::N(_, a, ..) => {
                    for x in a {
                        var_names(x, out);
                    }
                }
                Tk::R(_, x) | Tk::S(x) | Tk::D(x) | Tk::A(_, x) => var_names(x, out),
                Tk::Tup(v) => {
                    for x in v {
                        var_names(&x.1, out);
                    }
                }
                _ => {}
            }
        }
        let mut sig_vars: Vec<String> = Vec::new();
        for (_, t) in &sig.0 {
            var_names(t, &mut sig_vars);
        }
        var_names(&sig.1, &mut sig_vars);
        if let Some(e) = &sig.2 {
            var_names(e, &mut sig_vars);
        }
        let mut key_parts: Vec<String> = full
            .iter()
            .filter(|(k, _)| d.gens.iter().any(|(g, _)| &**g == *k) || &**k == "Self" || sig_vars.iter().any(|v| v == &**k))
            .map(|(k, v)| format!("{k}={}", show(v)))
            .collect();
        key_parts.sort(); // a map's order must not mint a second instance of one function
        let key = format!("{decl}:{}", key_parts.join(","));
        let name = format!("gab_f{decl}_{}", mangle(&key));
        if let Some(i) = self.fn_index.get(&key) {
            return *i;
        }
        let params: Vec<(String, Ty)> =
            sig.0.iter().map(|(n, t)| (n.to_string(), self.subst(t, &full))).collect();
        let result = self.subst(&sig.1, &full);
        let error = sig.2.as_ref().map(|t| self.subst(t, &full)).filter(|t| ntype(&plain(t)) != "unit");
        let kernel = d.on.as_ref().is_some_and(|on| matches!(&on.k, K::Call(c) if matches!(&c.f.k, K::Id(n) if &**n == "grid")));
        let idx = self.fns.len();
        self.fns.push(FnInfo {
            decl,
            bind: full,
            name: name.clone(),
            params,
            result,
            error,
            body: None,
            kernel,
            env_ty: None,
            frame_bytes: 0,
        });
        self.fn_index.insert(key, idx);
        idx
    }

    pub fn instance_env(&mut self, decl: usize, bind: &Bind, env_ty: &Ty) -> usize {
        let base = self.instance(decl, bind);
        if base == usize::MAX {
            return base;
        }
        let key = format!("env:{}", show(&plain(env_ty)));
        let name = format!("{}_env{}", self.fns[base].name, mangle(&key));
        if let Some(i) = self.fn_index.get(&format!("{key}:{name}")) {
            return *i;
        }
        let mut info = self.fns[base].clone();
        info.name = name.clone();
        // An env instance takes the literal's explicit parameters only; the
        // captures ride the trailing env pointer, so every fn value callable
        // through a {ptr, ptr} pair has one shape (explicit params + env),
        // whatever it captures.
        let ncap = match &*plain(env_ty) {
            Tk::Tup(v) => v.len(),
            _ => 0,
        };
        info.params.truncate(info.params.len().saturating_sub(ncap));
        info.env_ty = Some(env_ty.clone());
        info.body = None; // the clone must not carry the base body under the env name
        let idx = self.fns.len();
        self.fns.push(info);
        self.fn_index.insert(format!("{key}:{}", name), idx);
        idx
    }

    pub fn finish(&mut self) {
        let mut i = 0;
        while i < self.fns.len() {
            if self.fns[i].body.is_none() {
                let info = self.fns[i].clone();
                match super::func::emit_fn(self, &info) {
                    Ok((body, fb)) => {
                        self.fns[i].frame_bytes = fb;
                        self.fns[i].body = Some(body);
                    }
                    Err(e) => {
                        self.errors.push(e);
                        self.fns[i].body = Some(format!("; not translated\ndefine void @{}() {{\n ret void\n}}", info.name));
                    }
                }
            }
            i += 1;
        }
    }
}

/// One emitted function.
pub struct FnCtx<'a> {
    pub cx: &'a mut Cx,
    pub info: FnInfo,
    pub bind: Bind,
    pub lines: Vec<String>,
    pub n: usize,
    pub bb: usize,
    pub scopes: Vec<HashMap<String, Binding>>,
    /// Lets whose wide value is not built until a use asks for its place:
    /// built straight into the destination of a move (a record field, a
    /// result), or into their own slot at the first other use. Parallel
    /// to `scopes`.
    pub pending: Vec<HashMap<String, Ex>>,
    /// Destinations a call result is built into, by the call expression.
    pub dests: Vec<(usize, String)>,
    /// Names whose wide let stands pending (`pending_lets` in func.rs).
    pub pending_ok: std::collections::HashSet<String>,
    pub defers: Vec<Defer>,
    pub depth: usize,
    pub loops: Vec<LoopCtx>,
    pub ret_out: String,
    pub err_out: Option<String>,
    pub failed_slot: Option<String>,
    /// Result LLVM type when this function returns `{ result, i1 }` in
    /// registers (see `func.rs` head comment); then `ret_out`/`failed_slot`
    /// are local slots, not parameters.
    pub reg_ret: Option<String>,
    pub result_ty: Ty,
    pub error_ty: Option<Ty>,
    pub entry_bb: String,
    /// Allocas hoisted into the entry block (an alloca inside a loop body would
    /// take fresh stack on every pass and overflow it).
    pub entry_allocas: Vec<String>,
    pub cur_bb: String,
    pub dead: bool,
    /// A saved place for each `old(e)` of a clause, by the clause text.
    pub olds: HashMap<String, (Ty, String)>,
    /// Kernel lane/group values materialized inside this function.
    pub lane_place: Option<String>,
    pub group_place: Option<String>,
    pub grid_place: Option<String>,
    pub subgroup_place: Option<String>,
    /// The kernel's total lane count, evaluated where the lane numbers were made.
    pub grid_total: Option<String>,
    /// Errors of nested failing expressions, by a slot per error type rendering.
    pub err_slots: HashMap<String, (Ty, String)>,
    pub captures: Vec<(String, Ty, String)>,
    /// Field places of an unrolled `fields::[S]()` loop, by the Field slot: the field index.
    pub field_index: HashMap<String, usize>,
    /// The recursion measure slot of this function (`decreases`) and the caller's
    /// measure saved at entry, to restore on every exit.
    pub measure_slot: Option<String>,
    pub measure_prev: Option<String>,
    /// Evaluating a clause: integers have no width there (SYNTAX 7.2), so clause
    /// arithmetic is mathematical and emits no traps of its own.
    pub in_clause: bool,    /// Index in `lines` of the entry block's terminator, once it stands; allocas hoist before it.
    pub entry_end: usize,
    /// Total bytes of stack slots this function allocates.
    pub frame_bytes: u64,
}

#[derive(Clone)]
pub struct Binding {
    pub ty: Ty,
    pub place: String,
}

#[derive(Clone)]
pub struct Defer {
    pub block: Option<Blk>,
    pub on_error: bool,
    pub depth: usize,
    /// Unlock this locked place instead of a block.
    pub unlock: Option<(String, Ty)>,
    /// For a `defer else`: the values its body names from outside itself
    /// (the borrow pass's `defer_roots`, the one source for both passes),
    /// and beside each a byte slot the emitter sets when that value is
    /// handed on while this defer stands. At a failing exit the body runs
    /// only on ways where none of them was handed on: where all were, it
    /// does not run; where only some were the checker has refused the
    /// program, and the body does not run either.
    pub roots: Vec<Name>,
    pub flags: Vec<String>,
}

pub struct LoopCtx {
    pub label: Option<String>,
    pub break_bb: String,
    pub continue_bb: String,
    pub depth: usize,
}

#[derive(Clone)]
pub struct Val {
    pub ty: Ty,
    /// An LLVM register, or for an aggregate a pointer to its storage.
    pub v: String,
    pub fail: Option<(Ty, String)>,
    /// A byte place holding 1 when this value failed.
    pub fail_flag: Option<String>,
    /// An i1 condition that is true exactly when a checked operation failed.
    pub fail_cond: Option<String>,
}

impl Val {
    pub fn new(ty: Ty, v: String) -> Val {
        Val { ty, v, fail: None, fail_flag: None, fail_cond: None }
    }
    pub fn with_fail(mut self, t: Ty, e: String) -> Val {
        self.fail = Some((t, e));
        self
    }
}

pub struct DeclView {
    pub kind: String,
    pub name: String,
    pub line: i64,
    pub cl: Vec<(String, Ex)>,
    pub body: Option<Blk>,
    pub fields: Vec<(String, Ty)>,
    pub cases: Vec<(String, Vec<(String, Ty)>)>,
}

impl Decl {
    pub fn clone_decl(&self) -> DeclView {
        DeclView {
            kind: self.kind.to_string(),
            name: self.name.to_string(),
            line: self.line,
            cl: self.cl.iter().map(|(k, v)| (k.to_string(), v.clone())).collect(),
            body: self.body.clone(),
            fields: self.fields.iter().map(|(n, t)| (n.to_string(), t.clone())).collect(),
            cases: self
                .cases
                .iter()
                .map(|(n, fs)| (n.to_string(), fs.iter().map(|(a, b)| (a.to_string(), b.clone())).collect()))
                .collect(),
        }
    }
}

impl<'a> FnCtx<'a> {
    pub fn new_ctx(cx: &'a mut Cx, info: FnInfo) -> FnCtx<'a> {
        FnCtx {
            cx,
            bind: info.bind.clone(),
            result_ty: info.result.clone(),
            error_ty: info.error.clone(),
            info,
            lines: vec![],
            n: 0,
            bb: 0,
            scopes: vec![HashMap::new()],
        pending: vec![HashMap::new()],
        dests: vec![],
        pending_ok: std::collections::HashSet::new(),
            defers: vec![],
            depth: 0,
            loops: vec![],
            ret_out: "%out.result".into(),
            err_out: None,
            failed_slot: Some("%out.failed".into()),
            reg_ret: None,
            entry_bb: "entry".into(),
            entry_allocas: vec![],
            measure_slot: None,
            measure_prev: None,
            in_clause: false,
            cur_bb: "entry".into(),
            dead: false,
            olds: HashMap::new(),
            lane_place: None,
            group_place: None,
            grid_place: None,
            subgroup_place: None,
            grid_total: None,
            err_slots: HashMap::new(),
            entry_end: 0,
            frame_bytes: 0,
            captures: vec![],
            field_index: HashMap::new(),
        }
    }
}

pub fn ty_of(t: &Option<Ty>) -> Ty {
    t.clone().unwrap_or_else(|| Arc::new(Tk::Any))
}

impl<'a> FnCtx<'a> {
    /// Stand the hoisted allocas at the head of the entry block. Every place
    /// that assembles a function from `lines` must call this before joining.
    pub fn finish(&mut self) {
        if !self.entry_allocas.is_empty() {
            // After the entry label when there is one (a whole function), else at the head.
            let at = self.lines.iter().position(|l| l.trim() == "entry:").map_or(0, |p| p + 1);
            let allocas = std::mem::take(&mut self.entry_allocas);
            for (i, a) in allocas.iter().enumerate() {
                let a = a.trim_start().to_string();
                self.lines.insert(at + i, a);
            }
        }
    }
    pub fn fresh(&mut self) -> String {
        self.n += 1;
        format!("%v{}", self.n)
    }
    pub fn emit(&mut self, s: String) {
        if !self.dead {
            self.lines.push(s.clone());
            if self.cx.opts.check {
                self.shadow_after(&s);
            }
        }
    }
    /// Raw memory writes reach the IR as text (`llvm.memcpy`, `llvm.memset`,
    /// a scalar `store`) from many places; mark their shadow here, at the one
    /// place every emitted line passes. A stack or static destination misses
    /// the heap range in the runtime and the call returns at once.
    fn shadow_after(&mut self, line: &str) {
        let mark = |dst: &str, len: &str, lines: &mut Vec<String>| {
            lines.push(format!("call void @gab_shadow_write(ptr {dst}, i64 {len})"));
        };
        if line.contains("@llvm.memcpy") || line.contains("@llvm.memmove") || line.contains("@llvm.memset") {
            let Some(dst_at) = line.find("ptr ") else { return };
            let rest = &line[dst_at + 4..];
            let Some(dst_end) = rest.find(',') else { return };
            let dst = &rest[..dst_end];
            let Some(len_at) = line.find(", i64 ") else { return };
            let lenrest = &line[len_at + 6..];
            let len_end = lenrest.find(',').unwrap_or(lenrest.len());
            let len = &lenrest[..len_end];
            mark(dst, len, &mut self.lines);
            return;
        }
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("store ") {
            // The stored type may be a whole struct (`store %gab.slice ...`);
            // its size comes from the LLVM type text and the typedefs.
            let (ty, ty_end) = if rest.starts_with('{') || rest.starts_with('[') {
                // Balanced brackets: the type ends where they balance.
                let mut depth = 0i32;
                let mut end = rest.len();
                for (i, c) in rest.char_indices() {
                    match c {
                        '{' | '[' => depth += 1,
                        '}' | ']' => {
                            depth -= 1;
                            if depth == 0 {
                                end = i + 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                (&rest[..end], end)
            } else {
                let ty = rest.split(' ').next().unwrap_or("");
                (ty, ty.len())
            };
            let Some(sz) = self.llty_text_size(ty, 0) else { return };
            let Some(pat) = rest[ty_end..].find(", ptr ").map(|p| p + ty_end) else { return };
            // The place ends before `, align n`, `, !nontemporal ..` and the like.
            let place = rest[pat + 6..].split(',').next().unwrap_or("").trim();
            mark(place, &sz.to_string(), &mut self.lines);
        }
    }
    /// The byte size of an LLVM type as written (`i64`, `{ ptr, i64 }`,
    /// `[4 x i32]`, `%gab.slice`, a `%gab_t...` typedef), with alignment
    /// padding between fields. `None` when the text is not understood.
    fn llty_text_size(&self, ty: &str, depth: usize) -> Option<i64> {
        if depth > 8 {
            return None;
        }
        let ty = ty.trim();
        let scalar = match ty {
            "i1" | "i8" => 1,
            "i16" | "half" => 2,
            "i32" | "float" => 4,
            "i64" | "double" | "ptr" => 8,
            "i128" => 16,
            "bfloat" => 2,
            "%gab.slice" => 16,
            _ => 0,
        };
        if scalar > 0 {
            return Some(scalar);
        }
        if let Some(rest) = ty.strip_prefix('{') {
            let inner = rest.strip_suffix('}')?;
            if inner.trim().is_empty() {
                return Some(0);
            }
            let mut off: i64 = 0;
            let mut parts: Vec<String> = vec![];
            let mut cur = String::new();
            let mut d = 0i32;
            for c in inner.chars() {
                match c {
                    '{' | '[' => {
                        d += 1;
                        cur.push(c);
                    }
                    '}' | ']' => {
                        d -= 1;
                        cur.push(c);
                    }
                    ',' if d == 0 => {
                        parts.push(std::mem::take(&mut cur));
                    }
                    _ => cur.push(c),
                }
            }
            parts.push(cur);
            for p in parts {
                let sz = self.llty_text_size(p.trim(), depth + 1)?;
                let al = sz.min(16).max(1);
                off = (off + al - 1) / al * al + sz;
            }
            let al = 8;
            return Some((off + al - 1) / al * al);
        }
        if let Some(rest) = ty.strip_prefix('[') {
            let inner = rest.strip_suffix(']')?;
            let (n, elem) = inner.split_once(" x ")?;
            let n: i64 = n.trim().parse().ok()?;
            return n.checked_mul(self.llty_text_size(elem.trim(), depth + 1)?);
        }
        if ty.starts_with('%') {
            let prefix = format!("{ty} = type ");
            for td in &self.cx.typedefs {
                if let Some(rhs) = td.strip_prefix(&prefix) {
                    return self.llty_text_size(rhs.trim(), depth + 1);
                }
            }
        }
        None
    }
    pub fn ins(&mut self, s: &str) -> String {
        let r = self.fresh();
        self.emit(format!("{r} = {s}"));
        r
    }
    pub fn new_bb(&mut self, hint: &str) -> String {
        self.bb += 1;
        format!("bb{}_{}", self.bb, hint)
    }
    pub fn br(&mut self, target: &str) {
        self.emit(format!("br label %{target}"));
        self.cur_bb = target.to_string();
        self.dead = false;
    }
    pub fn start_bb(&mut self, label: &str) {
        if self.entry_end == 0 && self.cur_bb == "entry" && label != "entry" {
            self.entry_end = self.lines.len().saturating_sub(1);
        }
        self.dead = false;
        // An empty block needs a terminator before the next label.
        if self.lines.last().map_or(false, |l| l.ends_with(':')) {
            self.emit(format!("br label %{label}"));
            self.dead = false;
        }
        self.emit(format!("{label}:"));
        self.cur_bb = label.to_string();
        self.dead = false;
    }
    pub fn cbr(&mut self, cond: &str, a: &str, b: &str) {
        self.emit(format!("br i1 {cond}, label %{a}, label %{b}"));
    }
    pub fn lookup(&self, n: &str) -> Option<Binding> {
        for s in self.scopes.iter().rev() {
            if let Some(b) = s.get(n) {
                return Some(b.clone());
            }
        }
        None
    }
    pub fn bind_var(&mut self, n: &str, b: Binding) {
        if let Some(s) = self.scopes.last_mut() {
            s.insert(n.to_string(), b);
        }
        if let Some(s) = self.pending.last_mut() {
            s.remove(n);
        }
    }
    /// The deferred expression of a pending let, innermost first, with the
    /// scope holding it.
    pub fn pending_get(&self, n: &str) -> Option<(usize, Ex)> {
        for (i, s) in self.pending.iter().enumerate().rev() {
            if let Some(e) = s.get(n) {
                return Some((i, e.clone()));
            }
        }
        None
    }
    pub fn pending_take(&mut self, n: &str) -> Option<Ex> {
        let (i, _) = self.pending_get(n)?;
        self.pending[i].remove(n)
    }
    pub fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.pending.push(HashMap::new());
        self.depth += 1;
    }
    pub fn pop_scope(&mut self) {
        self.scopes.pop();
        self.pending.pop();
        self.depth -= 1;
    }
    pub fn subst(&self, t: &Ty) -> Ty {
        subst(&self.cx.p, t, &self.bind)
    }
    pub fn file_line(&self, l: i64) -> (String, i64) {
        let d = &self.cx.p.d(self.info.decl);
        let f = d.at.0.to_string();
        if f == "SYNTAX" {
            (f, d.at.1 + l)
        } else {
            (f, l)
        }
    }
    pub fn check_trap(&mut self, cond_ok: &str, line: i64, what: &str) {
        if !self.cx.opts.check || self.in_clause {
            return;
        }
        let (f, l) = self.file_line(line);
        let msg = self.cx.trap(&f, l, what);
        let bad = self.new_bb("checkfail");
        let good = self.new_bb("checkok");
        self.cbr(cond_ok, &good, &bad);
        self.start_bb(&bad);
        if self.cx.is_ptx() {
            // The host reads this word back after the failed launch to name the place.
            self.emit(format!("store i64 {l}, ptr @gab_trap_word"));
        }
        self.emit(format!("call void @gab_trap(ptr {msg})"));
        self.emit("unreachable".into());
        self.dead = true;
        self.start_bb(&good);
    }
}
