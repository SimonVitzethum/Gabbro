//! The compiler state: monomorphized functions, named types, and one function being emitted.
use std::sync::Arc;
use super::types::Bind;
use super::types::*;
use crate::base::name::Name;
use crate::sem::ty::{Di, T};
use crate::sem::Sem;
use crate::vc::prog::*;
use std::collections::{HashMap, HashSet};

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
    /// Suppress the point-0 fact attributes (measurement baseline).
    pub no_facts: bool,
    /// Suppress one speed10 point-2 fact class (measured alone).
    pub no_memory: bool,
    pub no_noundef: bool,
    pub no_range: bool,
    pub no_invariant: bool,
    pub no_alias_scope: bool,
    pub no_loop_meta: bool,
    pub check: bool,
    pub unchecked: bool,
    /// `--simulated-machine`: operations with no host translation stand
    /// as simulated dummies, and the run is counted apart, never passed.
    pub simulated_machine: bool,
    pub target: Target,
    pub optimize: bool,
    pub dump_buffers: bool,
    pub lane_order: LaneOrder,
    /// Run only this kernel instance on the CPU way, with these seeded parameters.
    pub case_kernel: Option<String>,
    pub case_params: Option<Vec<super::case::ResolvedParam>>,
}

pub type R<T> = Result<T, String>;
/// A planted wrong variant of one compiler shortcut, by `GAB_PLANT=<name>`:
/// wide-slot, skip-copy, skip-zero, skip-load, skip-match-check, assign-self.
/// Unset in every normal build; the wide fuzzer must catch each one.
pub fn gab_plant(name: &str) -> bool {
    std::env::var("GAB_PLANT").map_or(false, |v| v == name)
}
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
    /// Places (file, line) of a `check` that the checker proved: its test is left out.
    pub proved_checks: std::collections::HashSet<(String, i64)>,
    /// Facts the checker proved, by the place they hold (file, line) and by
    /// declaration index: harvested in `load_checked` from the vc decisions,
    /// empty in unchecked mode. A fact that is absent
    /// says nothing; a fact that stands was proved at that place.
    pub facts_at: HashMap<(String, i64), Vec<crate::pass::ProvedFact>>,
    pub facts_decl: HashMap<usize, Vec<crate::pass::ProvedFact>>,
    /// Kernel instances whose body calls `grid.barrier` on PTX: the host must
    /// refuse a grid larger than the groups the card holds at once.
    pub grid_barrier_fns: std::collections::HashSet<String>,
    /// Declared domains of a host program, (reserved bytes, secret), in
    /// declaration order; index 0 is the entry thread's current domain.
    pub domains: Vec<(u64, bool, u64)>,
    /// By declaration (the sem index is the Prog index, `vc::convert::at`): the
    /// binding names whose checked type holds a labelled value (13.1). The
    /// converted program strips `secret`, so erasure reads the labels here.
    pub labelled: HashMap<usize, HashSet<String>>,
    /// Loop trip-count tokens (speed10 point 2): (token index, exact
    /// trip count) for `!gabloop<index>` branch metadata emitted at
    /// counted loop back edges; resolved to metadata nodes in
    /// driver::mark_facts like the cold-branch tokens.
    pub loop_trips: Vec<(u32, i128)>,
    /// Set when emission used a simulated dummy (--simulated-machine).
    pub simulated_used: bool,
    /// Alias-scope token counters (speed10 point 2), resolved to
    /// metadata nodes in driver::mark_facts.
    pub alias_scope_next: u32,
    pub alias_dom_next: u32,
}

/// What the checker hands the emitter from its passes, harvested where the
/// passes already decided: proven facts (vc).
/// Empty pieces say nothing; nothing here was searched for separately.
#[derive(Clone, Default)]
pub struct LoadedFacts {
    pub facts: Vec<crate::pass::ProvedFact>,
}

impl Cx {
    /// The proven facts that hold at a place (file, line).
    pub fn facts_at(&self, file: &str, line: i64) -> &[crate::pass::ProvedFact] {
        self.facts_at.get(&(file.to_string(), line)).map_or(&[], |v| v.as_slice())
    }

    /// Every proven fact of a declaration, over all its places.
    pub fn facts_of(&self, decl: usize) -> &[crate::pass::ProvedFact] {
        self.facts_decl.get(&decl).map_or(&[], |v| v.as_slice())
    }

    /// The numeric range of a parameter at the entry of its function, from the
    /// `<=` facts against numerals that hold there; an open end stays open.
    pub fn entry_range(&self, decl: usize, atom: &str) -> (Option<i128>, Option<i128>) {
        let (mut lo, mut hi): (Option<i128>, Option<i128>) = (None, None);
        // Plant range-place: facts of every place of the body count at the entry, so a
        // test inside (`if x < 10 { t[x] }`) narrows the parameter for every call.
        let all_places = gab_plant("range-place");
        for pf in self.facts_of(decl).iter().filter(|pf| pf.kind == "entry" || all_places) {
            if all_places {
                if let crate::pass::Fact::Lt(a, b) = &pf.fact {
                    if a == atom {
                        if let Ok(n) = b.parse::<i128>() {
                            hi = Some(hi.map_or(n - 1, |h| h.min(n - 1)));
                        }
                    }
                }
            }
            if let crate::pass::Fact::Le(a, b) = &pf.fact {
                if b == atom {
                    if let Ok(n) = a.parse::<i128>() {
                        lo = Some(lo.map_or(n, |x| x.max(n)));
                    }
                }
                if a == atom {
                    if let Ok(n) = b.parse::<i128>() {
                        hi = Some(hi.map_or(n, |x| x.min(n)));
                    }
                }
            }
        }
        (lo, hi)
    }

    /// The effects the checker settled for a declaration: its stated `uses`
    /// where it states any, else the inferred ones.
    pub fn effects_of(&self, decl: usize) -> crate::sem::Uses {
        let di = crate::sem::ty::Di(decl as u32);
        if let Some(u) = &self.sem.known(di).uses {
            return (**u).clone();
        }
        self.sem.d(di).uses.iter().copied().collect()
    }

    /// Whether the declaration states a `costs` clause: what the checker
    /// proved termination against, where it states one.
    pub fn has_costs(&self, decl: usize) -> bool {
        self.sem.d(crate::sem::ty::Di(decl as u32)).costs.is_some()
    }
}

/// Types whose values carry a label (13.1, 13.3), as the checker names them.
const SEM_LABELLED: [&str; 5] = ["secret", "key", "Sealer", "Opener", "session_secret"];

/// Does the checked type hold a labelled value anywhere, in an argument, a
/// field, or a payload part the members reach?
fn sem_is_labelled(s: &mut Sem, t: &T) -> bool {
    fn go(s: &mut Sem, t: &T, seen: &mut Vec<Name>) -> bool {
        match t {
            T::N(n, a, d, _) => {
                if SEM_LABELLED.contains(&n.to_string().as_str()) {
                    return true;
                }
                if a.iter().any(|x| go(s, x, seen)) {
                    return true;
                }
                if d.is_none() || seen.contains(n) {
                    return false;
                }
                seen.push(*n);
                let hit = s.members(t).iter().any(|x| go(s, &x.1, seen));
                seen.pop();
                hit
            }
            T::Ref(_, x) | T::Slice(x) | T::Dyn(x) | T::Array(_, x) => go(s, x, seen),
            T::Tuple(p) => p.iter().any(|x| go(s, &x.1, seen)),
            _ => false,
        }
    }
    go(s, t, &mut vec![])
}

fn bind_walk(s: &mut Sem, b: &crate::base::ast::Bind, ty: &T, out: &mut HashSet<String>) {
    use crate::base::ast::Bind;
    match b {
        Bind::Name { n, .. } => {
            if sem_is_labelled(s, ty) {
                out.insert(n.to_string());
            }
        }
        Bind::Parts(parts) => {
            if let T::Tuple(fields) = ty {
                for (j, (_, part)) in parts.iter().enumerate() {
                    if let Some((_, ft)) = fields.get(j) {
                        bind_walk(s, part, ft, out);
                    }
                }
            } else {
                let members = s.members(ty);
                for (fname, part) in parts {
                    let ft = fname
                        .and_then(|f| members.iter().find(|m| m.0 == f).map(|m| m.1.clone()))
                        .unwrap_or_else(|| ty.clone());
                    bind_walk(s, part, &ft, out);
                }
            }
        }
        Bind::Skip => {}
    }
}

fn labelled_walk(s: &mut Sem, out: &mut HashSet<String>, body: &crate::base::ast::Body, m: crate::sem::ty::Mi, gs: &[Name]) {
    use crate::base::ast::{End, Pat, Sk};
    fn walk_end(s: &mut Sem, out: &mut HashSet<String>, e: &End, m: crate::sem::ty::Mi, gs: &[Name]) {
        match e {
            End::Block(_, b) | End::Arm(_, b) => labelled_walk(s, out, b, m, gs),
            End::Val(_) | End::None => {}
        }
    }
    for st in body.iter() {
        match &st.k {
            Sk::Let { b, t, v, end } => {
                let ty = v.as_ref().map(|e| s.i(e).ty.clone()).or_else(|| t.as_ref().map(|tn| s.typ(tn, m, gs, None)));
                if let Some(ty) = &ty {
                    bind_walk(s, b, ty, out);
                }
                walk_end(s, out, end, m, gs);
            }
            Sk::Assign { end, .. } | Sk::Expr { end, .. } => walk_end(s, out, end, m, gs),
            Sk::Defer { b, .. } => labelled_walk(s, out, b, m, gs),
            Sk::Assert(_) | Sk::Jump { .. } => {}
            Sk::If { a, e, .. } => {
                labelled_walk(s, out, a, m, gs);
                if let Some(e) = e {
                    labelled_walk(s, out, e, m, gs);
                }
            }
            Sk::Block(b) => labelled_walk(s, out, b, m, gs),
            Sk::Match { e, arms, .. } => {
                let ty = s.i(e).ty.clone();
                for arm in arms {
                    for pat in &arm.pats {
                        if let Pat::Case(_, Some(parts)) = pat {
                            for (_, b) in parts {
                                bind_walk(s, b, &ty, out);
                            }
                        }
                    }
                    labelled_walk(s, out, &arm.b, m, gs);
                }
            }
            Sk::With { guards, b, e, .. } => {
                for (n, ge) in guards {
                    if let Some(n) = n {
                        let gt = s.i(ge).ty.clone();
                        if sem_is_labelled(s, &gt) {
                            out.insert(n.to_string());
                        }
                    }
                }
                labelled_walk(s, out, b, m, gs);
                if let Some(e) = e {
                    labelled_walk(s, out, e, m, gs);
                }
            }
            Sk::Return { end, .. } => walk_end(s, out, end, m, gs),
            Sk::Loop(l) => {
                if let Some(b) = &l.v {
                    let et = l.src.as_ref().and_then(|e| s.i(e).each.clone()).unwrap_or_else(|| match l.src.as_ref() {
                        Some(e) => s.i(e).ty.element().cloned().unwrap_or_else(|| s.i(e).ty.clone()),
                        None => T::Nil,
                    });
                    bind_walk(s, b, &et, out);
                }
                labelled_walk(s, out, &l.b, m, gs);
                if let Some(e) = &l.e {
                    labelled_walk(s, out, e, m, gs);
                }
            }
            Sk::Repeated { b, e, .. } => {
                labelled_walk(s, out, b, m, gs);
                if let Some((_, e)) = e {
                    labelled_walk(s, out, e, m, gs);
                }
            }
        }
    }
}

/// The binding names of every declaration whose checked type holds a
/// labelled value (13.1), by the declaration's index.
pub fn labelled_bindings(s: &mut Sem) -> HashMap<usize, HashSet<String>> {
    let mut all: HashMap<usize, HashSet<String>> = HashMap::new();
    for idx in 0..s.decls.len() {
        let di = Di(idx as u32);
        let d = s.d(di);
        let mut out: HashSet<String> = HashSet::new();
        if let Some(sig) = s.known(di).sig.clone() {
            for (n, t) in &sig.params {
                if sem_is_labelled(s, t) {
                    out.insert(n.to_string());
                }
            }
        } else if !d.params.is_empty() {
            let gs = d.gen_names();
            let own = s.owner_type(&d);
            for (n, tn) in &d.params {
                let t = s.typ(tn, d.m, &gs, Some(&own));
                if sem_is_labelled(s, &t) {
                    out.insert(n.to_string());
                }
            }
        }
        if let Some(body) = s.known(di).body.clone() {
            let gs = d.gen_names();
            labelled_walk(s, &mut out, &body, d.m, &gs);
        }
        if !out.is_empty() {
            all.insert(idx, out);
        }
    }
    all
}

impl Cx {
    pub fn new(p: Prog, mut sem: Sem, opts: Opts) -> Cx {
        let labelled = labelled_bindings(&mut sem);
        Cx {
            p,
            sem,
            labelled,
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
            domains: vec![],
            proved_checks: Default::default(),
            facts_at: HashMap::new(),
            facts_decl: HashMap::new(),
            loop_trips: vec![],
            simulated_used: false,
            alias_scope_next: 0,
            alias_dom_next: 0,
        }
    }

    pub fn is_ptx(&self) -> bool {
        self.opts.target == Target::Ptx
    }

    /// Register an exact loop trip count; returns its token index.
    pub fn next_loop_trip(&mut self, trip: i128) -> u32 {
        let idx = self.loop_trips.len() as u32;
        self.loop_trips.push((idx, trip));
        idx
    }

    pub fn next_alias_scope(&mut self) -> u32 {
        let v = self.alias_scope_next;
        self.alias_scope_next += 1;
        v
    }

    pub fn next_alias_dom(&mut self) -> u32 {
        let v = self.alias_dom_next;
        self.alias_dom_next += 1;
        v
    }

    /// Does this binding hold a labelled value (13.1)? The converted type
    /// keeps every label but `secret`; the checked types keep that one.
    pub fn binding_labelled(&self, decl: usize, name: &str, ty: &Ty) -> bool {
        super::types::is_labelled(ty)
            || self.labelled.get(&decl).is_some_and(|s| s.contains(name))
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
        // A text may hold any bytes (`"\\x80"`).
        self.binary_global(bytes)
    }

    /// A byte-exact constant for seeded case contents and texts.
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

    pub fn instance_env(&mut self, decl: usize, bind: &Bind, env_ty: &Ty, explicit: Option<usize>) -> usize {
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
        // Trim only the captures the signature itself carries, appended
        // after the literal's explicit parameters (`explicit`, when the
        // caller knows the closure's function type, counts those). A
        // capture the body reads from the environment but the signature
        // never carried — a generic constant of the enclosing instance,
        // say — trims nothing: trimming it here would take an explicit
        // parameter instead, and bind that parameter's name to the
        // capture's env field. `None` keeps the plain count.
        let trim = match explicit {
            Some(n) => ncap.min(info.params.len().saturating_sub(n)),
            None => ncap,
        };
        info.params.truncate(info.params.len().saturating_sub(trim));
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
    /// The place that is written now is a new block of zeros: a fill with zeros has nothing to do.
    pub zeroed: bool,
    /// Names whose wide let stands pending (`pending_lets` in func.rs).
    pub pending_ok: std::collections::HashSet<String>,
    /// Names bound once in this body and nowhere assigned, lent or called
    /// as a receiver (`const_read_lets` in func.rs): a literal of constants
    /// bound to one stands as a read-only global, never built at run time.
    pub const_ok: std::collections::HashSet<String>,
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
    /// Places derived from a plain `&` parameter whose pointee nobody
    /// can write behind (`still`), by SSA place string (speed10).
    pub inv_places: std::collections::HashSet<String>,
    /// Places derived from a plain `&` parameter root: place -> (scope,
    /// domain) of the noalias scope the loads through it carry. The
    /// scope is declared at entry (`noalias.scope.decl`), so under
    /// inlining the loads stay in their scope and a caller's writes,
    /// which list no such scope, still alias them: nothing hoists a
    /// load above a write made before the call.
    pub inv_scopes: HashMap<String, (u32, u32)>,
    /// Places derived from a `&mut` parameter: place -> (scope, domain)
    /// token indices.
    pub mut_places: HashMap<String, (u32, u32)>,
    /// This function's alias scopes and its domain token.
    pub fn_scopes: Vec<u32>,
    pub fn_dom: Option<u32>,
    /// Deliberately wrong facts (mutations), from the environment.
    pub mutate_alias: bool,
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
    /// Wide slots laid in this frame, for the wide-slot plant only:
    /// (LLVM type, place). Empty unless GAB_PLANT=wide-slot.
    pub plant_wide_slots: Vec<(String, String)>,
    /// Hoisted let places whose lifetime started in each scope, parallel
    /// to `scopes` (index == scope depth): (place, byte size). The end
    /// of a scope emits their `llvm.lifetime.end` (see `pop_scope`), an
    /// exit (break, continue, return, fail) emits the ends of the
    /// scopes it crosses after the defers it runs.
    pub life_scopes: Vec<Vec<(String, u64)>>,
    /// Index in `lines` of the last emitted terminator, if the block
    /// being emitted currently ends with one (several scope pops run
    /// after their fallthrough branch): a lifetime end then belongs
    /// before that terminator, not after it.
    pub term_at: Option<usize>,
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
    /// For an unlock defer: 0 a plain lock, 1 a reader's guard of an
    /// `rw_locked`, 2 a writer's guard of one (the release differs).
    pub rw_mode: u8,
    /// End a readers section (`readers.enter`) instead of a block.
    pub reader_exit: bool,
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
    /// A byte place holding 1 when a block handler fell through after
    /// assigning the target itself (the `else e => ...` arm form, whose
    /// arms assign the place): the store that would follow must not
    /// overwrite what the handler assigned.
    pub handled: Option<String>,
}

impl Val {
    pub fn new(ty: Ty, v: String) -> Val {
        Val { ty, v, fail: None, fail_flag: None, fail_cond: None, handled: None }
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
    pub attrs: Vec<std::sync::Arc<str>>,
}

impl Decl {
    pub fn clone_decl(&self) -> DeclView {
        DeclView {
            attrs: self.attrs.clone(),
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
        zeroed: false,
        pending_ok: std::collections::HashSet::new(),
        const_ok: std::collections::HashSet::new(),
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
            plant_wide_slots: vec![],
            life_scopes: vec![vec![]],
            term_at: None,
            captures: vec![],
            field_index: HashMap::new(),
            inv_places: std::collections::HashSet::new(),
            inv_scopes: HashMap::new(),
            mut_places: HashMap::new(),
            fn_scopes: vec![],
            fn_dom: None,
            mutate_alias: std::env::var_os("GAB_MUTATE_ALIAS").is_some(),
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
            let n_ins = allocas.len();
            for (i, a) in allocas.iter().enumerate() {
                let a = a.trim_start().to_string();
                self.lines.insert(at + i, a);
            }
            if let Some(t) = self.term_at {
                if t >= at {
                    self.term_at = Some(t + n_ins);
                }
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
            let t = s.trim_start();
            if t == "unreachable" || t.starts_with("br ") || t.starts_with("ret ") {
                self.term_at = Some(self.lines.len() - 1);
            } else {
                self.term_at = None;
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
    /// Back edge with loop metadata (speed10 point 2): the token is
    /// resolved to an `!llvm.loop` node in driver::mark_facts.
    pub fn br_loop(&mut self, target: &str, tok: u32) {
        self.emit(format!("br label %{target}, !llvm.loop !gabloop{tok}"));
        self.cur_bb = target.to_string();
        self.dead = false;
    }

    /// Carry invariant/alias provenance from a base place to a derived
    /// place (a loaded pointer or a field GEP), by SSA place string.
    pub fn track_derived(&mut self, from: &str, to: &str) {
        if from != to && self.inv_places.contains(from) {
            self.inv_places.insert(to.to_string());
        }
        if let Some(sd) = self.mut_places.get(from).copied() {
            self.mut_places.entry(to.to_string()).or_insert(sd);
        }
        if let Some(sd) = self.inv_scopes.get(from).copied() {
            self.inv_scopes.entry(to.to_string()).or_insert(sd);
        }
    }

    /// Access metadata suffix for a load/store at `place`: alias scopes
    /// where it derives from a `&mut` root, and alias scope of the still
    /// `&` root for loads derived from one (speed10 point 2). Empty in
    /// unchecked and PTX builds. (A plain `!invariant.load` here was
    /// unsound — the optimizer hoisted loads above the caller's writes —
    /// and is not emitted; see ATTRIBUTES.md.)
    pub fn access_meta(&self, place: &str, load: bool) -> String {
        if self.cx.opts.unchecked || self.cx.opts.no_facts || self.cx.is_ptx() {
            return String::new();
        }
        let mut s = String::new();
        if !self.cx.opts.no_alias_scope {
            if load && !self.cx.opts.no_invariant && !self.mut_places.contains_key(place) {
                if let Some(&(sc, dom)) = self.inv_scopes.get(place) {
                    s.push_str(&format!(", !alias.scope !{{!gabsc{sc}_{dom}}}"));
                }
            }
            if let Some(&(sc, dom)) = self.mut_places.get(place) {
                let sc_eff = if self.mutate_alias { self.fn_scopes.first().copied().unwrap_or(sc) } else { sc };
                s.push_str(&format!(", !alias.scope !{{!gabsc{sc_eff}_{dom}}}"));
                let others: Vec<String> = self.fn_scopes.iter().filter(|&&o| o != sc_eff).map(|o| format!("!gabsc{o}_{dom}")).collect();
                if !others.is_empty() {
                    s.push_str(&format!(", !noalias !{{{}}}", others.join(", ")));
                }
            }
        }
        s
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
        // Cold successors (refusal/fail/trap blocks, by hint): mark the
        // branch so the hot side lays out straight (point 0f). The token
        // is resolved to a branch_weights node in driver::mark_facts.
        const COLD: [&str; 14] = ["checkfail", "checkedfail", "elsefail", "withfail", "tryfail", "orfail", "spawnfail", "appbad", "hxbad", "rfbad", "ribad", "sealbad", "ubad", "ujbad"];
        let cold = |lbl: &str| -> bool {
            let hint = lbl.rsplit('_').next().unwrap_or("");
            COLD.contains(&hint)
        };
        let tok = if self.cx.opts.no_facts {
            ""
        } else if cold(a) && !cold(b) {
            ", !prof !gabcold1"
        } else if cold(b) && !cold(a) {
            ", !prof !gabcold2"
        } else {
            ""
        };
        self.emit(format!("br i1 {cond}, label %{a}, label %{b}{tok}"));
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
        self.life_scopes.push(vec![]);
        self.depth += 1;
    }
    pub fn pop_scope(&mut self) {
        // The scope falls through here (its defers have run): end the
        // lifetimes that started in it, in this block, before the
        // terminator its caller emits next.
        if let Some(entries) = self.life_scopes.pop() {
            self.life_end_entries(&entries);
        }
        self.scopes.pop();
        self.pending.pop();
        self.depth -= 1;
    }
    fn life_end_entries(&mut self, entries: &[(String, u64)]) {
        if self.cx.is_ptx() || self.dead || entries.is_empty() {
            return;
        }
        let ends: Vec<String> = entries.iter().rev().map(|(place, size)| format!("call void @llvm.lifetime.end.p0.i64(i64 {size}, ptr {place})")).collect();
        // Several pops run after their fallthrough branch has been
        // emitted: the ends belong before that terminator, in the
        // block that falls through.
        let at = self.term_at.filter(|&i| {
            i < self.lines.len() && {
                let t = self.lines[i].trim_start();
                t == "unreachable" || t.starts_with("br ") || t.starts_with("ret ")
            }
        });
        match at {
            Some(idx) => {
                let n = ends.len();
                for (i, l) in ends.into_iter().enumerate() {
                    self.lines.insert(idx + i, l);
                }
                self.term_at = Some(idx + n);
            }
            None => {
                for l in ends {
                    self.emit(l);
                }
            }
        }
    }
    /// Start the lifetime of a hoisted let place at its let, so LLVM
    /// colours the stack itself. The place is an alloca hoisted into
    /// the entry block; the start stands where the let stands. A
    /// borrow never outlives its scope (the checker says so), and the
    /// end is emitted only after a defer that reads the place has run
    /// (`pop_scope` sites run after `run_defers_depth`, the exits
    /// below after `run_defers`).
    pub fn life_start(&mut self, place: &str, ty: &Ty) {
        if self.cx.is_ptx() || self.dead {
            return;
        }
        let Some((size, _)) = size_align(&self.cx.p, &plain(ty), 0) else { return };
        if size == 0 {
            return;
        }
        self.emit(format!("call void @llvm.lifetime.start.p0.i64(i64 {size}, ptr {place})"));
        if let Some(s) = self.life_scopes.last_mut() {
            s.push((place.to_string(), size));
        }
    }
    /// End the lifetimes of every scope at depth `min_idx` and deeper,
    /// innermost first, and forget them (a later `pop_scope` of such a
    /// scope then emits nothing). An exit calls this after the defers
    /// it runs and after anything that still reads the places.
    pub fn life_end_from(&mut self, min_idx: usize) {
        for idx in (min_idx..self.life_scopes.len()).rev() {
            let entries = std::mem::take(&mut self.life_scopes[idx]);
            self.life_end_entries(&entries);
        }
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
