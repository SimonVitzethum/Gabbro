//! The typed program that the conditions are read from: types, declarations, trees with the type of every expression.
use super::sha256::Sha256;
use crate::vc::fast::HashMap;
use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
pub type Str = Arc<str>;
pub type Ty = Arc<Tk>;
pub struct Rt {
    pub lo: Ex,
    pub op: Str,
    pub hi: Ex,
    pub m: usize,
    pub bnd: Vec<(Str, Option<Ty>)>,
}
impl PartialEq for Rt {
    fn eq(&self, _: &Rt) -> bool {
        true
    }
}
#[derive(PartialEq)]
pub enum Tk {
    N(Str, Vec<Ty>, Option<usize>, Option<Arc<Rt>>),
    R(Str, Ty),
    S(Ty),
    A(Str, Ty),
    G(Str),
    C(Str),
    Tup(Vec<(Str, Ty)>),
    D(Ty),
    Any,
    Lit,
    X(Str, Str),
}
pub type Ex = Arc<E>;
pub struct E {
    pub k: K,
    pub l: i64,
    pub ty: Option<Ty>,
    /// The steps that the clause gives itself, 0 without a number.
    pub steps: usize,
}
pub type Args = Vec<(Option<Str>, Ex)>;
pub struct Call {
    pub f: Ex,
    pub a: Args,
    pub fun: Option<usize>,
    pub ctor: Option<usize>,
    pub recv: Option<Ex>,
    pub drv: Option<Str>,
    pub failt: Option<Ty>,
    pub never: bool,
    pub b: HashMap<Str, Ty>,
}
pub enum K {
    Lit(Str, Str, i64),
    Id(Str),
    Dot(Str),
    Uninit,
    Arr(Vec<Ex>),
    Rep(Ex, Ex),
    Un(Str, Ex),
    As(Ex, Str),
    Bin(Str, Ex, Ex),
    Rng(Str, Ex, Ex),
    Gen(Ex, Vec<Option<Ty>>),
    Fld(Ex, Str),
    Idx(Ex, Ex),
    Idxn(Ex, Vec<Ex>),
    Quant(bool, Vec<Str>, Ex, Ex),
    Sum(Str, Ex, Ex),
    Orelse(Ex, Ex),
    Try(Ex),
    Lend(Ex, Ex, Ex),
    Call(Call),
}
pub enum Bd {
    V(Str),
    Skip,
    Tup(Vec<Bd>),
}
pub enum End {
    None,
    Val(Ex),
    Block(Option<Str>, Blk),
}
pub type Blk = Arc<Vec<S>>;
pub enum Pat {
    Any,
    Val(Vec<Ex>),
    Case(Str, Vec<(Option<Str>, Bd)>),
}
pub struct Loop {
    pub kind: Str,
    pub label: Option<Str>,
    pub cl: Vec<(Str, Ex)>,
    pub b: Blk,
    pub e: Option<Blk>,
    pub c: Option<Ex>,
    pub v: Option<Bd>,
    /// What counts the passes.
    pub n: Option<Str>,
    pub src: Option<Ex>,
    /// The type of what a pass gets.
    pub each: Option<Ty>,
    pub down: bool,
    pub meets: Meets,
}
/// Which passes of a loop run at the same time.
#[derive(Clone, Copy, PartialEq)]
pub enum Meets {
    /// None: one ends before the next begins.
    None,
    /// The jobs that they start for a scope.
    Jobs,
    /// Neighbours in one vector: what a pass reads before it writes, a later one has not yet written.
    Lanes,
    /// Any two.
    Workers,
}
pub enum Sk {
    Let(Bd, Option<Ty>, Option<Ex>, End),
    Assign(Ex, Str, Ex, End),
    Expr(Ex, End),
    Assert(Ex),
    /// Its block, and whether it runs on a failing exit alone.
    Defer(Blk, bool),
    Block(Blk),
    Return(Option<Ex>, End, Option<Ex>, Option<Vec<(Str, Ex)>>),
    Break(Option<Str>),
    Continue(Option<Str>),
    If(Ex, Blk, Option<Blk>),
    When(Ex, Blk, Option<Blk>),
    Match(Ex, Vec<(Vec<Pat>, Blk)>),
    With(Vec<(Option<Str>, Ex)>, Blk, Option<Blk>),
    Loop(Loop),
}
pub struct S {
    pub l: i64,
    /// A `check` in the words of a clause.
    pub check: bool,
    pub k: Sk,
}
pub type Sig = (Vec<(Str, Ty)>, Ty, Option<Ty>);
pub struct Decl {
    pub kind: Str,
    pub m: usize,
    pub name: Str,
    pub owner: Str,
    pub gens: Vec<(Str, Vec<Str>)>,
    pub attrs: Vec<Str>,
    /// The parameters that the result borrows from.
    pub from: Vec<Str>,
    /// The parameters that take up a borrow, `words: &mut List[&[]u8] from row`.
    pub takes: Vec<Str>,
    pub public: bool,
    pub at: (Str, i64),
    pub line: i64,
    pub sig: Option<Sig>,
    pub cl: Vec<(Str, Ex)>,
    pub body: Option<Blk>,
    pub on: Option<Ex>,
    pub uses: Vec<Str>,
    pub imp: Option<usize>,
    pub waits: bool,
    pub std: bool,
    pub fns: Vec<(Str, usize)>,
    pub fields: Vec<(Str, Ty)>,
    /// The byte offset expression of each layout field, where the declaration writes one.
    pub field_at: Vec<Option<Ex>>,
    pub cases: Vec<(Str, Vec<(Str, Ty)>)>,
    /// The codes of the cases, their places where there are none.
    pub codes: Vec<i128>,
    /// The case without a code, where the union has codes: it stands for the rest.
    pub open: Option<usize>,
    pub inv: Vec<Ex>,
    pub last: Option<i64>,
    /// The stated place of each field of a layout.
    pub places: Vec<Option<i64>>,
    /// The bytes that `@size` states.
    pub stated: Option<i64>,
    pub ty: Option<Ty>,
    pub val: Option<Ex>,
}
impl Decl {
    /// Type and name of an operation of the language or its library, by which a rule may know it.
    pub fn known(&self) -> (&str, &str) {
        if self.std { (&self.owner, &self.name) } else { ("", "") }
    }
}
#[derive(Clone, Copy, PartialEq)]
pub enum Ent {
    D(usize),
    M(usize),
}
pub struct Mod {
    pub name: Str,
    pub d: HashMap<Str, usize>,
    pub names: HashMap<Str, Ent>,
    pub std: bool,
    /// What the policy of the module says of the steps and the size of a clause.
    pub steps: Option<usize>,
    pub size: Option<usize>,
    pub whole: Option<usize>,
}
/// Type of the function, the function, file and line, line in the block, module.
pub type FnValue = (usize, usize, (Str, i64), i64, usize);
/// One read of the typed program, as the store entry keeps it: what was asked for, and the
/// digest of what was found — a name that was looked up and not found is a read like any other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Read {
    pub kind: u8,
    pub a: u64,
    pub b: u64,
    pub name: String,
    pub digest: [u8; 32],
}

pub const READ_DECL: u8 = 0;
pub const READ_MOD: u8 = 1;
pub const READ_FIND: u8 = 2;
pub const READ_METHOD: u8 = 3;
pub const READ_CORE: u8 = 4;
pub const READ_TEXT: u8 = 5;
pub const READ_IMPL: u8 = 6;
pub const READ_DECLS: u8 = 7;
pub const READ_MODS: u8 = 8;
pub const READ_MODNAME: u8 = 9;
pub const READ_DECLSEARCH: u8 = 10;
pub const READ_ORDER: u8 = 11;
pub const READ_STATICS: u8 = 12;
pub const READ_FNVALUES: u8 = 13;
pub const READ_FLOATS: u8 = 14;
pub const READ_CALLED: u8 = 15;
pub const READ_COREIDX: u8 = 16;

/// A planted unrecorded read, for `store-fuzz`: while this holds `k`, the accessor it names
/// writes no read down, as a bug there would. 1: `d`, 2: `find`, 3: `assoc` and
/// `implconst_all`, 4: `called_at`, 5: `fnvalues_all`, 6: the module readers. 0 is off.
pub static PLANT: AtomicU32 = AtomicU32::new(0);

/// The reads of one job, while it runs. The record belongs to the job, on its thread: the
/// typed program is shared by all threads of a run, so it cannot carry it.
#[derive(Default)]
struct Record {
    seen: crate::vc::fast::HashSet<(u8, u64, u64, String)>,
    reads: Vec<Read>,
}

thread_local! {
    static RECORDER: RefCell<Option<Record>> = const { RefCell::new(None) };
}

/// The typed program. Its fields are private to this module: every read of it goes through an
/// accessor below, and while a job runs the accessor writes the read down. A hit of the store
/// replays only when every read of the stored run still finds the same digest, nothing found
/// and nothing missed in between; an access that does not record cannot be written, because
/// there is no other way at the fields.
pub struct Prog {
    d: Vec<Decl>,
    m: Vec<Mod>,
    texts: HashMap<Str, Option<Ex>>,
    /// By the module and name of the owner's type, then the method.
    methods: HashMap<((usize, Str), Str), usize>,
    order: Vec<usize>,
    statics: Vec<usize>,
    fnvalues: Vec<FnValue>,
    implconst: Vec<(Str, Str, Ex, usize)>,
    core: usize,
    /// By declaration: whether a body computes with floats, and whether it looks at the bits of one.
    floats: Vec<(bool, bool)>,
    /// A body calls this declaration, by its index: the inferred conditions of a function that nothing calls
    /// are established by nobody.
    called: Vec<bool>,
    decls_digest: Vec<[u8; 32]>,
    mods_digest: Vec<[u8; 32]>,
    texts_digest: HashMap<Str, [u8; 32]>,
    implconst_digest: [u8; 32],
    decls_all_digest: [u8; 32],
    mods_all_digest: [u8; 32],
    order_digest: [u8; 32],
    statics_digest: [u8; 32],
    fnvalues_digest: [u8; 32],
    floats_digest: Vec<[u8; 32]>,
    called_digest: Vec<[u8; 32]>,
    /// Digests of lookups already asked again in this run, shared by its threads: a name
    /// lookup of the same question finds the same digest in the same program.
    probe_cache: std::sync::Mutex<HashMap<(u8, u64, u64, String), [u8; 32]>>,
}

/// The two names of a method or search read, joined by a unit separator.
fn pair_read(name: &str) -> (&str, &str) {
    name.split_once('\u{1}').unwrap_or((name, ""))
}

impl Prog {
    /// The program with the digests of its parts worked out once.
    pub fn new(
        d: Vec<Decl>,
        m: Vec<Mod>,
        texts: HashMap<Str, Option<Ex>>,
        methods: HashMap<((usize, Str), Str), usize>,
        order: Vec<usize>,
        statics: Vec<usize>,
        fnvalues: Vec<FnValue>,
        implconst: Vec<(Str, Str, Ex, usize)>,
        core: usize,
        floats: Vec<(bool, bool)>,
        called: Vec<bool>,
    ) -> Prog {
        let decls_digest: Vec<[u8; 32]> = d.iter().map(decl_digest).collect();
        let mods_digest: Vec<[u8; 32]> = m.iter().map(mod_digest).collect();
        let texts_digest: HashMap<Str, [u8; 32]> =
            texts.iter().map(|(k, v)| (k.clone(), digest_text(&Some(v.clone())))).collect();
        let join = |ds: &[Vec<u8>]| -> [u8; 32] {
            let mut h = Sha256::new();
            h.update(b"gab-join-v1");
            for x in ds {
                h.update(&(x.len() as u64).to_le_bytes());
                h.update(x);
            }
            h.finish()
        };
        let decls_all_digest = join(&decls_digest.iter().map(|x| x.to_vec()).collect::<Vec<_>>());
        let mods_all_digest = join(&mods_digest.iter().map(|x| x.to_vec()).collect::<Vec<_>>());
        let order_digest = join(&[order.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()]);
        let statics_digest = join(&[statics.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()]);
        let fnvalues_digest = dig(|h| {
            h.update(b"gab-fnvalues-v1");
            hu(h, fnvalues.len() as u64);
            for (g, f, w, l, mm) in &fnvalues {
                hu(h, *g as u64);
                hu(h, *f as u64);
                hs(h, &w.0);
                hu(h, w.1 as u64);
                hu(h, *l as u64);
                hu(h, *mm as u64);
            }
        });
        let implconst_digest = dig(|h| {
            h.update(b"gab-implconst-v1");
            hu(h, implconst.len() as u64);
            for (tn, k, x, mm) in &implconst {
                hs(h, tn);
                hs(h, k);
                he(h, x);
                hu(h, *mm as u64);
            }
        });
        let floats_digest: Vec<[u8; 32]> = floats
            .iter()
            .map(|x| {
                dig(|h| {
                    h.update(b"gab-floats-v1");
                    hb(h, x.0);
                    hb(h, x.1);
                })
            })
            .collect();
        let called_digest: Vec<[u8; 32]> = called
            .iter()
            .map(|x| {
                dig(|h| {
                    h.update(b"gab-called-v1");
                    hb(h, *x);
                })
            })
            .collect();
        Prog {
            d,
            m,
            texts,
            methods,
            order,
            statics,
            fnvalues,
            implconst,
            core,
            floats,
            called,
            decls_digest,
            mods_digest,
            texts_digest,
            implconst_digest,
            decls_all_digest,
            mods_all_digest,
            order_digest,
            statics_digest,
            fnvalues_digest,
            floats_digest,
            called_digest,
            probe_cache: std::sync::Mutex::new(HashMap::default()),
        }
    }

    /// Starts writing down the reads of a job, on this thread.
    pub fn begin(&self) {
        RECORDER.with(|r| *r.borrow_mut() = Some(Record::default()));
    }

    /// Stops, and gives the reads of the job.
    pub fn end(&self) -> Vec<Read> {
        RECORDER.with(|r| r.borrow_mut().take()).map_or(vec![], |r| r.reads)
    }

    fn record(&self, kind: u8, a: u64, b: u64, name: &str, digest: [u8; 32]) {
        RECORDER.with(|r| {
            let mut rec = r.borrow_mut();
            let Some(rec) = rec.as_mut() else { return };
            if rec.seen.insert((kind, a, b, name.to_string())) {
                rec.reads.push(Read { kind, a, b, name: name.to_string(), digest });
            }
        });
    }

    fn recorded(&self, kind: u8, a: u64, b: u64, name: &str) -> bool {
        RECORDER.with(|r| r.borrow().as_ref().is_some_and(|x| x.seen.contains(&(kind, a, b, name.to_string()))))
    }

    /// Whether a job's reads are being written down.
    fn active(&self) -> bool {
        RECORDER.with(|r| r.borrow().is_some())
    }

    fn ent_digest(&self, r: Option<Ent>) -> [u8; 32] {
        dig(|h| {
            h.update(b"gab-read-ent-v1");
            match r {
                Some(Ent::D(i)) => {
                    h.update(b"D");
                    hu(h, i as u64);
                    if let Some(x) = self.decls_digest.get(i) {
                        h.update(x);
                    }
                }
                Some(Ent::M(i)) => {
                    h.update(b"M");
                    hu(h, i as u64);
                    if PLANT.load(Relaxed) != 6 {
                        if let Some(x) = self.mods_digest.get(i) {
                            h.update(x);
                        }
                    }
                }
                None => h.update(b"-"),
            }
        })
    }

    fn decl_opt_digest(&self, r: Option<usize>) -> [u8; 32] {
        dig(|h| {
            h.update(b"gab-read-decl-v1");
            match r {
                Some(i) => {
                    h.update(b"D");
                    hu(h, i as u64);
                    if let Some(x) = self.decls_digest.get(i) {
                        h.update(x);
                    }
                }
                None => h.update(b"-"),
            }
        })
    }

    fn mod_opt_digest(&self, r: Option<usize>) -> [u8; 32] {
        dig(|h| {
            h.update(b"gab-read-mod-v1");
            match r {
                Some(i) => {
                    h.update(b"M");
                    hu(h, i as u64);
                    if let Some(x) = self.mods_digest.get(i) {
                        h.update(x);
                    }
                }
                None => h.update(b"-"),
            }
        })
    }

    fn find_raw(&self, m: usize, n: &str) -> Option<Ent> {
        if let Some(e) = self.m[m].names.get(n) {
            return Some(*e);
        }
        let q = format!("gabbro.{n}");
        if let Some(i) = self.m.iter().position(|x| *x.name == *q) {
            return Some(Ent::M(i));
        }
        self.m[self.core].d.get(n).map(|d| Ent::D(*d))
    }

    fn find_probe(&self, m: usize, n: &str) -> Option<Ent> {
        let Some(mo) = self.m.get(m) else { return None };
        if let Some(e) = mo.names.get(n) {
            return Some(*e);
        }
        let q = format!("gabbro.{n}");
        if let Some(i) = self.m.iter().position(|x| *x.name == *q) {
            return Some(Ent::M(i));
        }
        self.m.get(self.core).and_then(|c| c.d.get(n).copied()).map(Ent::D)
    }

    fn method_raw(&self, m: usize, o: &str, n: &str) -> Option<usize> {
        self.methods.get(&((m, o.into()), n.into())).copied()
    }

    fn mod_name_raw(&self, n: &str) -> Option<usize> {
        self.m.iter().position(|x| &*x.name == n)
    }

    fn decl_search_raw(&self, name: &str, module: &str) -> Option<usize> {
        self.d.iter().position(|q| &*q.name == name && &*self.m[q.m].name == module)
    }

    /// The declaration at an index, without writing it down: only for the planted
    /// unrecorded lookup of `store-fuzz`, which reads declarations exactly this way.
    pub(crate) fn decl_raw(&self, i: usize) -> &Decl {
        &self.d[i]
    }

    /// The declaration at an index, written down.
    pub fn d(&self, i: usize) -> &Decl {
        if PLANT.load(Relaxed) != 1 {
            self.record(READ_DECL, i as u64, 0, "", self.decls_digest[i]);
        }
        &self.d[i]
    }

    /// The module at an index, written down.
    pub fn m(&self, i: usize) -> &Mod {
        if PLANT.load(Relaxed) != 6 {
            self.record(READ_MOD, i as u64, 0, "", self.mods_digest[i]);
        }
        &self.m[i]
    }

    pub fn decls_len(&self) -> usize {
        self.record(READ_DECLS, 0, 0, "", len_digest(self.d.len()));
        self.d.len()
    }

    pub fn mods_len(&self) -> usize {
        if PLANT.load(Relaxed) != 6 {
            self.record(READ_MODS, 0, 0, "", len_digest(self.m.len()));
        }
        self.m.len()
    }

    pub fn decls_all(&self) -> &[Decl] {
        self.record(READ_DECLS, 0, 1, "", self.decls_all_digest);
        &self.d
    }

    pub fn mods_all(&self) -> &[Mod] {
        if PLANT.load(Relaxed) != 6 {
            self.record(READ_MODS, 0, 1, "", self.mods_all_digest);
        }
        &self.m
    }

    pub fn order_all(&self) -> &[usize] {
        self.record(READ_ORDER, 0, 0, "", self.order_digest);
        &self.order
    }

    pub fn statics_all(&self) -> &[usize] {
        self.record(READ_STATICS, 0, 0, "", self.statics_digest);
        &self.statics
    }

    pub fn fnvalues_all(&self) -> &[FnValue] {
        if PLANT.load(Relaxed) != 5 {
            self.record(READ_FNVALUES, 0, 0, "", self.fnvalues_digest);
        }
        &self.fnvalues
    }

    pub fn implconst_all(&self) -> &[(Str, Str, Ex, usize)] {
        if PLANT.load(Relaxed) != 3 {
            self.record(READ_IMPL, 0, 0, "", self.implconst_digest);
        }
        &self.implconst
    }

    pub fn methods_len(&self) -> usize {
        self.methods.len()
    }

    /// The float facts of a declaration, written down.
    pub fn floats_at(&self, i: usize) -> (bool, bool) {
        self.record(READ_FLOATS, i as u64, 0, "", self.floats_digest[i]);
        self.floats[i]
    }

    /// Whether a body calls this declaration, written down.
    pub fn called_at(&self, i: usize) -> bool {
        if PLANT.load(Relaxed) != 4 {
            self.record(READ_CALLED, i as u64, 0, "", self.called_digest[i]);
        }
        self.called.get(i).copied().unwrap_or(false)
    }

    /// The index of the core module, written down.
    pub fn core_idx(&self) -> usize {
        if PLANT.load(Relaxed) != 6 {
            self.record(READ_COREIDX, 0, 0, "", self.mods_digest.get(self.core).copied().unwrap_or([0; 32]));
        }
        self.core
    }

    /// What a name means in a module, written down with what it was found to mean.
    pub fn find(&self, m: usize, n: &str) -> Option<Ent> {
        let r = self.find_raw(m, n);
        if !self.active() || PLANT.load(Relaxed) == 2 {
            return r;
        }
        if !self.recorded(READ_FIND, m as u64, 0, n) {
            let digest = self.ent_digest(r);
            self.record(READ_FIND, m as u64, 0, n, digest);
        }
        r
    }

    /// The method of a value of this type: the module of its declaration decides, not its name alone.
    /// A type without a declaration (a number, a slice) is looked for in the core.
    pub fn method(&self, t: &Ty, n: &str) -> Option<usize> {
        let (m, o) = match tdecl(t) {
            Some(i) => (self.d(i).m, ntype(t).split('@').next().unwrap_or("").to_string()),
            None => (self.core_idx(), if matches!(&**t, Tk::S(_)) { "slice".into() } else { ntype(t).into() }),
        };
        let r = self.method_raw(m, &o, n);
        if r.is_none() && o == "driver" {
            // A driver stands for its device: `driver[Console].write` is
            // the `write` of Console.
            if let Some(inner) = targs(t).first() {
                return self.method(inner, n);
            }
        }
        if !self.active() {
            return r;
        }
        let name = format!("{o}\u{1}{n}");
        if !self.recorded(READ_METHOD, m as u64, 0, &name) {
            let digest = self.decl_opt_digest(r);
            self.record(READ_METHOD, m as u64, 0, &name, digest);
        }
        r
    }

    /// The declaration of a name in the core module, written down.
    pub fn core(&self, n: &str) -> Option<usize> {
        let r = self.m[self.core].d.get(n).copied();
        if !self.active() {
            return r;
        }
        if !self.recorded(READ_CORE, 0, 0, n) {
            let digest = self.decl_opt_digest(r);
            self.record(READ_CORE, 0, 0, n, digest);
        }
        r
    }

    /// The expression a length or argument text stands for, if the text has any.
    pub fn text_of(&self, s: &str) -> Option<Option<Ex>> {
        let r = self.texts.get(s).cloned();
        if !self.active() {
            return r;
        }
        if !self.recorded(READ_TEXT, 0, 0, s) {
            let digest = match self.texts_digest.get(s) {
                Some(d) => *d,
                None => digest_text(&r),
            };
            self.record(READ_TEXT, 0, 0, s, digest);
        }
        r
    }

    /// The module of a name, written down.
    pub fn mod_by_name(&self, n: &str) -> Option<usize> {
        let r = self.mod_name_raw(n);
        if !self.active() || PLANT.load(Relaxed) == 6 {
            return r;
        }
        if !self.recorded(READ_MODNAME, 0, 0, n) {
            let digest = self.mod_opt_digest(r);
            self.record(READ_MODNAME, 0, 0, n, digest);
        }
        r
    }

    /// The first declaration of a name in a named module, written down.
    #[allow(dead_code)]
    pub fn decl_search(&self, name: &str, module: &str) -> Option<usize> {
        let r = self.decl_search_raw(name, module);
        if !self.active() {
            return r;
        }
        let key = format!("{module}\u{1}{name}");
        if !self.recorded(READ_DECLSEARCH, 0, 0, &key) {
            let digest = self.decl_opt_digest(r);
            self.record(READ_DECLSEARCH, 0, 0, &key, digest);
        }
        r
    }

    /// The digest of a declaration, read through the accessor like any other.
    pub fn decl_digest_of(&self, i: usize) -> [u8; 32] {
        let _ = self.d(i);
        self.decls_digest[i]
    }

    pub fn full(&self, d: usize) -> String {
        let d = self.d(d);
        if d.owner.is_empty() {
            d.name.to_string()
        } else {
            format!("{}.{}", d.owner, d.name)
        }
    }

    /// The digest a read of these questions now finds. Lookups that walk the program
    /// (a name, a method, a module) are asked once per run and shared between the
    /// threads: the same question in the same program finds the same digest.
    pub(crate) fn probe(&self, r: &Read) -> [u8; 32] {
        if matches!(r.kind, READ_FIND | READ_METHOD | READ_CORE | READ_MODNAME | READ_DECLSEARCH) {
            let key = (r.kind, r.a, r.b, r.name.clone());
            if let Some(d) = self.probe_cache.lock().expect("probe cache").get(&key) {
                return *d;
            }
            let d = self.probe_raw(r);
            self.probe_cache.lock().expect("probe cache").insert(key, d);
            return d;
        }
        self.probe_raw(r)
    }

    fn probe_raw(&self, r: &Read) -> [u8; 32] {
        match r.kind {
            READ_DECL => self.decls_digest.get(r.a as usize).copied().unwrap_or([0; 32]),
            READ_MOD => self.mods_digest.get(r.a as usize).copied().unwrap_or([0; 32]),
            READ_FIND => self.ent_digest(self.find_probe(r.a as usize, &r.name)),
            READ_METHOD => {
                let (o, n) = pair_read(&r.name);
                self.decl_opt_digest(self.method_raw(r.a as usize, o, n))
            }
            READ_CORE => self.decl_opt_digest(self.m.get(self.core).and_then(|c| c.d.get(r.name.as_str()).copied())),
            READ_TEXT => match self.texts_digest.get(r.name.as_str()) {
                Some(d) => *d,
                None => digest_text(&self.texts.get(r.name.as_str()).cloned()),
            },
            READ_IMPL => self.implconst_digest,
            READ_DECLS => {
                if r.b == 0 {
                    len_digest(self.d.len())
                } else {
                    self.decls_all_digest
                }
            }
            READ_MODS => {
                if r.b == 0 {
                    len_digest(self.m.len())
                } else {
                    self.mods_all_digest
                }
            }
            READ_MODNAME => self.mod_opt_digest(self.mod_name_raw(&r.name)),
            READ_DECLSEARCH => {
                let (module, name) = pair_read(&r.name);
                self.decl_opt_digest(self.decl_search_raw(name, module))
            }
            READ_ORDER => self.order_digest,
            READ_STATICS => self.statics_digest,
            READ_FNVALUES => self.fnvalues_digest,
            READ_FLOATS => self.floats_digest.get(r.a as usize).copied().unwrap_or([0; 32]),
            READ_CALLED => self.called_digest.get(r.a as usize).copied().unwrap_or([0; 32]),
            READ_COREIDX => self.mods_digest.get(self.core).copied().unwrap_or([0; 32]),
            _ => [0; 32],
        }
    }

    /// Whether every read of a stored run finds the same digest in this program.
    pub fn verify_reads(&self, reads: &[Read]) -> bool {
        reads.iter().all(|r| self.probe(r) == r.digest)
    }
}
// ---- types
pub fn named(n: &str) -> Ty {
    Arc::new(Tk::N(n.into(), vec![], None, None))
}
pub fn is_int(n: &str) -> bool {
    n == "usize"
        || n == "isize"
        || (n.len() >= 2 && (n.starts_with('u') || n.starts_with('i')))
            && n[1..].parse::<u32>().map_or(false, |k| (1..=128).contains(&k) && n.as_bytes()[1] != b'0')
}
pub fn is_float(n: &str) -> bool {
    matches!(n, "f16" | "bf16" | "f32" | "f64" | "f8" | "f8_wide" | "flushed")
}
pub fn width(n: &str) -> usize {
    if n == "usize" || n == "isize" || n.len() < 2 {
        64
    } else {
        n[1..].parse().unwrap_or(64)
    }
}
pub fn ntype(t: &Ty) -> &str {
    if let Tk::N(n, ..) = &**t {
        n
    } else {
        ""
    }
}
pub fn targs(t: &Ty) -> &[Ty] {
    if let Tk::N(_, a, ..) = &**t {
        a
    } else {
        &[]
    }
}
pub fn tdecl(t: &Ty) -> Option<usize> {
    if let Tk::N(_, _, d, _) = &**t {
        *d
    } else {
        None
    }
}
pub fn int_of(t: &Option<Ty>) -> Option<Str> {
    if let Some(t) = t {
        if let Tk::N(n, ..) = &**t {
            if is_int(n) {
                return Some(n.clone());
            }
        }
    }
    None
}
pub fn deref(t: &Ty) -> Ty {
    let mut t = t.clone();
    while let Tk::R(_, x) = &*t {
        let x = x.clone();
        t = x;
    }
    t
}
pub fn plain(t: &Ty) -> Ty {
    if let Tk::N(n, a, d, Some(_)) = &**t {
        Arc::new(Tk::N(n.clone(), a.clone(), *d, None))
    } else {
        t.clone()
    }
}
pub fn show(t: &Ty) -> String {
    match &**t {
        Tk::N(n, a, ..) => {
            if a.is_empty() {
                n.to_string()
            } else {
                format!("{n}[{}]", a.iter().map(show).collect::<Vec<_>>().join(", "))
            }
        }
        Tk::R(m, x) => format!("&{}{}{}", m, if m.is_empty() { "" } else { " " }, show(x)),
        Tk::S(x) => format!("[]{}", show(x)),
        Tk::A(n, x) => format!("[{n}]{}", show(x)),
        Tk::C(s) | Tk::G(s) => s.to_string(),
        Tk::Tup(v) => {
            format!("({})", v.iter().map(|(n, x)| format!("{n}: {}", show(x))).collect::<Vec<_>>().join(", "))
        }
        Tk::D(x) => format!("dyn {}", show(x)),
        Tk::Any => "any".into(),
        Tk::Lit => "int".into(),
        Tk::X(_, s) => s.to_string(),
    }
}
pub type Bind = HashMap<Str, Ty>;
impl Prog {
    /// The type a generic name stands for in these bindings: directly, through
    /// `Self`, or through the arguments of a bound type whose declaration
    /// carries the name among its parameters (the receiver's type at a call).
    fn bound_ty(&self, b: &Bind, h: &str) -> Option<Ty> {
        if let Some(t) = b.get(h) {
            return Some(t.clone());
        }
        for t in b.values() {
            let t = deref(t);
            let Some(sd) = tdecl(&t) else { continue };
            if let Some(idx) = self.d(sd).gens.iter().position(|(g, _)| &**g == h) {
                if let Some(a) = targs(&t).get(idx) {
                    return Some(a.clone());
                }
            }
        }
        None
    }

    fn assoc(&self, n: &Str, b: &Bind) -> Str {
        // One implemented constant `T.K`, by the bound type.
        if !n.starts_with('.') && n.matches('.').count() == 1 {
            let (h, c) = n.split_once('.').expect("one point");
            if c.bytes().all(|x| x.is_ascii_alphanumeric() || x == b'_') && !c.is_empty() {
                if let Some(t) = self.bound_ty(b, h) {
                    let t = &t;
                    let m = tdecl(t).map_or(self.core_idx(), |i| self.d(i).m);
                    if PLANT.load(Relaxed) != 3 {
                        self.record(READ_IMPL, 0, 0, "", self.implconst_digest);
                    }
                    for (tn, k, e, md) in &self.implconst {
                        if **tn == *ntype(t) && *md == m && **k == *c {
                            if let K::Lit(_, v, _) = &e.k {
                                return v.clone();
                            }
                            return n.clone();
                        }
                    }
                }
            }
        }
        // A length that computes with implemented constants, `A.KEY + 8`: every
        // `T.K` in it that the bindings decide is replaced by its number, and
        // what is then only numbers is counted out; anything else stays as written.
        let bytes = n.as_bytes();
        let word = |at: usize| -> (usize, usize) {
            let mut e = at;
            while e < bytes.len() && (bytes[e].is_ascii_alphanumeric() || bytes[e] == b'_') {
                e += 1;
            }
            (at, e)
        };
        let mut out: Vec<u8> = vec![];
        let mut changed = false;
        let mut i = 0;
        while i < bytes.len() {
            let c = bytes[i];
            let head_ok = c.is_ascii_alphabetic() || c == b'_';
            let before_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_' || bytes[i - 1] == b'.');
            if head_ok && before_ok {
                let (hs, he) = word(i);
                if he < bytes.len() && bytes[he] == b'.' && he + 1 < bytes.len() && (bytes[he + 1].is_ascii_alphabetic() || bytes[he + 1] == b'_') {
                    let (cs, ce) = word(he + 1);
                    let after_ok = ce >= bytes.len() || !(bytes[ce].is_ascii_alphanumeric() || bytes[ce] == b'_' || bytes[ce] == b'.');
                    if after_ok {
                        let (h, k) = (&n[hs..he], &n[cs..ce]);
                        if let Some(t) = self.bound_ty(b, h) {
                            let t = &t;
                            let m = tdecl(t).map_or(self.core_idx(), |x| self.d(x).m);
                            if PLANT.load(Relaxed) != 3 {
                                self.record(READ_IMPL, 0, 0, "", self.implconst_digest);
                            }
                            let found = self.implconst.iter().find_map(|(tn, kk, e, md)| {
                                if **tn == *ntype(t) && *md == m && &**kk == k {
                                    if let K::Lit(_, v, _) = &e.k {
                                        return v.replace('_', "").parse::<i128>().ok();
                                    }
                                }
                                None
                            });
                            if let Some(v) = found {
                                out.extend(format!("({v})").as_bytes());
                                changed = true;
                                i = ce;
                                continue;
                            }
                        }
                    }
                }
            }
            out.push(c);
            i += 1;
        }
        if changed {
            if let Some(v) = const_expr(&out) {
                if v >= 0 {
                    return v.to_string().into();
                }
            }
        }
        n.clone()
    }
    pub fn subst(&self, t: &Ty, b: &Bind) -> Ty {
        if b.is_empty() {
            return t.clone();
        }
        let s = |x: &Ty| self.subst(x, b);
        match &**t {
            Tk::G(n) => b.get(n).cloned().unwrap_or_else(|| t.clone()),
            Tk::N(n, ..) if &**n == "Self" && b.contains_key("Self") => b["Self"].clone(),
            Tk::N(n, a, d, Some(r)) => {
                let mut v: Vec<(Str, Option<Ty>)> = b.iter().map(|(k, x)| (k.clone(), Some(x.clone()))).collect();
                for (k, x) in &r.bnd {
                    v.retain(|y| y.0 != *k);
                    v.push((k.clone(), x.as_ref().map(s)));
                }
                Arc::new(Tk::N(
                    n.clone(),
                    a.clone(),
                    *d,
                    Some(Arc::new(Rt { lo: r.lo.clone(), op: r.op.clone(), hi: r.hi.clone(), m: r.m, bnd: v })),
                ))
            }
            Tk::N(n, a, ..) if &**n == "texel" && !a.is_empty() => {
                let q = s(&a[0]);
                let x = show(&q);
                if !x.starts_with('.') {
                    return Arc::new(Tk::N(n.clone(), vec![q], None, None));
                }
                let c = named(if x.contains("_uint") {
                    "u32"
                } else if x.contains("_int") {
                    "i32"
                } else {
                    "f32"
                });
                let h: String = x[1..].chars().take_while(|c| c.is_ascii_alphabetic()).collect();
                let k = match &*h {
                    "r" | "d" => 1,
                    "rg" => 2,
                    _ => 4,
                };
                if k == 1 {
                    c
                } else {
                    Arc::new(Tk::N("vec".into(), vec![c, Arc::new(Tk::C(k.to_string().into()))], None, None))
                }
            }
            Tk::N(n, a, ..) if &**n == "bits_of" && !a.is_empty() => {
                let x = show(&s(&a[0]));
                match x.parse::<u32>() {
                    Ok(k) if k <= 128 => {
                        named(&format!("u{}", [8, 16, 32, 64, 128].iter().find(|w| **w >= k).expect("128")))
                    }
                    _ => t.clone(),
                }
            }
            Tk::N(n, a, d, None) => Arc::new(Tk::N(n.clone(), a.iter().map(s).collect(), *d, None)),
            Tk::R(m, x) => Arc::new(Tk::R(m.clone(), s(x))),
            Tk::S(x) => Arc::new(Tk::S(s(x))),
            Tk::D(x) => Arc::new(Tk::D(s(x))),
            Tk::A(n, x) => {
                let n = b.get(n).map(|t| show(t).into()).unwrap_or_else(|| n.clone());
                Arc::new(Tk::A(self.assoc(&n, b), s(x)))
            }
            Tk::Tup(v) => Arc::new(Tk::Tup(v.iter().map(|(n, x)| (n.clone(), s(x))).collect())),
            Tk::C(n) => b.get(n).cloned().unwrap_or_else(|| Arc::new(Tk::C(self.assoc(n, b)))),
            _ => t.clone(),
        }
    }
    /// binds the generic names of p by the type a, as far as they are free
    pub fn unify(&self, p: &Ty, a: &Ty, b: &mut Bind) {
        match (&**p, &**a) {
            (Tk::Any, _) | (_, Tk::Any) => {}
            (Tk::G(n), Tk::Lit) => {
                b.entry(n.clone()).or_insert_with(|| a.clone());
            }
            (Tk::G(n), _) => {
                if b.get(n).map_or(true, |x| **x == Tk::Lit) {
                    b.insert(n.clone(), a.clone());
                }
            }
            (Tk::R(_, x), Tk::R(_, y)) => {
                if let (Tk::S(x), Tk::A(_, y)) = (&**x, &**y) {
                    return self.unify(x, y, b);
                }
                if matches!(ntype(y), "own" | "lent" | "common") && ntype(x) != ntype(y) && !matches!(**x, Tk::G(_)) {
                    return self.unify(x, &targs(y)[0].clone(), b);
                }
                self.unify(x, y, b)
            }
            (Tk::S(x), Tk::S(y)) | (Tk::D(x), Tk::D(y)) => self.unify(x, y, b),
            (Tk::A(n, x), Tk::A(m, y)) => {
                if n.starts_with(|c: char| c.is_ascii_uppercase()) {
                    b.entry(n.clone()).or_insert_with(|| Arc::new(Tk::C(m.clone())));
                }
                self.unify(x, y, b)
            }
            (Tk::N(n, x, ..), Tk::N(m, y, ..)) => {
                if n == m {
                    for (p, q) in x.iter().zip(y) {
                        self.unify(p, q, b);
                    }
                } else if matches!(&**n, "le" | "be" | "inverted" | "smooth" | "flat" | "vec" | "tile") && !x.is_empty()
                {
                    self.unify(&x[0], a, b)
                } else if matches!(&**m, "le" | "be" | "inverted" | "smooth" | "flat") {
                    self.unify(p, &y[0], b)
                }
            }
            _ => {}
        }
    }
}
/// A whole number written with `+ - * / %`, parentheses and unary `-`, counted out;
/// anything else is not a number here.
fn const_expr(bytes: &[u8]) -> Option<i128> {
    struct P<'a> {
        b: &'a [u8],
        at: usize,
    }
    impl P<'_> {
        fn ws(&mut self) {
            while self.at < self.b.len() && self.b[self.at] == b' ' {
                self.at += 1;
            }
        }
        fn expr(&mut self) -> Option<i128> {
            let mut v = self.term()?;
            loop {
                self.ws();
                match self.b.get(self.at) {
                    Some(b'+') => {
                        self.at += 1;
                        v = v.checked_add(self.term()?)?;
                    }
                    Some(b'-') => {
                        self.at += 1;
                        v = v.checked_sub(self.term()?)?;
                    }
                    _ => return Some(v),
                }
            }
        }
        fn term(&mut self) -> Option<i128> {
            let mut v = self.factor()?;
            loop {
                self.ws();
                match self.b.get(self.at) {
                    Some(b'*') => {
                        self.at += 1;
                        v = v.checked_mul(self.factor()?)?;
                    }
                    Some(b'/') => {
                        self.at += 1;
                        v = v.checked_div(self.factor()?)?;
                    }
                    Some(b'%') => {
                        self.at += 1;
                        v = v.checked_rem(self.factor()?)?;
                    }
                    _ => return Some(v),
                }
            }
        }
        fn factor(&mut self) -> Option<i128> {
            self.ws();
            match self.b.get(self.at) {
                Some(b'-') => {
                    self.at += 1;
                    self.factor()?.checked_neg()
                }
                Some(b'(') => {
                    self.at += 1;
                    let v = self.expr()?;
                    self.ws();
                    if self.b.get(self.at) == Some(&b')') {
                        self.at += 1;
                        Some(v)
                    } else {
                        None
                    }
                }
                Some(c) if c.is_ascii_digit() => {
                    let mut e = self.at;
                    while e < self.b.len() && (self.b[e].is_ascii_digit() || self.b[e] == b'_') {
                        e += 1;
                    }
                    let v = std::str::from_utf8(&self.b[self.at..e]).ok()?.replace('_', "").parse::<i128>().ok()?;
                    self.at = e;
                    Some(v)
                }
                _ => None,
            }
        }
    }
    let mut p = P { b: bytes, at: 0 };
    let v = p.expr()?;
    p.ws();
    (p.at == bytes.len()).then_some(v)
}

pub fn has_g(t: &Ty) -> bool {
    match &**t {
        Tk::G(_) => true,
        Tk::N(_, a, ..) => a.iter().any(has_g),
        Tk::R(_, x) | Tk::S(x) | Tk::D(x) | Tk::A(_, x) => has_g(x),
        Tk::Tup(v) => v.iter().any(|x| has_g(&x.1)),
        _ => false,
    }
}
// ---- the digests of declarations, modules and what stands behind a text

/// The digest of a count alone: how many declarations or modules there are.
fn len_digest(n: usize) -> [u8; 32] {
    dig(|h| {
        h.update(b"gab-len-v1");
        hu(h, n as u64);
    })
}

fn dig(f: impl FnOnce(&mut Sha256)) -> [u8; 32] {
    let mut h = Sha256::new();
    f(&mut h);
    h.finish()
}

fn hs(h: &mut Sha256, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hu(h: &mut Sha256, x: u64) {
    h.update(&x.to_le_bytes());
}

fn hb(h: &mut Sha256, x: bool) {
    h.update(&[u8::from(x)]);
}

fn hopt(h: &mut Sha256, x: Option<usize>) {
    match x {
        Some(i) => {
            h.update(b"S");
            hu(h, i as u64);
        }
        None => h.update(b"-"),
    }
}

fn ht(h: &mut Sha256, t: &Ty) {
    match &**t {
        Tk::N(n, a, d, r) => {
            h.update(b"N");
            hs(h, n);
            hu(h, a.len() as u64);
            for x in a {
                ht(h, x);
            }
            hopt(h, *d);
            match r {
                Some(r) => {
                    h.update(b"R");
                    he(h, &r.lo);
                    hs(h, &r.op);
                    he(h, &r.hi);
                    hu(h, r.m as u64);
                    hu(h, r.bnd.len() as u64);
                    for (k, v) in &r.bnd {
                        hs(h, k);
                        match v {
                            Some(v) => {
                                h.update(b"S");
                                ht(h, v);
                            }
                            None => h.update(b"-"),
                        }
                    }
                }
                None => h.update(b"-"),
            }
        }
        Tk::R(m, x) => {
            h.update(b"R");
            hs(h, m);
            ht(h, x);
        }
        Tk::S(x) => {
            h.update(b"S");
            ht(h, x);
        }
        Tk::A(n, x) => {
            h.update(b"A");
            hs(h, n);
            ht(h, x);
        }
        Tk::G(n) => {
            h.update(b"G");
            hs(h, n);
        }
        Tk::C(n) => {
            h.update(b"C");
            hs(h, n);
        }
        Tk::Tup(v) => {
            h.update(b"T");
            hu(h, v.len() as u64);
            for (n, x) in v {
                hs(h, n);
                ht(h, x);
            }
        }
        Tk::D(x) => {
            h.update(b"D");
            ht(h, x);
        }
        Tk::Any => h.update(b"?"),
        Tk::Lit => h.update(b"L"),
        Tk::X(a, b) => {
            h.update(b"X");
            hs(h, a);
            hs(h, b);
        }
    }
}

fn hty(h: &mut Sha256, t: &Option<Ty>) {
    match t {
        Some(t) => {
            h.update(b"S");
            ht(h, t);
        }
        None => h.update(b"-"),
    }
}

fn hex_opt(h: &mut Sha256, t: &Option<Ex>) {
    match t {
        Some(t) => {
            h.update(b"S");
            he(h, t);
        }
        None => h.update(b"-"),
    }
}

fn hbd(h: &mut Sha256, b: &Bd) {
    match b {
        Bd::V(n) => {
            h.update(b"V");
            hs(h, n);
        }
        Bd::Skip => h.update(b"-"),
        Bd::Tup(v) => {
            h.update(b"T");
            hu(h, v.len() as u64);
            for x in v {
                hbd(h, x);
            }
        }
    }
}

fn hend(h: &mut Sha256, e: &End) {
    match e {
        End::None => h.update(b"-"),
        End::Val(x) => {
            h.update(b"V");
            he(h, x);
        }
        End::Block(n, b) => {
            h.update(b"B");
            match n {
                Some(n) => {
                    h.update(b"S");
                    hs(h, n);
                }
                None => h.update(b"-"),
            }
            hblk(h, b);
        }
    }
}

fn hblk(h: &mut Sha256, b: &Blk) {
    hu(h, b.len() as u64);
    for s in b.iter() {
        hu(h, s.l as u64);
        hsk(h, &s.k);
    }
}

fn hsk(h: &mut Sha256, k: &Sk) {
    match k {
        Sk::Let(b, t, v, e) => {
            h.update(b"Let");
            hbd(h, b);
            hty(h, t);
            hex_opt(h, v);
            hend(h, e);
        }
        Sk::Assign(p, op, v, e) => {
            h.update(b"Assign");
            he(h, p);
            hs(h, op);
            he(h, v);
            hend(h, e);
        }
        Sk::Expr(x, e) => {
            h.update(b"Expr");
            he(h, x);
            hend(h, e);
        }
        Sk::Assert(x) => {
            h.update(b"Assert");
            he(h, x);
        }
        Sk::Defer(b, on_error) => {
            h.update(b"Defer");
            hb(h, *on_error);
            hblk(h, b);
        }
        Sk::Block(b) => {
            h.update(b"Block");
            hblk(h, b);
        }
        Sk::Return(v, e, err, parts) => {
            h.update(b"Return");
            hex_opt(h, v);
            hend(h, e);
            hex_opt(h, err);
            match parts {
                Some(parts) => {
                    h.update(b"S");
                    hu(h, parts.len() as u64);
                    for (n, x) in parts {
                        hs(h, n);
                        he(h, x);
                    }
                }
                None => h.update(b"-"),
            }
        }
        Sk::Break(l) | Sk::Continue(l) => {
            h.update(b"Jump");
            match l {
                Some(l) => {
                    h.update(b"S");
                    hs(h, l);
                }
                None => h.update(b"-"),
            }
        }
        Sk::If(c, a, e) | Sk::When(c, a, e) => {
            h.update(b"If");
            he(h, c);
            hblk(h, a);
            match e {
                Some(e) => {
                    h.update(b"S");
                    hblk(h, e);
                }
                None => h.update(b"-"),
            }
        }
        Sk::Match(x, arms) => {
            h.update(b"Match");
            he(h, x);
            hu(h, arms.len() as u64);
            for (pats, b) in arms {
                hu(h, pats.len() as u64);
                for p in pats {
                    match p {
                        Pat::Any => h.update(b"A"),
                        Pat::Val(es) => {
                            h.update(b"V");
                            hu(h, es.len() as u64);
                            for e in es {
                                he(h, e);
                            }
                        }
                        Pat::Case(n, parts) => {
                            h.update(b"C");
                            hs(h, n);
                            hu(h, parts.len() as u64);
                            for (name, bd) in parts {
                                match name {
                                    Some(name) => {
                                        h.update(b"S");
                                        hs(h, name);
                                    }
                                    None => h.update(b"-"),
                                }
                                hbd(h, bd);
                            }
                        }
                    }
                }
                hblk(h, b);
            }
        }
        Sk::With(g, b, e) => {
            h.update(b"With");
            hu(h, g.len() as u64);
            for (n, x) in g {
                match n {
                    Some(n) => {
                        h.update(b"S");
                        hs(h, n);
                    }
                    None => h.update(b"-"),
                }
                he(h, x);
            }
            hblk(h, b);
            match e {
                Some(e) => {
                    h.update(b"S");
                    hblk(h, e);
                }
                None => h.update(b"-"),
            }
        }
        Sk::Loop(l) => {
            h.update(b"Loop");
            hs(h, &l.kind);
            match &l.label {
                Some(n) => {
                    h.update(b"S");
                    hs(h, n);
                }
                None => h.update(b"-"),
            }
            hu(h, l.cl.len() as u64);
            for (k, x) in &l.cl {
                hs(h, k);
                he(h, x);
            }
            hblk(h, &l.b);
            match &l.e {
                Some(e) => {
                    h.update(b"S");
                    hblk(h, e);
                }
                None => h.update(b"-"),
            }
            hex_opt(h, &l.c);
            match &l.v {
                Some(v) => {
                    h.update(b"S");
                    hbd(h, v);
                }
                None => h.update(b"-"),
            }
            match &l.n {
                Some(n) => {
                    h.update(b"S");
                    hs(h, n);
                }
                None => h.update(b"-"),
            }
            hex_opt(h, &l.src);
            hty(h, &l.each);
            hb(h, l.down);
            hu(h, match l.meets {
                Meets::None => 0,
                Meets::Jobs => 1,
                Meets::Lanes => 2,
                Meets::Workers => 3,
            });
        }
    }
}

fn he(h: &mut Sha256, e: &Ex) {
    h.update(b"E");
    match &e.k {
        K::Lit(kind, text, len) => {
            h.update(b"Lit");
            hs(h, kind);
            hs(h, text);
            hu(h, *len as u64);
        }
        K::Id(n) | K::Dot(n) => {
            h.update(b"Id");
            hs(h, n);
        }
        K::Uninit => h.update(b"Uninit"),
        K::Arr(xs) => {
            h.update(b"Arr");
            hu(h, xs.len() as u64);
            for x in xs {
                he(h, x);
            }
        }
        K::Rep(a, b) => {
            h.update(b"Rep");
            he(h, a);
            he(h, b);
        }
        K::Un(op, a) => {
            h.update(b"Un");
            hs(h, op);
            he(h, a);
        }
        K::As(a, t) => {
            h.update(b"As");
            he(h, a);
            hs(h, t);
        }
        K::Bin(op, a, b) => {
            h.update(b"Bin");
            hs(h, op);
            he(h, a);
            he(h, b);
        }
        K::Rng(op, a, b) => {
            h.update(b"Rng");
            hs(h, op);
            he(h, a);
            he(h, b);
        }
        K::Gen(a, ts) => {
            h.update(b"Gen");
            he(h, a);
            hu(h, ts.len() as u64);
            for t in ts {
                hty(h, t);
            }
        }
        K::Fld(a, n) => {
            h.update(b"Fld");
            he(h, a);
            hs(h, n);
        }
        K::Idx(a, b) => {
            h.update(b"Idx");
            he(h, a);
            he(h, b);
        }
        K::Idxn(a, xs) => {
            h.update(b"Idxn");
            he(h, a);
            hu(h, xs.len() as u64);
            for x in xs {
                he(h, x);
            }
        }
        K::Quant(all, names, a, b) => {
            h.update(b"Quant");
            hb(h, *all);
            hu(h, names.len() as u64);
            for n in names {
                hs(h, n);
            }
            he(h, a);
            he(h, b);
        }
        K::Sum(n, a, b) => {
            h.update(b"Sum");
            hs(h, n);
            he(h, a);
            he(h, b);
        }
        K::Orelse(a, b) => {
            h.update(b"Orelse");
            he(h, a);
            he(h, b);
        }
        K::Try(a) => {
            h.update(b"Try");
            he(h, a);
        }
        K::Lend(a, b, c) => {
            h.update(b"Lend");
            he(h, a);
            he(h, b);
            he(h, c);
        }
        K::Call(c) => {
            h.update(b"Call");
            he(h, &c.f);
            hu(h, c.a.len() as u64);
            for (n, x) in &c.a {
                match n {
                    Some(n) => {
                        h.update(b"S");
                        hs(h, n);
                    }
                    None => h.update(b"-"),
                }
                he(h, x);
            }
            hopt(h, c.fun);
            hopt(h, c.ctor);
            hex_opt(h, &c.recv);
            match &c.drv {
                Some(n) => {
                    h.update(b"S");
                    hs(h, n);
                }
                None => h.update(b"-"),
            }
            hty(h, &c.failt);
            hb(h, c.never);
            let mut bnd: Vec<(&Str, &Ty)> = c.b.iter().map(|(k, v)| (k, v)).collect();
            bnd.sort_by(|x, y| x.0.cmp(y.0));
            hu(h, bnd.len() as u64);
            for (k, v) in bnd {
                hs(h, k);
                ht(h, v);
            }
        }
    }
    hu(h, e.l as u64);
    hty(h, &e.ty);
    hu(h, e.steps as u64);
}

/// The digest of one declaration: everything of it the walk can read, place included.
fn decl_digest(d: &Decl) -> [u8; 32] {
    dig(|h| {
        h.update(b"gab-decl-v1");
        hs(h, &d.kind);
        hu(h, d.m as u64);
        hs(h, &d.name);
        hs(h, &d.owner);
        hu(h, d.gens.len() as u64);
        for (g, bounds) in &d.gens {
            hs(h, g);
            hu(h, bounds.len() as u64);
            for x in bounds {
                hs(h, x);
            }
        }
        hu(h, d.attrs.len() as u64);
        for x in &d.attrs {
            hs(h, x);
        }
        hu(h, d.from.len() as u64);
        for x in &d.from {
            hs(h, x);
        }
        hu(h, d.takes.len() as u64);
        for x in &d.takes {
            hs(h, x);
        }
        hb(h, d.public);
        hs(h, &d.at.0);
        hu(h, d.at.1 as u64);
        hu(h, d.line as u64);
        match &d.sig {
            Some((params, result, error)) => {
                h.update(b"S");
                hu(h, params.len() as u64);
                for (n, t) in params {
                    hs(h, n);
                    ht(h, t);
                }
                ht(h, result);
                hty(h, error);
            }
            None => h.update(b"-"),
        }
        hu(h, d.cl.len() as u64);
        for (k, x) in &d.cl {
            hs(h, k);
            he(h, x);
        }
        match &d.body {
            Some(b) => {
                h.update(b"B");
                hblk(h, b);
            }
            None => h.update(b"-"),
        }
        hex_opt(h, &d.on);
        hu(h, d.uses.len() as u64);
        for a in &d.uses {
            hs(h, a);
        }
        hopt(h, d.imp);
        hb(h, d.waits);
        hb(h, d.std);
        hu(h, d.fns.len() as u64);
        for (n, i) in &d.fns {
            hs(h, n);
            hu(h, *i as u64);
        }
        hu(h, d.fields.len() as u64);
        for (n, t) in &d.fields {
            hs(h, n);
            ht(h, t);
        }
        hu(h, d.cases.len() as u64);
        for (n, fs) in &d.cases {
            hs(h, n);
            hu(h, fs.len() as u64);
            for (fn_, t) in fs {
                hs(h, fn_);
                ht(h, t);
            }
        }
        hu(h, d.codes.len() as u64);
        for x in &d.codes {
            h.update(&x.to_le_bytes());
        }
        match d.open {
            Some(x) => {
                h.update(b"S");
                hu(h, x as u64);
            }
            None => h.update(b"-"),
        }
        match d.stated {
            Some(x) => {
                h.update(b"S");
                hu(h, x as u64);
            }
            None => h.update(b"-"),
        }
        hu(h, d.inv.len() as u64);
        for x in &d.inv {
            he(h, x);
        }
        match d.last {
            Some(x) => {
                h.update(b"S");
                hu(h, x as u64);
            }
            None => h.update(b"-"),
        }
        hty(h, &d.ty);
        hex_opt(h, &d.val);
    })
}

/// The digest of one module: its name, its policy as the typed program knows it, and its maps.
fn mod_digest(m: &Mod) -> [u8; 32] {
    dig(|h| {
        h.update(b"gab-mod-v1");
        hs(h, &m.name);
        hb(h, m.std);
        for o in [m.steps, m.size, m.whole] {
            match o {
                Some(x) => {
                    h.update(b"S");
                    hu(h, x as u64);
                }
                None => h.update(b"-"),
            }
        }
        let mut d: Vec<(&Str, &usize)> = m.d.iter().map(|(k, v)| (k, v)).collect();
        d.sort_by(|x, y| x.0.cmp(y.0));
        hu(h, d.len() as u64);
        for (k, v) in d {
            hs(h, k);
            hu(h, *v as u64);
        }
        let mut n: Vec<(&Str, &Ent)> = m.names.iter().map(|(k, v)| (k, v)).collect();
        n.sort_by(|x, y| x.0.cmp(y.0));
        hu(h, n.len() as u64);
        for (k, v) in n {
            hs(h, k);
            match v {
                Ent::D(i) => {
                    h.update(b"D");
                    hu(h, *i as u64);
                }
                Ent::M(i) => {
                    h.update(b"M");
                    hu(h, *i as u64);
                }
            }
        }
    })
}

/// The digest of what a text stands for: nothing there, or the expression it parses to.
fn digest_text(r: &Option<Option<Ex>>) -> [u8; 32] {
    dig(|h| {
        h.update(b"gab-text-v1");
        match r {
            None => h.update(b"-"),
            Some(None) => h.update(b"N"),
            Some(Some(x)) => {
                h.update(b"S");
                he(h, x);
            }
        }
    })
}
