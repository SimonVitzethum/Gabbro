//! Names, calls, types, failure, linear values, mutability, uses, matches, returns, waiting under locks.
//! It decides no clause: that is the work of `vc`.
pub mod call;
pub mod derived;
mod effects;
mod twins;
pub mod expr;
pub mod field;
pub mod fun;
pub mod kinds;
pub mod literal;
pub mod load;
pub mod order;
pub mod source;
pub mod stmt;
pub mod system;
pub mod top;
pub mod ty;
pub mod typ;
pub mod unify;

use crate::base::ast::{Args, Body, Ep};
use crate::base::name::{name, Name};
use crate::base::tree::{Np, Reader};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;
use ty::{Bound, Di, Fields, Mi, T};

/// One use of a function: what it does and to what.
pub type Use = (Name, Name);
pub type Uses = BTreeSet<Use>;

#[derive(Clone)]
pub struct Refusal {
    pub file: Name,
    pub line: usize,
    pub name: Name,
    pub text: String,
    /// The checker place that refused (see mutate.rs); 0 when not a listed place.
    pub site: u32,
}

impl PartialEq for Refusal {
    fn eq(&self, o: &Refusal) -> bool {
        self.file == o.file && self.line == o.line && self.name == o.name && self.text == o.text
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{}:{}: {}: {}", self.file, self.line, self.name, self.text)
    }
}

/// A declaration. Its kind is the word of its rule: `fn`, `record`, `static`, `declare`, `role`, ...
#[derive(Clone)]
pub struct Decl {
    pub kind: Name,
    pub m: Mi,
    pub name: Name,
    pub node: Np,
    pub gens: Vec<(Name, Vec<Name>)>,
    pub attrs: Vec<Name>,
    pub public: bool,
    /// Shown with `pub(folder)`: to the modules of its folder and those below it only.
    pub folder_pub: bool,
    /// File, line before the block, line in the block.
    pub at: (Name, usize, usize),
    pub params: Vec<(Name, Np)>,
    pub mutable: BTreeSet<Name>,
    pub result: Option<Np>,
    pub error: Option<Np>,
    pub uses: Vec<Use>,
    pub on: Option<Ep>,
    pub clauses: Vec<(Name, Np)>,
    pub costs: Option<Ep>,
    pub body: Option<Np>,
    pub owner: Option<Name>,
    /// The functions and roles of an interface.
    pub parts: Vec<(Name, Di)>,
    pub interface: Option<Di>,
    pub self_type: Option<T>,
    /// What the implementation gives for the parameters of its interface.
    pub given: Bound,
    pub implements: Option<Di>,
    /// The text of the declaration, taken once after the checking: the passes scan
    /// it instead of walking the parse tree for every scan.
    pub head: Arc<str>,
}

impl Decl {
    /// The text of this declaration, taken after the checking.
    pub fn text(&self) -> &str {
        &self.head
    }
    pub fn has(&self, attribute: &str) -> bool {
        self.attrs.contains(&attribute)
    }
    pub fn part(&self, n: &str) -> Option<Di> {
        self.parts.iter().find(|p| p.0 == n).map(|p| p.1)
    }
    pub fn gen_names(&self) -> Vec<Name> {
        self.gens.iter().map(|g| g.0).collect()
    }
    pub fn is_data(&self) -> bool {
        matches!(self.kind, "record" | "union" | "layout")
    }
}

pub struct Sig {
    pub params: Fields,
    pub result: T,
    pub error: T,
}

/// What is found out about a declaration when it is asked for.
#[derive(Clone, Default)]
pub struct Known {
    pub sig: Option<Arc<Sig>>,
    pub fields: Option<Arc<Fields>>,
    pub uses: Option<Arc<Uses>>,
    /// The uses that stand only before a call that never returns.
    pub fatal: Arc<Uses>,
    pub clauses: Vec<(Name, Ep)>,
    pub body: Option<Arc<Body>>,
    /// Arguments of the interface that a bound of the last call named.
    pub given: Bound,
    /// Locks taken while another is held, as the body names them, where the order
    /// of the two could not be decided there: a call gives them their locks.
    pub nesting: Vec<(Name, Name)>,
    /// Locks the function takes that no caller can name, by type: those of its own locals and of its callees' locals.
    pub own_locks: BTreeSet<Name>,
}

/// What is found out about an expression; the default says nothing.
#[derive(Clone)]
pub struct Info {
    pub ty: T,
    /// The error the expression can fail with.
    pub error: T,
    /// The fields of a register.
    pub register: Option<Arc<Bound>>,
    pub never: bool,
    /// Memory that others may change.
    pub shared: bool,
    pub func: Option<Di>,
    pub bound: Option<Arc<Bound>>,
    pub named: Option<Arc<Bound>>,
    pub receiver: Option<Ep>,
    pub derived: Option<Name>,
    /// Holds linear values.
    pub holds: bool,
    pub ctor: Option<Di>,
    pub guard: bool,
    pub device: Option<Name>,
    pub source_mode: Option<Name>,
    /// The `next` that a `for` over the value calls.
    pub next: Option<Di>,
    /// What a `for` over the value binds in each pass.
    pub each: Option<T>,
    /// The arguments of a record call as checked, with the constants of the fields
    /// it leaves out standing where they belong. The tree itself is not rewritten.
    pub filled: Option<Args>,
}

/// How many expressions a part of `info` has.
const PART: usize = 64;

static BLANK: Info = Info {
    ty: T::Nil,
    error: T::Nil,
    register: None,
    never: false,
    shared: false,
    func: None,
    bound: None,
    named: None,
    receiver: None,
    derived: None,
    holds: false,
    ctor: None,
    guard: false,
    device: None,
    source_mode: None,
    next: None,
    each: None,
    filled: None,
};

#[derive(Clone)]
pub struct Module {
    pub name: Name,
    pub order: Vec<Name>,
    pub d: HashMap<Name, Di>,
    pub uses: Vec<(Name, Vec<Name>, usize)>,
    pub sources: Vec<usize>,
    /// All its text.
    pub text: Arc<String>,
}

impl Module {
    pub fn is_language(&self) -> bool {
        is_language(self.name)
    }
    pub fn is_std(&self) -> bool {
        is_std(self.name)
    }
    pub fn all(&self) -> Vec<Di> {
        self.order.iter().filter_map(|n| self.d.get(n).copied()).collect()
    }
    pub fn uses(&self, n: Name) -> Option<&(Name, Vec<Name>, usize)> {
        self.uses.iter().find(|u| u.0 == n)
    }
}

/// A module of the language: always in reach, its operations known to the compiler.
pub fn is_language(n: Name) -> bool {
    n.starts_with("gabbro.")
}

impl Sem {
    /// Gives back the texts of the sources: no pass after the checking reads them
    /// (the modules keep their joined text, which the passes still scan), and
    /// `rules` counts the words of the sources before they go.
    pub fn drop_texts(&mut self) {
        let mut words: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        for q in self.srcs.iter().filter(|q| !q.std || q.outside) {
            let t = crate::base::rx::rx(r"//.*").replace(&q.text, |_| String::new());
            for w in crate::base::rx::rx(r"\b[a-z_]\w*\b").all(&t) {
                *words.entry(w.g(0).to_string()).or_default() += 1;
            }
        }
        self.words = Arc::new(words);
        self.decls = self
            .decls
            .iter()
            .map(|d| {
                let mut c = (**d).clone();
                c.head = Arc::from(d.node.text().as_str());
                Arc::new(c)
            })
            .collect();
        self.srcs = Arc::new(
            self.srcs
                .iter()
                .map(|q| source::Src { file: q.file, line: q.line, text: String::new(), std: q.std, outside: q.outside })
                .collect(),
        );
    }

    /// Is it the type of a function that a call is given: `f: F` for `[F: Less[T]]`?
    pub fn takes_function(&mut self, d: &Decl, t: &T) -> bool {
        let T::Gen(g) = t else { return false };
        let bounds: Vec<Name> = d.gens.iter().filter(|x| x.0 == *g).flat_map(|x| x.1.clone()).collect();
        bounds.into_iter().any(|b| {
            let head = b.split('[').next().unwrap();
            matches!(head, "function" | "later" | "predicate")
                || self.find_kind(d.m, head, "type").is_some_and(|q| self.is_function_type(q))
        })
    }
}

/// Modules of which the document shows signatures only. Those of the library that it writes out are checked like programs.
pub fn is_std(n: Name) -> bool {
    is_language(n) || n == "std.text"
}

#[derive(Clone, Copy, PartialEq)]
pub enum Named {
    D(Di),
    M(Mi),
}

#[derive(Clone, Default, Debug)]
pub struct Counts {
    pub functions: usize,
    pub calls: usize,
    pub expressions: usize,
}

/// The whole program with everything found out about it. A pass that needs its own answers takes a copy.
#[derive(Clone)]
pub struct Sem {
    /// What is read is owed by the callers of a `pub` function: it names what every caller can name.
    pub facing: bool,
    pub srcs: Arc<Vec<source::Src>>,
    /// How often each word stands in the sources a pass may still scan, counted before
    /// their texts are given back.
    pub words: Arc<HashMap<String, usize>>,
    /// The converted program `vc` reads, made once per state of this `Sem` and shared
    /// between its copies: making it hashes every declaration, which a pass that only
    /// asks about a few conditions (the halving loops) should not pay for each time.
    pub prog_cache: Arc<std::sync::Mutex<Option<(u64, Arc<crate::vc::prog::Prog>)>>>,
    /// Bumped by everything that changes what a conversion would read.
    pub prog_gen: u64,
    pub mods: Vec<Module>,
    pub mod_index: HashMap<Name, Mi>,
    pub core: Mi,
    pub decls: Vec<Arc<Decl>>,
    pub known: Vec<Known>,
    /// Methods by the module and name of the owner's type, then the method: two types of one
    /// name in different modules each keep their own.
    pub methods: HashMap<((Mi, Name), Name), Di>,
    pub method_order: Vec<((Mi, Name), Name)>,
    pub impls: Arc<Vec<load::Impl>>,
    /// Constants of implementations: type and name lead to the text.
    pub constants: HashMap<((Mi, Name), Name), Name>,
    pub implemented: HashMap<(Mi, Name), BTreeSet<Name>>,
    /// The interfaces of a type.
    pub given_by: HashMap<(Mi, Name), Vec<Di>>,
    /// What `pub use` shows again: the module, the name there, the path, the line.
    pub shown: Vec<(Mi, Name, Vec<Name>, usize)>,
    /// The `pub` sets of effects: their module and name. In the headers their items stand instead.
    pub effect_sets: BTreeSet<(Name, Name)>,
    /// Interfaces that every type with these bounds has: `implement[T: integer] Key for T`.
    pub for_all: Vec<(Name, Vec<Name>, Di)>,
    /// Interfaces a method comes from: more than one is ambiguous.
    pub origins: HashMap<((Mi, Name), Name), BTreeSet<Name>>,
    pub work: Vec<Di>,
    /// The declarations of both branches of every `when`, by their group.
    pub branches: Vec<(Vec<Di>, Vec<Di>)>,
    /// The conditions of the `when` groups, by their key: one key for one condition
    /// text, its negation included, so the same condition is one choice everywhere.
    pub conds: Vec<Name>,
    /// The condition key of every group, and whether its `then` branch stands at the key.
    pub branch_cond: Vec<(usize, bool)>,
    /// The branch that a `when` stands in itself.
    pub when_parent: Vec<Option<(usize, bool)>>,
    /// Each condition as written, its module and its file, until it has its value.
    pub when_exprs: Vec<(crate::base::ast::Ep, Mi, (Name, usize))>,
    /// Whether each `when` has its `else` branch: in the program that is built, and in the choice that is installed.
    pub when_built: Vec<bool>,
    pub when_now: Vec<bool>,
    /// The methods that stand in a branch, by the keys they have.
    pub branch_methods: Vec<(Di, ((Mi, Name), Name))>,
    /// The choice now installed in the modules, and what swaps installed it.
    pub when_applied: Vec<(usize, bool)>,
    pub when_saved: Vec<(Vec<(Mi, Name, Option<Di>)>, Vec<(((Mi, Name), Name), Option<Di>)>)>,
    /// Declarations already checked under the installed choice.
    pub when_checked: BTreeSet<Di>,
    /// The condition keys every module reaches, by module; the modules a `when`
    /// reaches, once found.
    pub when_keys: Vec<BTreeSet<usize>>,
    pub when_tainted: Option<BTreeSet<Mi>>,
    /// The declarations of the tainted modules, collected once: the list stands for the whole run.
    pub when_tainted_decls: Option<Vec<Di>>,
    pub errs: Vec<Refusal>,
    pub at: (Name, usize),
    /// Values that may stand as the holder in a type.
    pub hold: BTreeSet<Name>,
    /// Type parameters without a bound: their values count as linear.
    pub linear_gens: BTreeSet<Name>,
    /// Locks by the module and name of the static or of the record of the field, then
    /// the locks those stand after, by their module and name alike.
    pub locks: HashMap<(Mi, Name), Vec<(Mi, Name)>>,
    pub levels: HashMap<(Mi, Name), Name>,
    pub dispatched: HashMap<(Mi, Name), Di>,
    /// The layouts the memory of a device is written by: by the module that declares the device.
    pub within: HashMap<(Mi, Name), BTreeSet<Name>>,
    pub system: Arc<system::System>,
    pub reader: Arc<Reader>,
    /// A channel, question or call by the module that declares it, and the
    /// party declaration (module and name) it is addressed to.
    pub addressed: HashMap<(Mi, Name), (Mi, Name)>,
    /// A level and the level directly below it: `.secret` above `.public`, and what
    /// `declare name: level(above: ...)` adds, under the name of its declaration
    /// (module and name), so a level of the same name elsewhere is another level.
    pub level_above: std::collections::BTreeMap<Name, Name>,
    /// Owners with a method that writes, by their generic parameters: a level in such an
    /// argument stands exactly, never rises. An empty parameter stands for every argument.
    pub writable: BTreeSet<((Mi, Name), Name)>,
    pub constant_time: BTreeSet<Di>,
    /// Functions given as values: type of the function, function, place.
    pub values: Vec<(Di, Di, (Name, usize), usize, Mi)>,
    /// Contract checks of a giving whose function is still being checked: its uses are not
    /// known until every body stands, so they are asked again at the end of the check.
    pub deferred: Vec<(Di, Di, (Name, usize), usize, Mi)>,
    /// Values that stand behind a `dyn`: the interface, the name of the type behind it,
    /// and the place of the giving. Behind a `dyn` nobody sees the implementation, so a
    /// type becomes one only if its functions use no more than the interface says beside
    /// `of Self` (7.5); asked at the end, when every impl's uses stand.
    pub dyns: Vec<(Di, Name, (Name, usize), usize)>,
    /// Caller and callee of every call seen in a body: the uses of a caller take up the
    /// uses of its callees, also through a circle of calls.
    pub edges: BTreeSet<(Di, Di)>,
    pub in_progress: BTreeSet<Di>,
    pub count: Counts,
    /// What is known about each expression, in parts that the copies share until one of them writes.
    pub info: Vec<Arc<Vec<Info>>>,
    /// Assignments that overwrite a linear value.
    pub overwrites: BTreeSet<u32>,
    /// The calls of `left` that may be the measure of a loop.
    pub measures: BTreeSet<u32>,
    pub(crate) dispatching: bool,
    pub(crate) running: bool,
    pub(crate) copying: bool,
    /// Functions written where they are used: by the place of their text, then by the declaration made of them: the names
    /// around them that they read, and whether they run later.
    /// The types of the program that keep a value of another type, and that type.
    pub stored: HashMap<(Mi, Name), T>,
    /// The cases of a made union: the `received[S, X]` of a protocol state and side.
    pub synth_cases: HashMap<Di, Vec<(Name, Vec<(Name, T)>)>>,
    pub received_cache: HashMap<(Di, String, String), Di>,
    pub literals: HashMap<usize, (Name, Np)>,
    pub captured: HashMap<Di, (Arc<Vec<Ep>>, bool)>,
    /// Modules with a source that could not be read whole: what they import is not known for certain.
    pub bad_syntax: BTreeSet<Mi>,
}

impl Sem {
    pub fn d(&self, i: Di) -> Arc<Decl> {
        self.decls[i.0 as usize].clone()
    }
    pub fn k(&mut self, i: Di) -> &mut Known {
        &mut self.known[i.0 as usize]
    }
    pub fn known(&self, i: Di) -> &Known {
        &self.known[i.0 as usize]
    }
    pub fn m(&self, i: Mi) -> &Module {
        &self.mods[i.0 as usize]
    }
    pub fn module_named(&self, n: &str) -> Option<Mi> {
        self.mod_index.get(n).copied()
    }
    pub fn all_mods(&self) -> impl Iterator<Item = Mi> {
        (0..self.mods.len() as u32).map(Mi)
    }
    /// The declaration of a name in the module `std.core`.
    pub fn core_d(&self, n: &str) -> Option<Di> {
        self.m(self.core).d.get(n).copied()
    }
    /// A type of `std.core` with these arguments.
    pub fn core_t(&self, n: Name, args: Vec<T>) -> T {
        ty::n_of(n, args, self.core_d(n))
    }
    pub fn mod_t(&self, module: &str, n: Name, args: Vec<T>) -> T {
        let d = self.module_named(module).and_then(|m| self.m(m).d.get(n).copied());
        ty::n_of(n, args, d)
    }
    pub fn mod_name(&self, d: &Decl) -> Name {
        self.m(d.m).name
    }
    /// The module and name by which a type is known: the module of its declaration.
    /// A type without one (a number, a slice) is known in the core, by its name alone.
    pub fn owner_key(&self, t: &T) -> (Mi, Name) {
        if let Some(i) = t.decl() {
            let d = self.d(i);
            (d.m, d.name)
        } else if matches!(t, T::Slice(_) | T::Array(..)) {
            (self.core, "slice")
        } else {
            (self.core, t.n())
        }
    }
    /// The same, for a name written in a module: its declaration there, else the core's.
    /// The core is found by name, because `core` is set only after every source is read.
    pub fn named_owner(&self, m: Mi, n: Name) -> (Mi, Name) {
        let core = self.module_named("gabbro.core").unwrap_or(m);
        if matches!(n, "slice") || ty::is_primitive(n) {
            (core, n)
        } else if let Some(i) = self.m(m).d.get(n).copied() {
            let d = self.d(i);
            (d.m, d.name)
        } else if self.m(core).d.contains_key(n) {
            (core, n)
        } else {
            (m, n)
        }
    }
    /// The module and name that a name written in `m` denotes: the module of the declaration
    /// its head names there (in `m` itself, brought in by a `use`, or in the core), else `m`.
    /// Two declarations of one name in different modules keep their own keys.
    pub fn named_key(&self, m: Mi, n: Name) -> (Mi, Name) {
        let head = n.split('.').next().unwrap();
        if let Some(d) = self.m(m).d.get(head).copied() {
            return (self.d(d).m, n);
        }
        if let Some((_, p, _)) = self.m(m).uses.iter().find(|u| u.0 == head).cloned() {
            if let Some(x) = self.module_at(&p) {
                return (x, n);
            }
            let (last, folder) = p.split_last().unwrap();
            if let Some(d) = self.module_at(folder).and_then(|x| self.m(x).d.get(last).copied()) {
                return (self.d(d).m, n);
            }
        }
        if let Some(d) = self.core_d(head) {
            return (self.d(d).m, n);
        }
        (m, n)
    }
    /// The module and name a dotted name written in `m` denotes: a first part that is a
    /// module brought in by a `use` gives that module and what follows it; else the
    /// longest leading part that is a module of the program (a whole dotted name
    /// included), else a language module `gabbro.<head>` as `find` reaches it
    /// (`host.system`), else `named_key`.
    pub fn qualified_key(&self, m: Mi, n: &str) -> (Mi, Name) {
        let parts: Vec<&str> = n.split('.').collect();
        if parts.len() > 1 {
            if let Some((_, p, _)) = self.m(m).uses.iter().find(|u| u.0 == parts[0]).cloned() {
                if let Some(x) = self.module_at(&p) {
                    return (x, name(&parts[1..].join(".")));
                }
            }
            for k in (1..parts.len()).rev() {
                let head: Vec<Name> = parts[..k].iter().map(|s| name(s)).collect();
                if let Some(x) = self.module_at(&head) {
                    return (x, name(&parts[k..].join(".")));
                }
            }
            if let Some(x) = self.module_named(&format!("gabbro.{}", parts[0])) {
                return (x, name(&parts[1..].join(".")));
            }
        }
        self.named_key(m, name(n))
    }
    /// The resolved name of a declaration written in `m`: its module and its
    /// name, joined by `#`, which no written name holds. Two declarations of
    /// one name in different modules get different resolved names, and a
    /// caller compares resolved names, never texts with their module left off.
    pub fn resolved_name(&self, m: Mi, written: &str) -> Name {
        let key = self.qualified_key(m, written.split('[').next().unwrap_or(written));
        name(&format!("{}#{}", self.m(key.0).name, key.1))
    }
    /// The declaration (module and name) a resolved name stands for.
    pub fn use_key(&self, resolved: &str) -> Option<(Mi, Name)> {
        let (module, decl) = resolved.split_once('#')?;
        Some((self.module_named(module)?, name(decl)))
    }
    /// A use with its named declaration resolved from the place it was
    /// written (`m`): `ask` and `send` name a declaration, and `of` a module
    /// (what only that module may name), so both take the resolved form.
    /// Every other use names a place of the function itself and stands as
    /// written. Idempotent: a resolved name stands already.
    pub fn canonical_use(&self, m: Mi, u: Use) -> Use {
        let (w, p) = u;
        if matches!(w, "ask" | "send") && !p.contains('#') {
            return (w, self.resolved_name(m, p));
        }
        if w == "of" && p != "Self" {
            let parts: Vec<&str> = p.split('[').next().unwrap_or("").split('.').collect();
            let full = self
                .module_named(p)
                .map(|mi| self.m(mi).name.to_string())
                .or_else(|| self.m(m).uses.iter().find(|u| u.0 == parts[0]).and_then(|u| self.module_at(&u.1)).map(|mi| self.m(mi).name.to_string()))
                .or_else(|| self.module_at(&[name(parts[0])]).map(|mi| self.m(mi).name.to_string()));
            if let Some(f) = full {
                return (w, name(&f));
            }
        }
        u
    }
    pub fn method_at(&self, owner: (Mi, Name), n: Name) -> Option<Di> {
        self.methods.get(&(owner, n)).copied()
    }
    pub fn bump_prog(&mut self) {
        self.prog_gen += 1;
    }

    pub fn add_decl(&mut self, d: Decl) -> Di {
        self.bump_prog();
        self.decls.push(Arc::new(d));
        self.known.push(Known::default());
        Di(self.decls.len() as u32 - 1)
    }
    #[track_caller]
    pub fn err(&mut self, l: usize, n: Name, text: impl Into<String>) {
        // The name of a part of a library within the build is no name a text knows (`Crates::called`).
        let text: String = text.into();
        let text = if text.contains("~.") { crate::base::rx::rx(r"[\w.~]*~\.").replace(&text, |_| String::new()) } else { text };
        let loc = std::panic::Location::caller();
        let site = crate::mutate::site_at(loc.file(), loc.line());
        if crate::mutate::is_muted(site) {
            return;
        }
        self.errs.push(Refusal { file: self.at.0, line: self.at.1 + l, name: n, text: text.into(), site });
    }
    pub fn enter(&mut self, d: Di) {
        let at = self.decls[d.0 as usize].at;
        self.at = (at.0, at.1);
    }
    pub fn i(&self, e: &Ep) -> &Info {
        self.info.get(e.id as usize / PART).map_or(&BLANK, |p| &p[e.id as usize % PART])
    }
    pub fn i_mut(&mut self, e: &Ep) -> &mut Info {
        let i = e.id as usize;
        if self.info.len() <= i / PART {
            self.info.resize(i / PART + 16, Arc::new(vec![BLANK.clone(); PART]));
        }
        &mut Arc::make_mut(&mut self.info[i / PART])[i % PART]
    }
    /// The refusals in the order they were found, each once.
    pub fn refusals(&self) -> Vec<&Refusal> {
        let mut seen = std::collections::HashSet::new();
        self.errs.iter().filter(|e| seen.insert((e.file, e.line, e.name, e.text.as_str()))).collect()
    }
}

/// `a.b` as one name.
pub fn joined(a: Name, b: &str) -> Name {
    name(&format!("{a}.{b}"))
}

/// What stands behind the last dot.
pub fn last_part(n: &str) -> &str {
    n.rsplit('.').next().unwrap()
}
pub fn first_part(n: &str) -> &str {
    n.split('.').next().unwrap()
}
