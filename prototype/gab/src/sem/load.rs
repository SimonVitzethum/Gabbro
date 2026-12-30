//! Reads all sources into modules, declarations and implementations.
use super::source::Src;
use super::system::System;
use super::ty::{Di, Mi, T};
use super::{is_std, Counts, Decl, Module, Named, Sem};
use crate::base::ast::expr;
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use super::effects;
use super::twins;
use crate::base::tree::{Node, Np, Reader, X};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

/// `implement I for T { ... }`
pub struct Impl {
    pub m: Mi,
    pub node: Np,
    pub at: (Name, usize),
    /// The last names of the interface and of the type.
    pub interface: Name,
    pub target: Name,
}

fn blank(src: Vec<Src>, reader: &Arc<Reader>) -> Sem {
    let all: String = src.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join("\n");

    Sem {
        facing: false,
        srcs: Arc::new(src),
        words: Arc::new(HashMap::new()),
        prog_cache: Arc::new(std::sync::Mutex::new(None)),
        prog_gen: 0,
        mods: vec![],
        mod_index: HashMap::new(),
        core: Mi(0),
        decls: vec![],
        known: vec![],
        methods: HashMap::new(),
        method_order: vec![],
        impls: Arc::new(vec![]),
        constants: HashMap::new(),
        implemented: HashMap::new(),
        given_by: HashMap::new(),
        shown: vec![],
        effect_sets: BTreeSet::new(),
        for_all: vec![],
        origins: HashMap::new(),
        work: vec![],
        branches: vec![],
        conds: vec![],
        branch_cond: vec![],
        when_parent: vec![],
        when_exprs: vec![],
        when_built: vec![],
        when_now: vec![],
        branch_methods: vec![],
        when_applied: vec![],
        when_saved: vec![],
        when_checked: BTreeSet::new(),
        when_keys: vec![],
        when_tainted: None,
        when_tainted_decls: None,
        errs: vec![],
        at: ("", 0),
        hold: BTreeSet::new(),
        linear_gens: BTreeSet::new(),
        locks: HashMap::new(),
        levels: HashMap::new(),
        dispatched: HashMap::new(),
        within: HashMap::new(),
        system: Arc::new(System::new(&all)),
        reader: reader.clone(),
        addressed: HashMap::new(),
        level_above: [(name(".secret"), name(".public"))].into_iter().collect(),
        writable: BTreeSet::new(),
        constant_time: BTreeSet::new(),
        values: vec![],
        deferred: vec![],
        dyns: vec![],
        edges: BTreeSet::new(),
        in_progress: BTreeSet::new(),
        count: Counts::default(),
        info: vec![],
        overwrites: BTreeSet::new(),
        measures: BTreeSet::new(),
        dispatching: false,
        running: false,
        copying: false,
        stored: HashMap::new(),
        synth_cases: HashMap::new(),
        received_cache: HashMap::new(),
        literals: HashMap::new(),
        captured: HashMap::new(),
        bad_syntax: BTreeSet::new(),
    }
}

pub fn load(src: Vec<Src>, reader: &Arc<Reader>) -> Sem {
    let mut s = blank(src, reader);
    let srcs = s.srcs.clone();
    let mut impls = vec![];
    let (mut shared, mut again) = (effects::Shared::new(), vec![]);
    for src in srcs.iter() {
        if let Some(tree) = reader.read_all(&src.text).0 {
            effects::share(src.file, src.module().0, src.is_std(), &tree, &mut shared, &mut again);
        }
    }
    effects::close(&mut shared, &again);
    for (i, src) in srcs.iter().enumerate() {
        let m = s.module(src.module().0);
        s.at = (src.file, src.line);
        let (tree, errs) = reader.read_all(&src.text);
        for e in &errs {
            s.err(line_of(e), "syntax", e.clone());
        }
        if !errs.is_empty() {
            s.bad_syntax.insert(m);
        }
        if let Some(tree) = tree {
            let (tree, bad) = twins::expanded(&effects::named(src.file, &tree, src.is_std(), &shared));
            for l in bad {
                s.err(l, "kind-misplaced", "`&mut?` needs a parameter and the result of one function");
            }
            tree.c.iter().filter_map(X::node).for_each(|x| {
                let ctx = Ctx { m, public: false, folder: false, attrs: vec![], choice: false, branch: None };
                s.collect(x, &ctx, &mut impls)
            })
        }
        let module = &mut s.mods[m.0 as usize];
        module.sources.push(i);
        Arc::make_mut(&mut module.text).push_str(&src.text);
    }
    if let Some(p) = crate::crates::current() {
        for src in srcs.iter().filter(|q| p.name_of(q.file).is_some()) {
            s.at = (src.file, src.line);
            // The code alone, line for line.
            let code: Vec<&str> = src.text.split('\n').map(|t| t.split("//").next().unwrap_or("")).collect();
            let code = code.join("\n");
            let line = |at: usize| code[..at].matches('\n').count() + 1;
            let known = rx(crate::crates::FLAG).all(&code);
            for c in known.iter().filter(|c| !p.lists_flag(src.file, c.g(2))) {
                s.err(line(c.start()), "declaration-argument", format!("the crate file lists no flag `{}`", c.g(2)));
            }
            let asked = rx(r"\btarget\s*\.\s*flag\b|\buse\s[^;]*\bgabbro\s*\.\s*target\s*(?:;|,|as\b)").all(&code);
            if asked.len() > known.len() {
                s.err(line(asked[0].start()), "declaration-argument", "a flag is asked for as `target.flag(\"trace\", default: false)`");
            }
            for c in rx(r"(?m)^declare\s+\w+\s*:\s*policy\s*\(").all(&code).iter().filter(|_| !p.has_policy(src.file)) {
                s.err(line(c.start()), "declaration-argument", "a policy stands in a program file alone");
            }
        }
    }
    s.impls = Arc::new(impls);
    s.core = s.module_named("gabbro.core").expect("the module core");
    for src in srcs.iter().filter(|q| !q.is_std() && q.file != super::source::DOCUMENT && q.module().0.starts_with("gabbro.")) {
        s.at = (src.file, src.line);
        s.err(1, "name-twice", "`gabbro` belongs to the language");
    }
    s.show_again();
    s.rekey_methods();
    s.settle_when();
    // The conditions each module reaches, once: a declaration is checked under the
    // choices of the conditions of its module.
    s.when_keys = (0..s.mods.len() as u32)
        .map(|mi| {
            let reach = s.reachable_mods(Mi(mi));
            let mut keys = BTreeSet::new();
            for (g, (a, b)) in s.branches.iter().enumerate() {
                if a.iter().chain(b).any(|x| reach.contains(&s.d(*x).m)) {
                    keys.insert(s.branch_cond[g].0);
                }
            }
            keys
        })
        .collect();
    s.read_levels();
    s.effect_sets = shared.iter().flat_map(|((m, _), of)| of.keys().map(|n| (*m, *n))).collect();
    s.find_constants();
    s
}

/// A `when` condition as its key: the text without spaces, a leading `!` and whole
/// parentheses taken off, with whether a negation stood there.
pub fn canonical_cond(text: &str) -> (Name, bool) {
    let mut t = text.replace(' ', "");
    let mut neg = false;
    loop {
        if let Some(r) = t.strip_prefix('!') {
            neg = !neg;
            t = r.to_string();
        } else if t.starts_with('(') && t.ends_with(')') && balanced_outer(&t) {
            t = t[1..t.len() - 1].to_string();
        } else {
            break;
        }
    }
    (crate::base::name::name(&t), neg)
}

fn balanced_outer(t: &str) -> bool {
    let mut depth = 0i32;
    for (i, c) in t.chars().enumerate() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i + 1 < t.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn line_of(e: &str) -> usize {
    rx(r"line (\d+)").cap(e).map_or(0, |c| c.g(1).parse().unwrap())
}

/// What stands around an item.
struct Ctx {
    m: Mi,
    public: bool,
    folder: bool,
    attrs: Vec<Name>,
    /// Inside `when`: a name may stand in both branches.
    choice: bool,
    /// The branch of a `when` this stands in: its group and whether it is the `else`.
    branch: Option<(usize, bool)>,
}

fn attributes(x: &Np) -> Vec<Name> {
    let mut all = vec![];
    for a in x.all(&["attribute"]) {
        all.push(a.c[1].s());
        let t = a.text();
        if let Some((_, kind)) = t.split_once("(.").filter(|_| a.c[1].s() == "opaque") {
            all.push(name(&kind[..kind.len() - 1]));
        }
        // `@inline(.rare)` stands as `inline.rare` beside its name.
        if let Some((_, kind)) = t.split_once("(.").filter(|_| a.c[1].s() == "inline") {
            all.push(name(&format!("inline.{}", &kind[..kind.len() - 1])));
        }
        // `@align(16)` stands as `align.16` beside its name.
        if let Some((_, n)) = t.split_once('(').filter(|_| a.c[1].s() == "align") {
            all.push(name(&format!("align.{}", &n[..n.len() - 1])));
        }
    }
    all
}

/// The parameters of a declaration with their bounds.
pub fn gens(x: &Np) -> Vec<(Name, Vec<Name>)> {
    let mut r = vec![];
    for p in x.all(&["generic_params"]).flat_map(|g| g.all(&["generic_param"])) {
        let mut bounds: Vec<Name> = vec![];
        for c in p.c[2..].iter().filter(|c| c.is_node("name_type")) {
            // `wide[integer]` also holds vectors; the name alone is that of one number.
            let t = c.text();
            match t.strip_prefix("wide[").and_then(|t| t.strip_suffix(']')) {
                Some(of) => bounds.push(name(of)),
                None => bounds.push(name(&t)),
            }
            if matches!(&*t, "number" | "integer" | "floating") {
                bounds.push("scalar");
            }
        }
        r.push((p.c[0].s(), if bounds.is_empty() { vec!["type"] } else { bounds }));
    }
    r
}

/// A part of an interface or an implementation without the attributes before it.
pub fn bare(p: &Np) -> Np {
    let skip = p.c.iter().take_while(|c| c.is_node("attribute")).count();
    if skip == 0 {
        return p.clone();
    }
    Arc::new(Node { n: p.n, c: p.c[skip..].to_vec(), l: p.l, mutable: p.mutable, steps: p.steps })
}

impl Sem {
    fn module(&mut self, n: Name) -> Mi {
        if let Some(m) = self.mod_index.get(n) {
            return *m;
        }
        let m = Mi(self.mods.len() as u32);
        let (order, d, uses, sources) = Default::default();
        self.mods.push(Module { name: n, order, d, uses, sources, text: Default::default() });
        self.mod_index.insert(n, m);
        m
    }
    pub fn blank_decl(&self, kind: Name, m: Mi, name: Name, node: &Np) -> Decl {
        Decl {
            kind,
            m,
            name,
            node: node.clone(),
            gens: vec![],
            attrs: vec![],
            public: false,
            folder_pub: false,
            at: (self.at.0, self.at.1, node.l),
            params: vec![],
            mutable: BTreeSet::new(),
            result: None,
            error: None,
            uses: vec![],
            on: None,
            clauses: vec![],
            costs: None,
            body: None,
            owner: None,
            parts: vec![],
            interface: None,
            self_type: None,
            given: Default::default(),
            implements: None,
            head: Arc::from(""),
        }
    }
    fn declare(&mut self, m: Mi, n: Name, d: Decl) -> Di {
        let i = self.add_decl(d);
        let module = &mut self.mods[m.0 as usize];
        if module.d.insert(n, i).is_none() {
            module.order.push(n);
        }
        i
    }
    /// Adds a declaration where the name has none yet.
    fn declare_first(&mut self, m: Mi, n: Name, i: Di) {
        let module = &mut self.mods[m.0 as usize];
        if !module.d.contains_key(n) {
            module.d.insert(n, i);
            module.order.push(n);
        }
    }
    fn add_method(&mut self, key: ((Mi, Name), Name), i: Di) {
        if let std::collections::hash_map::Entry::Vacant(e) = self.methods.entry(key) {
            e.insert(i);
            self.method_order.push(key);
        }
    }
    /// While reading, a method's owner may not be declared yet, so its key is a guess.
    /// Now that every declaration stands, key each method by the owner's own module.
    fn rekey_methods(&mut self) {
        let mut methods = HashMap::new();
        let mut order = vec![];
        for k in self.method_order.clone() {
            let i = self.methods[&k];
            let key = self.method_key(i);
            if !methods.contains_key(&key) {
                methods.insert(key, i);
                order.push(key);
            }
        }
        self.methods = methods;
        self.method_order = order;
        for x in 0..self.branch_methods.len() {
            let i = self.branch_methods[x].0;
            self.branch_methods[x].1 = self.method_key(i);
        }
    }
    /// The type a method belongs to, by the module that declares the type, and the name of the method.
    fn method_key(&self, i: Di) -> ((Mi, Name), Name) {
        let d = self.d(i);
        let owner = d
            .self_type
            .as_ref()
            .map_or_else(|| self.named_owner(d.m, d.owner.unwrap_or("")), |t| self.owner_key(t));
        // `window.join` stands in gabbro.window for boot.window: where the name is
        // declared in one module only, that module is the owner's.
        let owner = if self.m(owner.0).d.contains_key(owner.1) || matches!(owner.1, "slice" | "place" | "value" | "integer" | "atomic") {
            owner
        } else {
            let mut only = None;
            for m in self.all_mods() {
                if let Some(i) = self.m(m).d.get(owner.1).copied().filter(|i| self.d(*i).is_data()) {
                    if only.is_some() {
                        only = None;
                        break;
                    }
                    let o = self.d(i);
                    only = Some((o.m, o.name));
                }
            }
            only.unwrap_or(owner)
        };
        (owner, d.name)
    }
    fn collect(&mut self, x: &Np, ctx: &Ctx, impls: &mut Vec<Impl>) {
        let inner = |c: &Ctx, choice, branch| Ctx { m: c.m, public: false, folder: false, attrs: vec![], choice, branch };
        match x.n {
            "item" => x.c.iter().filter_map(X::node).for_each(|c| self.collect(c, &inner(ctx, ctx.choice, ctx.branch), impls)),
            "when_item" => {
                let group = self.branches.len();
                self.branches.push((vec![], vec![]));
                let text = x.one("expr").map_or_else(String::new, |e| e.text());
                let Some(cond) = x.one("expr").map(expr) else { return };
                self.when_parent.push(ctx.branch);
                self.when_exprs.push((cond, ctx.m, self.at));
                let (key, then_at) = {
                    let (bare, neg) = canonical_cond(&text);
                    let id = match self.conds.iter().position(|c| *c == bare) {
                        Some(k) => k,
                        None => {
                            self.conds.push(bare);
                            self.conds.len() - 1
                        }
                    };
                    (id, !neg)
                };
                self.branch_cond.push((key, then_at));
                let mut els = false;
                for c in &x.c {
                    if matches!(c, X::T(t) if t.t == "else") {
                        els = true;
                        continue;
                    }
                    if let Some(n) = c.node().filter(|n| n.n != "expr") {
                        self.collect(n, &inner(ctx, true, Some((group, els))), impls);
                    }
                }
            }
            "needs_item" => {}
            "implement_item" => {
                if ctx.choice {
                    // The passes know one implementation for each type: which branch it is of would be lost.
                    self.err(x.l, "tool-model", "an `implement` within a `when`: put the `when` into its functions");
                }
                let last = |t: &str| name(t.split('[').next().unwrap().rsplit('.').next().unwrap().trim());
                let (interface, target) = (last(&x.the("name_type").text()), last(&x.the("type").text()));
                let target = if target == "&" { "slice" } else { target };
                impls.push(Impl { m: ctx.m, node: x.clone(), at: self.at, interface, target });
            }
            "declaration" => {
                let own = Ctx { m: ctx.m, public: x.pub_vis() > 0, folder: x.pub_vis() == 2, attrs: attributes(x), choice: ctx.choice, branch: ctx.branch };
                let parts = x.c.iter().filter_map(X::node).filter(|c| c.n != "attribute" && c.n != "visible");
                parts.for_each(|c| self.collect(c, &own, impls))
            }
            "use_item" => self.collect_use(x, ctx),
            _ => self.collect_decl(x, ctx),
        }
    }
    /// `pub use a.b.Name;` makes the declaration one of this module too, for all that ask it by name. It stays one of
    /// its own module, so its methods, its private parts and its type are the same on both ways.
    pub(super) fn show_again(&mut self) {
        let shown = self.shown.clone();
        // One module may show what another shows again; the ways form no cycle, so the last round finds nothing.
        for _ in 0..=shown.len() {
            let mut found = false;
            for (m, n, path, _) in &shown {
                let Some((last, folder)) = path.split_last() else { continue };
                let Some(d) = self.module_at(folder).and_then(|x| self.m(x).d.get(last).copied()) else { continue };
                let names = &mut self.mods[m.0 as usize].d;
                found |= !names.contains_key(n);
                names.entry(*n).or_insert(d);
            }
            if !found {
                return;
            }
        }
    }
    fn collect_use(&mut self, x: &Np, ctx: &Ctx) {
        let m = ctx.m;
        for y in x.all(&["used"]) {
            let Some(first) = y.c.first().and_then(X::node) else {
                self.err(x.l, "syntax", "a `use` without a path");
                continue;
            };
            let path = first.names();
            let Some(last) = path.last() else {
                self.err(x.l, "syntax", "a `use` without a name");
                continue;
            };
            let n = y.c.get(2).map_or(*last, X::s);
            let path: Vec<Name> = crate::crates::meant(self.at.0, &path.join(".")).split('.').map(name).collect();
            let uses = &mut self.mods[m.0 as usize].uses;
            uses.retain(|u| u.0 != n);
            uses.push((n, path.clone(), x.l));
            if ctx.public {
                self.shown.push((m, n, path, x.l));
            }
        }
    }
    fn collect_decl(&mut self, x: &Np, ctx: &Ctx) {
        let kind = name(&x.n.replace("_item", ""));
        let ids = x.names();
        let Some(n) = ids.first().copied() else {
            self.err(x.l, "syntax", format!("the checker does not know the form `{}`", x.n));
            return;
        };
        let mut d = self.blank_decl(kind, ctx.m, n, x);
        (d.public, d.folder_pub, d.attrs, d.gens) = (ctx.public, ctx.folder, ctx.attrs.clone(), gens(x));
        if !is_std(self.m(ctx.m).name) {
            // a module of a program sees into its own types: only the kind is stated
            d.attrs.iter_mut().filter(|a| **a == "opaque").for_each(|a| *a = "sealed");
        }
        if kind == "fn" {
            read_signature(&mut d, x.the("signature"));
            d.clauses.extend(self.ranges(x).into_iter().map(|c| ("requires", c)));
            d.body = x.one("block").cloned();
            if let Some(method) = ids.get(1) {
                (d.owner, d.name) = (Some(n), method);
                let key = (self.named_owner(ctx.m, n), *method);
                if self.methods.contains_key(&key) && !ctx.choice && !is_std(self.m(ctx.m).name) {
                    self.err(x.l, "name-twice", format!("{n}.{method}"));
                }
                let i = self.add_decl(d);
                if ctx.choice {
                    self.branch_methods.push((i, key));
                }
                self.add_method(key, i);
                if ctx.choice {
                    self.work.push(i);
                    if let Some((g, els)) = ctx.branch {
                        if els { self.branches[g].1.push(i) } else { self.branches[g].0.push(i) }
                    }
                }
                return;
            }
            // A plain function only: a method's own type parameters come
            // from its type (`method_gens`), never twice.
            self.implicit_gens(&mut d, x.the("signature"));
        }
        let twice = self.m(ctx.m).d.contains_key(n) && !ctx.choice;
        let i = self.declare(ctx.m, n, d);
        // Both branches of a `when` are checked, also the one no name resolves to.
        if ctx.choice {
            self.work.push(i);
            if let Some((g, els)) = ctx.branch {
                if els { self.branches[g].1.push(i) } else { self.branches[g].0.push(i) }
            }
        }
        if kind == "interface" {
            self.collect_interface(i, x);
        }
        // The language lets a program hide these words; the passes here know them by their names alone.
        if matches!(&*n, "old" | "unchanged") {
            self.err(x.l, "name-twice", format!("{n} is a word of clauses, which this tool does not let be hidden"));
        }
        if twice {
            self.err(x.l, "name-twice", n);
        }
    }
    fn collect_interface(&mut self, i: Di, x: &Np) {
        let m = self.d(i).m;
        let mut parts: Vec<(Name, Di)> = vec![];
        for p0 in x.all(&["interface_part"]) {
            let p = bare(&p0);
            if p.c.len() < 2 {
                self.err(p.l, "syntax", format!("the checker does not know the form `{}`", p.n));
                continue;
            }
            let n = p.c[1].s();
            let is_fn = p.c[0].is(&["fn"]);
            let mut f = self.blank_decl(if is_fn { "fn" } else { "role" }, m, n, &p);
            f.attrs = attributes(&p0);
            f.public = true;
            if is_fn {
                f.body = p.one("block").cloned();
                f.gens = gens(&p);
                read_signature(&mut f, p.the("signature"));
                f.clauses.extend(self.ranges(&p).into_iter().map(|c| ("requires", c)));
                (f.owner, f.interface) = (Some("Self"), Some(i));
            } else if p.c[0].is(&["layout"]) {
                let mut layout = self.blank_decl("layout", m, n, &p);
                layout.public = true;
                self.declare(m, n, layout);
            }
            let f = self.add_decl(f);
            parts.retain(|q| q.0 != n);
            parts.push((n, f));
        }
        let fns = parts.iter().filter(|p| self.d(p.1).kind == "fn").count();
        let role = |p: &Np| p.c[0].is(&["declare", "layout"]);
        if fns > 0 && fns < parts.len() && x.all(&["interface_part"]).any(|p| role(&bare(p))) {
            self.err(x.l, "interface-mixed", format!("{} has roles and functions", self.d(i).name));
        }
        self.change(i, |d| d.parts = parts);
    }
    pub fn change(&mut self, i: Di, f: impl FnOnce(&mut Decl)) {
        f(Arc::make_mut(&mut self.decls[i.0 as usize]));
    }
    /// The module and name of the type an implementation is for, as written there.
    pub fn impl_owner(&self, x: &Impl) -> (Mi, Name) {
        let path = x
            .node
            .the("type")
            .c[0]
            .node()
            .filter(|t| t.n == "name_type")
            .map(|t| t.names())
            .unwrap_or_default();
        if path.len() > 1 {
            if let Some(m) = self.module_at(&path[..path.len() - 1]) {
                if let Some(i) = self.m(m).d.get(path[path.len() - 1]).copied() {
                    let d = self.d(i);
                    return (d.m, d.name);
                }
            }
        }
        self.named_owner(x.m, x.target)
    }
    /// The parties declarations go to, and the order of the levels, both read from the trees
    /// of the declarations once every source stands: a level is its declaration (module and
    /// name), and a second declaration of it in one module is refused where it stands.
    fn read_levels(&mut self) {
        let all: Vec<Di> = (0..self.decls.len() as u32).map(Di).collect();
        for i in all.iter().copied() {
            let d = self.d(i);
            if d.kind != "declare" {
                continue;
            }
            let at = d.node.c.iter().position(|c| c.is(&["to"]));
            if let Some(p) = at.and_then(|p| d.node.c.get(p + 1)).and_then(X::node) {
                // The party as written in this declaration's module, resolved
                // to its declaration: two parties of one name in different
                // modules stay apart.
                let party = self.qualified_key(d.m, p.text().split('[').next().unwrap_or(""));
                self.addressed.insert((d.m, d.name), party);
            }
        }
        let mut rows: Vec<(Di, Name, Option<Name>)> = vec![];
        for i in all.iter().copied() {
            let d = self.d(i);
            let head = d.kind == "declare"
                && d.node
                    .one("name_type")
                    .is_some_and(|t| t.c[0].text().rsplit('.').next() == Some("level"));
            if !head {
                continue;
            }
            let key = self.level_name_of(d.m, &format!(".{}", d.name));
            let above = self.decl_arg(&d, "above").map(|w| self.level_name_of(d.m, &w));
            rows.push((i, key, above));
        }
        for (_, key, above) in &rows {
            if let Some(up) = above {
                // A second declaration of the name in its module is refused as such already;
                // the first `above` stands here, so a different one cannot take its place.
                self.level_above.entry(*key).or_insert(*up);
            }
        }
        for (i, key, above) in &rows {
            let d = self.d(*i);
            self.enter(*i);
            if let Some(up) = above {
                if !self.level_above.contains_key(up) && !matches!(*up, ".secret" | ".public") {
                    self.err(d.node.l, "declaration-argument", format!("{}: {up} is no level", d.name));
                }
            }
            let (mut cur, mut seen) = (*key, vec![]);
            loop {
                if seen.contains(&cur) {
                    self.err(d.node.l, "declaration-argument", format!("{} stands in a cycle of levels", d.name));
                    break;
                }
                seen.push(cur);
                match self.level_above.get(&cur) {
                    Some(&up) => cur = up,
                    None => break,
                }
            }
        }
    }
    fn find_constants(&mut self) {
        for x in self.impls.clone().iter() {
            let owner = self.impl_owner(x);
            for c in x.node.all(&["implement_part"]).flat_map(|p| p.all(&["const_item"])) {
                let text = c.the("expr").text().replace('_', "");
                let value = number_text(&text).map_or("", |v| name(&v));
                self.constants.entry((owner, c.names()[0])).or_insert(value);
            }
        }
    }
    /// The module that a path names; `std.x` stands for `std.linux.x`.
    pub fn module_at(&self, p: &[Name]) -> Option<Mi> {
        let n = p.join(".");
        self.module_named(&n)
            .or_else(|| n.strip_prefix("std.").and_then(|r| self.module_named(&format!("std.linux.{r}"))))
    }
    /// The module called `n` of which the module `m` brings an item.
    fn module_of_item(&mut self, m: Mi, n: &str) -> Option<Mi> {
        let of_item = |u: &&(Name, Vec<Name>, usize)| u.1.len() > 1 && u.1[u.1.len() - 2] == n;
        let items: Vec<_> = self.m(m).uses.iter().filter(of_item).cloned().collect();
        let mut found = None;
        for (_, p, l) in items {
            if self.module_at(&p).is_some() {
                continue;
            }
            let x = self.module_at(&p[..p.len() - 1]);
            if found.is_some() && x.is_some() && found != x {
                self.err(l, "name-ambiguous", format!("two modules `{n}`"));
            }
            found = found.or(x);
        }
        found
    }
    /// Is the module `viewer` in the folder of the module `owner`, below it, or the one with the name of the folder?
    pub fn in_folder(&self, viewer: Mi, owner: Mi) -> bool {
        if let Some(r) = crate::crates::current().and_then(|p| p.in_folder(self.m(viewer).name, self.m(owner).name)) {
            return r;
        }
        let folder = |n: Name| n.rsplit_once('.').map_or("", |(h, _)| h);
        let (v, o) = (folder(self.m(viewer).name), folder(self.m(owner).name));
        o.is_empty() || v == o || self.m(viewer).name == o || self.m(viewer).name.starts_with(&format!("{o}."))
    }
    /// May the module `viewer` name this declaration? `pub` everywhere, `pub(folder)` in its folder.
    pub fn visible_to(&self, d: &Decl, viewer: Mi) -> bool {
        d.m == viewer || d.public && (!d.folder_pub || self.in_folder(viewer, d.m))
    }
    /// May `viewer` name this member of a record of module `record_m`? As for a declaration.
    pub fn member_visible(&self, x: &Np, record_m: Mi, viewer: Mi) -> bool {
        match x.pub_vis() {
            0 => record_m == viewer,
            1 => true,
            _ => self.in_folder(viewer, record_m),
        }
    }
    /// The declaration or module that a name denotes in a module.
    pub fn find(&mut self, m: Mi, n: &str) -> Option<Named> {
        let module = self.m(m);
        if let Some(d) = module.d.get(n) {
            return Some(Named::D(*d));
        }
        if let Some((_, p, l)) = module.uses.iter().find(|u| u.0 == n).cloned() {
            if let Some(x) = self.module_at(&p) {
                return Some(Named::M(x));
            }
            let (last, folder) = p.split_last().unwrap();
            let d = self.module_at(folder).and_then(|x| self.m(x).d.get(last).copied())?;
            if !self.visible_to(&self.d(d).clone(), m) {
                self.err(l, "access-private", p.join("."));
            }
            return Some(Named::D(d));
        }
        if let Some(x) = self.module_of_item(m, n) {
            return Some(Named::M(x));
        }
        if let Some(x) = self.module_named(&format!("gabbro.{n}")) {
            return Some(Named::M(x));
        }
        if let Some(d) = self.core_d(n) {
            return Some(Named::D(d));
        }
        self.module_named(&format!("std.{n}")).filter(|_| super::is_std(self.m(m).name)).map(Named::M)
    }
    pub fn find_d(&mut self, m: Mi, n: &str) -> Option<Di> {
        match self.find(m, n) {
            Some(Named::D(d)) => Some(d),
            _ => None,
        }
    }
    /// The declaration of this kind that a name denotes.
    pub fn find_kind(&mut self, m: Mi, n: &str, kind: &str) -> Option<Di> {
        self.find_d(m, n).filter(|d| self.d(*d).kind == kind)
    }
    pub fn owner_type(&self, d: &Decl) -> T {
        if let Some(t) = &d.self_type {
            return t.clone();
        }
        match d.owner {
            None | Some("Self") => super::ty::u("Self"),
            Some(o) => match self.m(d.m).d.get(o).copied().or_else(|| self.core_d(o)) {
                Some(i) => super::ty::n_of(o, self.d(i).gens.iter().map(|g| T::Gen(g.0)).collect(), Some(i)),
                None => T::Any,
            },
        }
    }
    pub(super) fn implement(&mut self) {
        for x in self.impls.clone().iter() {
            self.at = x.at;
            self.implement_one(x);
        }
        // An interface that asks for others is implemented where they are.
        for (t, all) in self.given_by.clone() {
            for i in all {
                for q in self.parents(i) {
                    let of = self.d(q).name;
                    let asked = |a: &(Name, Vec<Name>, Di)| a.2 == i && a.1.iter().any(|b| b.split('[').next() == Some(of));
                    let by_bound = t.1.is_empty() && self.for_all.iter().any(asked);
                    if !self.d(q).parts.is_empty() && !self.implemented[&t].contains(of) && !by_bound {
                        let d = self.d(i);
                        self.enter(i);
                        self.err(d.node.l, "contract-mismatch", format!("{} is {} and not {of}", t.1, d.name));
                    }
                }
            }
        }
    }
    /// The interfaces that an interface asks for, and theirs.
    pub fn parents(&mut self, i: Di) -> Vec<Di> {
        let d = self.d(i);
        let mut all = vec![];
        for b in d.node.all(&["name_type"]).map(|t| name(&t.text())).collect::<Vec<_>>() {
            if let Some(q) = self.find_kind(d.m, b.split('[').next().unwrap(), "interface") {
                all.push(q);
                all.extend(self.parents(q));
            }
        }
        all
    }
    /// What a parameter of a declaration stands for where a use leaves it out.
    pub fn default_of(&mut self, d: &Decl, g: Name) -> Option<T> {
        let find = |x: &Np| {
            let all = x.all(&["generic_params"]).flat_map(|p| p.all(&["generic_param"])).cloned().collect::<Vec<_>>();
            all.into_iter().find(|p| p.c[0].s() == g).and_then(|p| p.one("generic_arg").cloned())
        };
        let own = find(&d.node).or_else(|| {
            let o = self.m(d.m).d.get(d.owner?).copied()?;
            find(&self.d(o).node)
        })?;
        let constant = own.text() == "heap";
        Some(if constant { T::Const("heap") } else { self.argument(&own, d.m, &[], None) })
    }
    fn implement_one(&mut self, x: &Impl) {
        let node = &x.node;
        let p = node.the("name_type").c[0].node().unwrap().names();
        let d = match self.find(x.m, p[0]) {
            Some(Named::M(m)) => self.m(m).d.get(p.get(1).copied().unwrap_or("")).copied(),
            Some(Named::D(d)) => Some(d),
            None => None,
        };
        let Some(d) = d else {
            self.err(node.l, "name-unknown", format!("interface {}", p.join(".")));
            return;
        };
        let target = node.the("type").c[0].node().filter(|t| t.n == "name_type").map(|t| t.c[0].text());
        let target = target.filter(|t| !super::ty::is_primitive(name(t)));
        let platform = target.and_then(|t| self.find_kind(x.m, &t, "declare")).is_some();
        if platform {
            self.fill_roles(x, d);
        } else {
            self.implement_fns(x, d);
        }
    }
    /// The entities and layouts that fill the roles of a platform.
    fn fill_roles(&mut self, x: &Impl, d: Di) {
        let need: BTreeSet<Name> = self.d(d).parts.iter().map(|p| p.0).collect();
        let mut have = BTreeSet::new();
        for c in x.node.all(&["implement_part"]).flat_map(|p| &p.c).filter_map(X::node) {
            if c.n == "attribute" {
                continue;
            }
            if c.n == "declare_item" && c.the("name_type").text().starts_with("device[") {
                self.check_transfers(x.m, c);
            }
            let n = c.names()[0];
            have.insert(n);
            let kind = name(&c.n.replace("_item", ""));
            let i = self.add_decl(self.blank_decl(kind, x.m, n, c));
            if kind == "layout" {
                self.declare_first(x.m, n, i);
            }
            self.work.push(i);
        }
        if need != have {
            let odd: Vec<Name> = need.symmetric_difference(&have).copied().collect();
            self.err(x.node.l, "role-unfilled", odd.join(", "));
        }
    }
    /// A device says what it transfers, and one whose layout has an address transfers something.
    fn check_transfers(&mut self, m: Mi, c: &Np) {
        let (text, n) = (c.text(), c.names()[0]);
        let layout = rx(r"device\[(\w+)\]").cap(&text).map(|x| name(x.g(1)));
        let own = layout.and_then(|l| self.m(m).d.get(l).copied()).filter(|d| self.d(*d).kind == "layout");
        let found = own.or_else(|| layout.and_then(|l| self.find_kind(m, l, "layout")));
        let addressed = found.is_some_and(|d| rx(r"device_(address|part)\[").is(&self.d(d).node.text()));
        let layout = layout.unwrap_or("");
        if !text.contains("transfers:") {
            self.err(c.l, "declaration-argument", format!("{n} does not say what it transfers"));
        } else if text.contains("transfers:.none") && addressed {
            self.err(c.l, "device-unconfined", format!("{layout} has an address, and {n} transfers nothing"));
        } else if let Some(w) = rx(r"transfers:\.within\(pages:[^,]*,layouts:\[([^\]]*)\]").cap(&text) {
            let set: BTreeSet<Name> = w.g(1).split(',').map(name).collect();
            if !layout.is_empty() && !set.contains(layout) {
                self.err(c.l, "device-unconfined", format!("{layout} is not among the layouts of {n}"));
            }
            self.within.insert((m, n), set);
        }
    }
    fn implement_fns(&mut self, x: &Impl, d: Di) {
        let gs = gens(&x.node);
        let names: Vec<Name> = gs.iter().map(|g| g.0).collect();
        let t = self.typ(x.node.the("type"), x.m, &names, None);
        let owner = if matches!(t.deref(), T::Slice(_) | T::Array(..)) { "slice" } else { t.n() };
        let owner_key = if owner == "slice" { (self.core, "slice") } else { self.owner_key(&t) };
        let di = self.d(d);
        let mut given = super::ty::Bound::new();
        for (g, z) in di.gens.iter().zip(x.node.the("name_type").all(&["generic_args"]).flat_map(|y| y.all(&["generic_arg"]))) {
            given.insert(g.0, self.argument(z, x.m, &names, None));
        }
        // What the header leaves out stands at its default, as at a use of the interface.
        for g in di.gen_names() {
            if !given.contains_key(&g) {
                if let Some(t) = self.default_of(&di, g) {
                    given.insert(g, t);
                }
            }
        }
        given.insert("Self", t.clone());
        self.implemented.entry(owner_key).or_default().insert(di.name);
        self.given_by.entry(owner_key).or_default().push(d);
        if let T::Gen(g) = &t {
            let bounds = gs.iter().find(|b| b.0 == *g).map_or(vec![], |b| b.1.clone());
            self.for_all.push((di.name, bounds, d));
        }
        let parts: Vec<Np> = x.node.list("implement_part");
        let mut have: BTreeSet<Name> =
            parts.iter().flat_map(|p| p.all(&["const_item"])).map(|c| c.names()[0]).collect();
        for c in parts.iter().flat_map(|p| p.all(&["fn_item"])) {
            let mut f = self.blank_decl("fn", x.m, c.names()[0], c);
            f.attrs = attributes(&c);
            read_signature(&mut f, c.the("signature"));
            (f.public, f.owner, f.self_type, f.given) = (true, Some(owner), Some(t.clone()), given.clone());
            f.gens = [gs.clone(), gens(c)].concat();
            f.clauses.extend(self.ranges(&x.node).into_iter().map(|c| ("range", c)));
            self.implicit_gens(&mut f, c.the("signature"));
            (f.body, f.implements) = (c.one("block").cloned(), Some(d));
            have.insert(f.name);
            match di.part(f.name) {
                None => self.err(c.l, "contract-mismatch", format!("{} not in {}", f.name, di.name)),
                Some(p) if self.d(p).params.len() != f.params.len() => {
                    self.err(c.l, "contract-mismatch", f.name)
                }
                _ => {}
            }
            let key = (owner_key, f.name);
            self.origins.entry(key).or_default().insert(di.name);
            let i = self.add_decl(f);
            self.add_method(key, i);
            self.work.push(i);
        }
        let own = |p: &&(Name, Di)| !have.contains(p.0) && self.d(p.1).body.is_none();
        let missing: Vec<Name> = di.parts.iter().filter(own).map(|p| p.0).collect();
        if !missing.is_empty() {
            self.err(x.node.l, "contract-mismatch", format!("missing {}", missing.join(", ")));
        }
    }
    /// The clauses that the ranges of constant parameters are, `N: usize in 1 ..= 16`.
    fn ranges(&self, x: &Np) -> Vec<Np> {
        self.ranges_of(x).into_iter().map(|(_, c)| c).collect()
    }
    /// The same clauses, each with the parameter whose range it is.
    fn ranges_of(&self, x: &Np) -> Vec<(Name, Np)> {
        fn placed(x: &Np, l: usize) -> Np {
            let of = |c: &X| match c {
                X::T(t) => X::T(crate::base::gram::Tok { l, ..*t }),
                X::N(n) => X::N(placed(n, l)),
            };
            Arc::new(Node { n: x.n, c: x.c.iter().map(of).collect(), l, mutable: x.mutable, steps: x.steps })
        }
        let all = x.all(&["generic_params"]).flat_map(|g| g.all(&["generic_param"]));
        let of = |p: &Np| {
            let r = p.one("range")?;
            let (n, op) = (p.c[0].s(), if r.c[1].text() == "..<" { "<" } else { "<=" });
            let end = |k: usize| r.c[k].node().map_or(r.c[k].text(), |q| q.spaced());
            let text = format!("{n} >= ({}) && {n} {op} ({})", end(0), end(2));
            Some((p.c[0].s(), placed(&self.reader.clause(&text), p.l)))
        };
        all.filter_map(of).collect()
    }
    /// A name a signature uses as the argument of a data type at the
    /// type's own parameter stands for that parameter in this function:
    /// `fn g(r: &mut R[P])` is generic in `P` with `R`'s bounds and range,
    /// as a method of `R` is. Inference carries the declaration's bound.
    fn implicit_gens(&self, d: &mut Decl, sig: &Np) {
        fn walk(x: &Np, out: &mut Vec<(String, Vec<String>)>) {
            if x.n == "name_type" {
                if let Some(ga) = x.c.iter().find_map(|c| c.node().filter(|n| n.n == "generic_args")) {
                    let args = ga.all(&["generic_arg"]).map(|a| a.text()).collect();
                    out.push((x.c[0].text(), args));
                }
            }
            for c in &x.c {
                if let Some(n) = c.node() {
                    walk(n, out);
                }
            }
        }
        let mut apps: Vec<(String, Vec<String>)> = vec![];
        walk(sig, &mut apps);
        for (tn, args) in apps {
            let Some(o) = self.m(d.m).d.get(&name(&tn)).copied().or_else(|| self.core_d(&name(&tn))) else { continue };
            if !self.d(o).is_data() {
                continue;
            }
            let o = self.d(o).clone();
            for (j, arg) in args.iter().enumerate() {
                let Some((gn, gb)) = o.gens.get(j) else { continue };
                if *arg != gn.to_string() || *arg == "Self" {
                    continue;
                }
                let an = name(arg);
                if d.gens.iter().any(|g| g.0 == an) || d.params.iter().any(|p| p.0 == an) {
                    continue;
                }
                if self.m(d.m).d.get(&an).is_some_and(|q| self.d(*q).kind == "const") {
                    continue;
                }
                d.gens.push((*gn, gb.clone()));
                for (rn, c) in self.ranges_of(&o.node) {
                    if rn == an {
                        d.clauses.push(("range", c));
                    }
                }
            }
        }
    }
    /// A method has the parameters of its type; one of the same name stands in its place.
    pub(super) fn method_gens(&mut self) {
        for (owner, n) in self.method_order.clone() {
            let i = self.methods[&(owner, n)];
            self.enter(i);
            let d = self.d(i);
            let Some(o) = self.m(owner.0).d.get(owner.1).copied().or_else(|| self.core_d(owner.1)) else { continue };
            let o = self.d(o);
            if !o.is_data() || o.gens.is_empty() {
                continue;
            }
            if let Some(g) = d.gens.iter().find(|g| o.gens.contains(g)) {
                self.err(d.node.l, "name-twice", format!("{} is a parameter of {} already", g.0, owner.1));
            }
            let own = |g: &(Name, Vec<Name>)| d.gens.iter().find(|x| x.0 == g.0).unwrap_or(g).clone();
            let mut gens: Vec<_> = o.gens.iter().map(own).collect();
            gens.extend(d.gens.iter().filter(|g| !o.gens.iter().any(|x| x.0 == g.0)).cloned());
            let known = self.ranges(&o.node);
            self.change(i, |d| {
                d.gens = gens;
                d.clauses.extend(known.into_iter().map(|c| ("range", c)));
            });
        }
    }
}

/// The value of the text of a number in decimal.
pub fn number_text(t: &str) -> Option<String> {
    let t = t.replace(['_', ' '], "");
    let v = match t.strip_prefix("0x") {
        Some(h) => u128::from_str_radix(h, 16).ok()?,
        None => t.parse::<u128>().ok()?,
    };
    Some(v.to_string())
}

pub fn read_signature(d: &mut Decl, s: &Np) {
    let params: Vec<&Np> = s.all(&["params"]).flat_map(|q| q.all(&["param"])).collect();
    d.params = params.iter().map(|p| (p.c[0].s(), p.the("type").clone())).collect();
    d.mutable = params.iter().filter(|p| p.mutable).map(|p| p.c[0].s()).collect();
    d.result = s.one("result").cloned();
    d.error = s.c.iter().position(|c| c.is(&["else"])).and_then(|i| s.c[i + 1].node().cloned());
    let mut mode = "";
    for c in &s.the("clauses").c {
        match c {
            X::T(t) => match t.t {
                "on" | "requires" | "ensures" | "uses" | "costs" | "decreases" | "needs" => mode = t.t,
                "else" => mode = "ensures else",
                _ => {}
            },
            X::N(n) if n.n == "use" => d.uses.push((n.c[0].s(), n.c.get(1).map_or("", |x| name(&x.text())))),
            X::N(n) if n.n == "arguments" && mode == "costs" => {
                let first = n.one("argument").and_then(|a| a.c.last()).and_then(X::node);
                d.costs = first.map(expr);
            }
            X::N(n) if n.n == "expr" && mode == "on" => d.on = Some(expr(n)),
            X::N(n) if n.n == "expr" => d.clauses.push((mode, n.clone())),
            X::N(_) => {}
        }
    }
}
