//! `gab lean`: a program becomes definitions of Lean, so that more than its clauses can be proved about it.
//!
//! What is translated is the view of a function (MODEL-PROGRAM-PROOFS, items 7 and 8): it touches nothing but its
//! values and its loops end. `&mut` is a value in and a value out. Everything else is refused with a reason, and so is
//! what calls it. Not proved: that this view agrees with the model of `core/`; the output says so.
pub mod check;
mod expr;
mod stmt;
mod types;
use crate::vc::prog::*;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::sync::Arc;

pub type R<X> = Result<X, String>;
pub const PRELUDE: &str = include_str!("Gab.lean");

/// A place: a variable and the way into it, each index already a term.
#[derive(Clone)]
pub struct Place { var: usize, way: Vec<Step> }
#[derive(Clone)]
pub enum Step { Fld(String), At(String), Part(String, String) }

#[derive(Clone)]
pub struct Var { name: String, lean: String, ty: Ty, alias: Option<Place> }

/// A loop around the place that is translated.
#[derive(Clone)]
struct Lp { label: Option<String>, state: Vec<usize>, exits: bool }

/// What a function gives back besides its result.
#[derive(Clone)]
pub struct Shape { params: Vec<(String, Ty)>, res: Ty, fail: Option<Ty>, muts: Vec<usize> }

/// What the parameter of a generic declaration stands for.
#[derive(Clone)]
pub enum Gen { Type, Word, Number, Fun(usize) }

pub struct Lx<'a> {
    p: &'a Prog,
    out: String,
    ind: usize,
    vars: Vec<Var>,
    /// The variables written, and whether a way leaves the block that is looked at.
    wrote: BTreeSet<usize>,
    left: bool,
    fell: bool,
    writes: usize,
    loops: Vec<Lp>,
    fun: usize,
    shape: Shape,
    fresh: usize,
    /// In a clause: the names of the values before the call.
    before: Option<HashMap<String, usize>>,
    done: HashMap<usize, R<()>>,
    types: HashMap<usize, R<()>>,
    active: Vec<usize>,
    text: String,
    specs: Vec<String>,
    selfcall: bool,
    notes: Vec<String>,
    /// Inside a clause, where `forall` may stand.
    clause: bool,
    /// The numbers among the parameters of the declaration.
    gens: Vec<String>,
    /// The arguments of the calls of the function to itself.
    selves: Vec<Vec<Ex>>,
}

pub fn word(s: &str) -> String {
    const WORDS: &[&str] = &["at", "from", "end", "in", "let", "have", "show", "then", "else", "if", "do", "by", "fun", "match", "with", "where", "open", "namespace", "section", "def", "theorem", "example", "instance",
        "class", "structure", "inductive", "deriving", "return", "for", "unless", "try", "catch", "finally", "import", "export", "variable", "universe", "mutual", "infix", "prefix", "postfix", "notation", "macro", "syntax",
        "local", "private", "protected", "partial", "unsafe", "nomatch", "nofun", "calc", "this", "using", "rec", "Type", "Prop", "Sort", "true", "false", "abbrev", "axiom", "opaque", "initialize", "elab", "extends", "set_option", "forall", "exists", "sorry", "init", "term"];
    if WORDS.contains(&s) { format!("«{s}»") } else { s.to_string() }
}

impl<'a> Lx<'a> {
    fn line(&mut self, s: impl AsRef<str>) { let _ = writeln!(self.out, "{}{}", "  ".repeat(self.ind), s.as_ref()); }
    pub fn name_of(&self, d: usize) -> String {
        let x = self.p.d(d);
        let full = &self.p.m(x.m).name;
        let last = full.rsplit('.').next().unwrap_or("");
        // A module of a file is called by its last word where no other ends in it.
        let m = if self.p.mods_all().iter().filter(|m| m.name.rsplit('.').next() == Some(last)).count() == 1 { word(last) } else { full.split('.').map(word).collect::<Vec<_>>().join(".") };
        // A name of Lean that the text uses keeps its meaning.
        let own = |n: &str| if matches!(n, "List" | "Option" | "Except" | "Int" | "Bool" | "Unit" | "Nat" | "Prod" | "Gab" | "Type" | "Inhabited" | "DecidableEq" | "Repr" | "BitVec") { format!("{n}'") } else { word(n) };
        let n = if x.owner.is_empty() { own(&x.name) } else { format!("{}.{}", own(&x.owner), word(&x.name)) };
        if m.is_empty() { format!("Prog.{n}") } else { format!("Prog.{m}.{n}") }
    }
    fn bind(&mut self, n: &str, ty: Ty, alias: Option<Place>) -> usize {
        // Two variables of one name are two names in Lean, since a written one is needed again behind the inner block.
        let base = word(n);
        let mut lean = base.clone();
        let mut k = 1;
        while self.vars.iter().any(|v| v.lean == lean) { lean = format!("{}_{k}", n); k += 1; }
        self.vars.push(Var { name: n.to_string(), lean, ty, alias });
        self.vars.len() - 1
    }
    fn tmp(&mut self, n: &str) -> String { self.fresh += 1; format!("{n}'{}", self.fresh) }
    fn find(&self, n: &str) -> Option<usize> { self.vars.iter().rposition(|v| v.name == n) }

    /// Translates the function `d` and what it needs; says why where that is not possible.
    pub fn function(&mut self, d: usize) -> R<()> {
        if let Some(r) = self.done.get(&d) { return r.clone(); }
        if self.active.contains(&d) { return Err(format!("{} calls itself through others", self.p.d(d).name)); }
        self.active.push(d);
        let mut l = Lx { p: self.p, out: String::new(), ind: 0, vars: vec![], wrote: BTreeSet::new(), left: false, fell: false, writes: 0, loops: vec![], fun: d, shape: Shape { params: vec![], res: named("()"), fail: None, muts: vec![] },
            fresh: 0, before: None, done: std::mem::take(&mut self.done), types: std::mem::take(&mut self.types), active: std::mem::take(&mut self.active), text: std::mem::take(&mut self.text), specs: std::mem::take(&mut self.specs), clause: false, gens: vec![], selves: vec![], selfcall: false, notes: std::mem::take(&mut self.notes) };
        let r = l.one(d);
        self.done = l.done; self.types = l.types; self.active = l.active; self.text = l.text; self.specs = l.specs; self.notes = l.notes;
        if r.is_ok() { self.text.push_str(&l.out); self.text.push('\n'); }
        self.active.pop();
        self.done.insert(d, r.clone());
        r
    }

    pub fn shape_of(&self, d: usize) -> R<Shape> {
        let x = self.p.d(d);
        let (ps, res, fail) = x.sig.clone().ok_or("a function without a head")?;
        for (g, bounds) in &x.gens { self.gen_of(g, bounds, x.m)?; }
        let muts = ps.iter().enumerate().filter(|(_, p)| matches!(&*plain(&p.1), Tk::R(m, _) if &**m != "")).map(|p| p.0).collect();
        if let Tk::R(m, _) = &*plain(&res) { if !m.is_empty() { return Err("a result that borrows for writing".into()); } }
        for (n, t) in &ps { if let Tk::R(m, _) = &*plain(t) { if !matches!(&**m, "" | "mut") { return Err(format!("the parameter {n}: &{m}")); } } }
        Ok(Shape { params: ps.iter().map(|p| (p.0.to_string(), p.1.clone())).collect(), res, fail, muts })
    }
    /// The type of what a function gives back.
    fn out_type(&mut self, s: &Shape) -> R<String> {
        let mut parts = vec![];
        let r = self.ty(&s.res)?;
        if let Some(f) = &s.fail { let f = self.ty(f)?; parts.push(format!("Except {} {}", paren(&f), paren(&r))); } else if r != "Unit" || s.muts.is_empty() { parts.push(r); }
        for &m in &s.muts { let t = self.ty(&s.params[m].1)?; parts.push(t); }
        Ok(parts.iter().map(|p| if parts.len() > 1 { paren_prod(p) } else { p.clone() }).collect::<Vec<_>>().join(" × "))
    }
    /// A bound is an interface, a kind of values, the type of a number, or the type of a function.
    pub fn gen_of(&self, g: &str, bounds: &[Str], m: usize) -> R<Gen> {
        let first = bounds.first().map(|b| b.split('[').next().unwrap_or("").to_string()).unwrap_or_default();
        if is_int(&first) { return Ok(Gen::Number); }
        // A type of whole numbers, of a width that is not known here.
        if bounds.iter().any(|b| &**b == "integer") { return Ok(Gen::Word); }
        if first == "heap" { return Err("memory of a heap".into()); }
        let f = self.p.decls_all().iter().enumerate().filter(|(_, d)| &*d.kind == "fn" && *d.name == *first && d.body.is_none() && d.sig.is_some());
        let f: Vec<_> = f.collect();
        if let Some((k, _)) = f.iter().find(|f| f.1.m == m).or(f.first()) { return Ok(Gen::Fun(*k)); }
        let _ = g;
        Ok(Gen::Type)
    }
    fn generics(&mut self, d: usize) -> R<String> {
        let x = self.p.d(d);
        let mut s = String::new();
        for (g, b) in &x.gens { match self.gen_of(g, b, x.m)? { Gen::Type => { let _ = write!(s, " {{{0} : Type}} [Inhabited {0}] [DecidableEq {0}]", word(g)); } Gen::Number => { let _ = write!(s, " ({} : Int)", word(g)); } _ => {} } }
        Ok(s)
    }
    /// The type of a function that is a value.
    pub fn arrow(&mut self, d: usize, args: &[Str]) -> R<String> {
        let x = self.p.d(d);
        let (ps, r, fail) = x.sig.clone().ok_or("a function without a head")?;
        if fail.is_some() || ps.iter().any(|p| matches!(&*plain(&p.1), Tk::R(m, _) if !m.is_empty())) { return Err("a function as a value that writes or fails".into()); }
        let b: Bind = x.gens.iter().map(|g| g.0.clone()).zip(args.iter().map(|a| Arc::new(if bits_of(a) { Tk::N(a.clone(), vec![], None, None) } else { Tk::G(a.clone()) }))).collect();
        let mut o = vec![];
        for (_, t) in &ps { let t = self.p.subst(t, &b); o.push(paren_prod(&self.ty(&t)?)); }
        o.push(self.ty(&self.p.subst(&r, &b))?);
        Ok(format!("({})", o.join(" → ")))
    }

    fn one(&mut self, d: usize) -> R<()> {
        let x = self.p.d(d);
        let body = x.body.clone().ok_or_else(|| format!("{} has no body in Gabbro", x.name))?;
        if x.on.is_some() { return Err("an entry of the machine".into()); }
        if x.waits { return Err("a function that waits".into()); }
        let shape = self.shape_of(d)?;
        self.shape = shape.clone();
        let out = self.out_type(&shape)?;
        let mut head = String::new();
        for (n, t) in &shape.params {
            let lt = self.ty(t)?;
            let v = self.bind(n, behind(t), None);
            let _ = write!(head, " ({} : {lt})", self.vars[v].lean);
        }
        let name = self.name_of(d);
        let gens = self.generics(d)?;
        // A number that is a parameter of the declaration is a value like the others.
        for (g, b) in &x.gens { if let Gen::Number = self.gen_of(g, b, x.m)? { let k = self.bind(g, named("usize"), None); self.gens.push(self.vars[k].lean.clone()); } }
        let at = format!("{}:{}", x.at.0.rsplit('/').next().unwrap_or(""), x.line);
        self.ind = 1;
        let count = self.vars.len();
        let fin = |l: &mut Lx| -> R<()> { if l.ty(&l.shape.res.clone())? == "Unit" { let t = l.finish(None)?; l.line(t); } else { l.line("-- The end is never reached."); l.line("Gab.lost default"); } Ok(()) };
        self.block(&body, &fin)?;
        self.vars.truncate(count);
        let inner = std::mem::take(&mut self.out);
        self.ind = 0;
        self.line(format!("/-- `{}` in {at}. -/", if x.owner.is_empty() { x.name.to_string() } else { format!("{}.{}", x.owner, x.name) }));
        if self.selfcall {
            let m = match x.cl.iter().find(|c| &*c.0 == "decreases") { Some(m) => self.pure(&m.1)?, None => { self.guessed("the recursion", &at); self.falling(&shape).ok_or("a function that calls itself without `decreases` and without a parameter that is seen to fall")? } };
            let tys = shape.params.iter().map(|p| self.ty(&p.1)).collect::<R<Vec<_>>>()?;
            let names: Vec<String> = self.vars[..shape.params.len()].iter().map(|v| v.lean.clone()).collect();
            let pat = if names.len() == 1 { names[0].clone() } else { format!("({})", names.join(", ")) };
            self.line(format!("def {name}{gens}{head} : {out} :="));
            self.line(format!("  Gab.fix (α := {}) (β := {out}) (fun {pat} => {m}) (fun self {pat} =>", tys.iter().map(|t| paren_prod(t)).collect::<Vec<_>>().join(" × ")));
            self.out.push_str(&inner.lines().map(|l| format!("  {l}\n")).collect::<String>());
            self.out.truncate(self.out.trim_end().len());
            self.out.push_str(&format!(") {pat}\n"));
        } else {
            self.line(format!("def {name}{gens}{head} : {out} :="));
            self.out.push_str(&inner);
        }
        self.contract(d, &shape, &name, &gens, &head, &out)
    }

    /// `requires` and `ensures` as propositions, and the statement that the checker decided.
    fn contract(&mut self, d: usize, s: &Shape, name: &str, gens: &str, head: &str, out: &str) -> R<()> {
        let x = self.p.d(d);
        self.clause = true;
        let n = s.params.len();
        let keep = self.vars.len();
        let mut pre = vec![];
        for k in 0..n { let (v, t) = (self.vars[k].lean.clone(), self.vars[k].ty.clone()); if let Some(q) = self.fits(&t, &v)? { pre.push(q); } }
        for (k, e) in &x.cl { if &**k == "requires" { self.clause(e, "requires", &mut pre); } }
        self.line(format!("def {name}.requires{gens}{head} : Prop :="));
        self.line(format!("  {}", if pre.is_empty() { "True".into() } else { pre.join(" ∧\n    ") }));
        // The state after the call has names of its own.
        let before: HashMap<String, usize> = (0..n).map(|k| (self.vars[k].name.clone(), k)).collect();
        let mut names = vec![];
        for &m in &s.muts { let (g, t) = (self.vars[m].name.clone(), self.vars[m].ty.clone()); let v = self.bind(&g, t, None); self.vars[v].lean = format!("{}'", self.vars[m].lean.trim_matches(['«', '»'])); names.push(self.vars[v].lean.clone()); }
        self.before = Some(before);
        let mut always = vec![];
        for &m in &s.muts { let v = self.find(&self.vars[m].name.clone()).unwrap(); let (v, t) = (self.vars[v].lean.clone(), self.vars[v].ty.clone()); if let Some(q) = self.fits(&t, &v)? { always.push(q); } }
        let mut post = always.clone();
        let r = self.bind("result", behind(&s.res), None);
        let rn = self.vars[r].lean.clone();
        let rt = self.vars[r].ty.clone();
        let unit = self.ty(&s.res)? == "Unit";
        if !unit { if let Some(q) = self.fits(&rt, &rn)? { post.push(q); } }
        for (k, e) in &x.cl { if &**k == "ensures" { self.clause(e, "ensures", &mut post); } }
        self.vars[r].name.clear();
        let mut other = always;
        for (k, e) in &x.cl { if &**k == "ensures else" { self.clause(e, "ensures else", &mut other); } }
        self.before = None;
        self.vars.truncate(keep);
        let all = |v: Vec<String>, i: &str| if v.is_empty() { "True".to_string() } else { v.join(&format!(" ∧\n{i}")) };
        self.line(format!("def {name}.ensures{gens}{head} (out : {out}) : Prop :="));
        let mut pat = names.clone();
        if s.fail.is_some() {
            pat.insert(0, "r'0".into());
            if pat.len() > 1 { self.line(format!("  let ({}) := out", pat.join(", "))); }
            self.line(format!("  match {} with", if pat.len() > 1 { "r'0" } else { "out" }));
            self.line(format!("  | .ok {} => {}", if unit { "_" } else { &rn }, all(post, "    ")));
            self.line(format!("  | .error _ => {}", all(other, "    ")));
        } else {
            if !unit || pat.is_empty() { pat.insert(0, if unit { "_".into() } else { rn }); }
            self.line(format!("  let {} := out", if pat.len() > 1 { format!("({})", pat.join(", ")) } else { pat[0].clone() }));
            self.line(format!("  {}", all(post, "  ")));
        }
        let args: String = self.gens.iter().map(|g| format!(" {g}")).collect::<String>() + &self.vars[..n].iter().map(|v| format!(" {}", v.lean)).collect::<String>();
        let quant = format!("{}{head}", gens);
        let field = name.trim_start_matches("Prog.").replace('.', "_").replace(['«', '»'], "");
        self.specs.push(format!("  {field} : {}{name}.requires{args} → {name}.ensures{args} ({name}{args})", if quant.is_empty() { String::new() } else { format!("∀{quant}, ") }));
        Ok(())
    }
    /// The parameter that every call of the function to itself makes smaller.
    fn falling(&self, s: &Shape) -> Option<String> {
        (0..s.params.len()).find(|&k| self.selves.iter().all(|a| {
            let mut e = &a[k];
            while let K::As(x, _) | K::Gen(x, _) = &e.k { e = x; }
            matches!(&e.k, K::Bin(o, x, _) if matches!(&**o, "-" | "-%" | "/" | ">>") && matches!(&x.k, K::Id(n) if **n == s.params[k].0))
        })).map(|k| self.vars[k].lean.clone())
    }
    fn clause(&mut self, e: &Ex, kind: &str, to: &mut Vec<String>) {
        match self.prop(e) { Ok(s) => to.push(format!("({s})")), Err(w) => { let n = format!("{}: a clause `{kind}` in line {} is left out: {w}", self.name_of(self.fun), e.l); if !self.notes.contains(&n) { self.notes.push(n); } } }
    }
}

fn bits_of(n: &str) -> bool { is_int(n) || n == "bool" }
fn behind(t: &Ty) -> Ty { let mut t = plain(t); while let Tk::R(_, x) = &*t { t = plain(x); } t }
pub fn paren(s: &str) -> String { if s.contains(' ') && !expr::whole(s) { format!("({s})") } else { s.to_string() } }
fn paren_prod(s: &str) -> String { if s.contains('×') || s.contains('→') { format!("({s})") } else { s.to_string() } }

/// The whole program: the text, what is not in it and why.
pub fn export(p: &Prog, want: &[usize], title: &str) -> (String, Vec<(String, String)>, usize, Vec<String>) {
    let mut l = Lx { p, out: String::new(), ind: 0, vars: vec![], wrote: BTreeSet::new(), left: false, fell: false, writes: 0, loops: vec![], fun: 0, shape: Shape { params: vec![], res: named("()"), fail: None, muts: vec![] },
        fresh: 0, before: None, done: HashMap::new(), types: HashMap::new(), active: vec![], text: String::new(), specs: vec![], clause: false, gens: vec![], selves: vec![], selfcall: false, notes: vec![] };
    let mut not = vec![];
    for &d in want { if let Err(e) = l.function(d) { not.push((l.name_of(d).trim_start_matches("Prog.").to_string(), e)); } }
    let good = l.done.values().filter(|r| r.is_ok()).count();
    let mut t = format!("import Gab\n\n/-!\n# {title}\n\nWritten by `gab lean`; do not change it. It is the view of the functions as `gab` reads the program: that it agrees with\nthe model of the language and with the machine code is not proved. `Checked` states what the checker decided, and is\ntrusted by a theorem only where that theorem names it as a premise.\n");
    if !not.is_empty() { t.push_str("\nNot here:\n"); for (n, e) in &not { let _ = writeln!(t, "- `{n}`: {e}"); } }
    if !l.notes.is_empty() { t.push('\n'); for n in &l.notes { let _ = writeln!(t, "- {n}"); } }
    t.push_str("-/\n\n");
    t.push_str(&l.text);
    if !l.specs.is_empty() { let _ = write!(t, "/-- What the checker decided: each function keeps its clauses. -/\nstructure Prog.Checked : Prop where\n{}\n", l.specs.join("\n")); }
    (t, not, good, l.notes)
}
