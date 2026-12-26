//! Signatures: borrows in results and fields, types that some operation yields, and the grammar of clauses.
use super::{declared_functions, functions, sources, Report};
use crate::base::ast::{Ep, K};
use crate::base::name::Name;
use crate::sem::ty::*;
use crate::sem::{last_part, Decl, Named, Sem};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Default)]
struct Counts {
    functions: usize,
    borrows: usize,
    exclusive: usize,
    types: usize,
    clauses: usize,
    products: usize,
}

fn check_result(s: &mut Sem, r: &mut Report, n: &mut Counts, i: Di) {
    let (d, sig) = (s.d(i), s.signature(i));
    let l = d.node.l;
    let module = s.mod_name(&d);
    // `from self.text` names a field, `from net.pool` a module.
    let all: Vec<&str> = sources(&d).iter().map(|f| f.strip_prefix("self.").map_or(&**f, |_| "self")).map(|f| -> &str { crate::base::name::name(f) }).collect();
    let from = all.first().copied();
    let b = s.hold(&sig.result);
    if b == Hold::Nothing {
        // A linear value may borrow without saying so in its type: `counter from s`.
        let held = sig.result.decl().is_some_and(|d| s.d(d).has("linear"));
        // What stands for a type parameter may contain a borrow.
        if from.is_some() && !held && !matches!(sig.result, crate::sem::ty::T::Gen(_)) {
            r.refuse(&d, l, "type-mismatch", "from without a borrow");
        }
        return;
    }
    n.borrows += 1;
    // The result of a function written in a call borrows from what the call gives it.
    // `break_at` names a function, no place: bor exempts it the same way.
    if from.is_none() && (d.name.starts_with("literal_") || d.name == "break_at") {
        return;
    }
    if from.is_none() {
        if b == Hold::Writes {
            r.refuse(&d, l, "borrow-escapes", "a result that writes names no source");
        }
        return;
    }
    let mut given = vec![];
    for from in all {
        let source = sig.params.iter().find(|p| p.0 == from).map(|p| &p.1);
        if source.is_none() && from != last_part(module) && Some(from) != d.owner {
            r.refuse(&d, l, "name-unknown", format!("source {from}"));
        }
        given.push(source.cloned().unwrap_or(T::Nil));
    }
    if b == Hold::Writes {
        n.exclusive += 1;
        let made = d.has("guard") || d.has("fresh");
        if !given.iter().any(|t| s.hold(t) == Hold::Writes) && !made {
            r.refuse(&d, l, "borrow-conflict", format!("&mut result from {}", given[0]));
        }
        if made && !module.starts_with("gabbro.") {
            r.refuse(&d, l, "name-unknown", "guard or fresh outside the language");
        }
    }
}

/// Types that a declaration, a conversion or the machine makes.
const DERIVED: &str = " f4 f6 f6_wide flushed moving Handoff started NotStarted execution ended lent task ticket argument_block \
draw_command register link fault smooth flat chunk capability \
be inverted cleared less_one exposed ";

fn note(t: &T, made: &mut BTreeSet<Di>) {
    match t {
        T::Ref(_, t) | T::Slice(t) | T::Dyn(t) | T::Array(_, t) => note(t, made),
        T::Tuple(p) => p.iter().for_each(|x| note(&x.1, made)),
        T::N(_, a, d, _) => {
            made.extend(d);
            a.iter().for_each(|x| note(x, made));
        }
        _ => {}
    }
}

/// Every type of the library is yielded by an operation, a constructor or a declaration.
fn check_yielded(s: &mut Sem, r: &mut Report, n: &mut Counts, all: &[Di]) {
    let mut made = BTreeSet::new();
    for i in all {
        let sig = s.signature(*i);
        note(&sig.result, &mut made);
        note(&sig.error, &mut made);
    }
    let library = s.all_mods().filter(|m| s.m(*m).is_std()).flat_map(|m| s.m(m).all());
    let library: Vec<Di> = library.collect();
    loop {
        let before = made.len();
        for i in library.iter().filter(|i| s.d(**i).is_data()).copied().collect::<Vec<_>>() {
            if made.contains(&i) || !s.d(i).has("opaque") {
                s.fields(i).iter().for_each(|f| note(&f.1, &mut made));
            }
        }
        if made.len() == before {
            break;
        }
    }
    for i in library {
        let d = s.d(i);
        if d.kind == "const" {
            note(&s.typ(d.node.the("type"), d.m, &[], None), &mut made);
        }
        if d.kind == "record" && d.has("opaque") && !d.has("kind") {
            n.types += 1;
            if !made.contains(&i) && !DERIVED.contains(&format!(" {} ", d.name)) {
                r.refuse(&d, d.node.l, "type-not-made", "no operation yields it");
            }
        }
    }
}

/// Words that stand like calls in clauses.
const WORDS: &str = " objects_of depth_of together given_empty old written elements distinct ring given uniform \
select same_bits size_of ";

/// A clause while its form is checked.
struct Clause<'a> {
    s: &'a mut Sem,
    r: &'a mut Report,
    d: Arc<Decl>,
    params: Vec<Name>,
    depth: usize,
    products: usize,
}

impl Clause<'_> {
    fn bad(&mut self, e: &Ep, text: impl std::fmt::Display) {
        self.r.refuse(&self.d, e.l, "clause-form", text);
    }
    fn is_word(&self, n: Name) -> bool {
        WORDS.contains(&format!(" {n} ")) || self.d.gens.iter().any(|g| g.0 == n)
    }
    /// A constant, or one of a few values.
    fn few(&mut self, e: &Ep) -> bool {
        match &e.k {
            K::Lit(..) => true,
            K::Id(n) => {
                let constant = !self.params.contains(n) && self.s.find_kind(self.d.m, n, "const").is_some();
                constant || self.d.gens.iter().any(|g| g.0 == *n)
            }
            K::Bin(_, a, b) => self.few(a) && self.few(b),
            K::Call(f, _) => match &f.k {
                K::Gen(..) => true,
                K::Id(n) | K::Fld(_, n) => matches!(*n, "size" | "size_of_class"),
                _ => false,
            },
            K::Fld(_, "unit") => true,
            K::Fld(a, _) => a.id().is_some_and(|n| matches!(self.s.find(self.d.m, n), Some(Named::M(_)))),
            _ => false,
        }
    }
    /// Refuses the smallest expression outside the grammar of clauses.
    fn check(&mut self, e: &Ep) {
        match &e.k {
            K::Lit(..) | K::Id(_) | K::Dot(_) => {}
            K::Fld(a, _) | K::As(a, _) | K::Gen(a, _) => self.check(a),
            K::Idx(a, i) => {
                self.check(a);
                match &i.k {
                    K::Rng(_, x, y) => {
                        self.check(x);
                        self.check(y);
                    }
                    _ => self.check(i),
                }
            }
            K::Un("!" | "*" | "&" | "-" | "~", a) => self.check(a),
            K::Un(o, _) => self.bad(e, format!("operator {o}")),
            K::Bin(o, a, b) => self.operation(e, o, a, b),
            K::Quant(_, _, _, body) | K::Sum(_, _, body) => self.check(body),
            K::Call(f, a) => {
                a.iter().for_each(|x| self.check(&x.1));
                self.called(e, f);
            }
            _ => self.bad(e, e.kind()),
        }
    }
    fn operation(&mut self, e: &Ep, o: Name, a: &Ep, b: &Ep) {
        self.check(a);
        self.check(b);
        if matches!(o, "+|" | "-|" | "*|" | "+?" | "-?" | "*?") {
            self.bad(e, format!("operator {o}"));
        }
        let float = self.s.i(a).ty.deref().is_float();
        if float && !matches!(o, "<" | "<=" | ">" | ">=" | "==" | "!=") {
            self.bad(e, "arithmetic on floats");
        }
        let unknown = o == "*" && !self.few(a) && !self.few(b) || matches!(o, "/" | "%") && !self.few(b);
        if unknown {
            self.products += 1;
        }
    }
    fn called(&mut self, e: &Ep, f: &Ep) {
        if f.id().is_some_and(|n| self.is_word(n)) {
            return;
        }
        let Some(g) = self.s.i(e).func else {
            let word = matches!(&f.k, K::Gen(x, _) if x.id().is_some_and(|n| WORDS.contains(&format!(" {n} "))));
            if !word {
                self.bad(e, "call");
            }
            return;
        };
        if let K::Fld(a, _) = &f.k {
            self.check(a);
        }
        let (d, sig) = (self.s.d(g), self.s.signature(g));
        if !sig.error.is_nil() {
            self.bad(e, format!("{} can fail", d.name));
        }
        if sig.params.iter().any(|p| matches!(p.1.mode(), Some("mut" | "out"))) {
            self.bad(e, format!("{} changes an argument", d.name));
        }
        if !d.uses.is_empty() {
            self.bad(e, format!("{} has effects", d.name));
        }
    }
}

pub fn run(s: &mut Sem) -> Report {
    super::worlds_run(s, |s, w, _| run_world(s, w))
}

fn run_world(s: &mut Sem, w: &[(usize, bool)]) -> Report {
    let (mut r, mut n) = (Report::new("sig"), Counts::default());
    let in_modules = super::declarations_all(s).into_iter().filter(|i| s.d(*i).kind == "fn");
    let mut all: Vec<Di> = in_modules.collect();
    all.extend(declared_functions(s));
    let mut seen = BTreeSet::new();
    all.retain(|i| seen.insert(*i) && s.active_in(*i, w));
    let implementing = functions(s).into_iter().filter(|i| !seen.contains(i) && s.active_in(*i, w)).collect::<Vec<_>>();
    for i in all.iter().chain(&implementing) {
        n.functions += 1;
        check_result(s, &mut r, &mut n, *i);
    }

    check_yielded(s, &mut r, &mut n, &all);
    for i in all.into_iter().chain(implementing) {
        let (d, sig) = (s.d(i), s.signature(i));
        for (kind, x) in s.known(i).clauses.clone() {
            if matches!(kind, "on" | "needs" | "costs") {
                continue;
            }
            n.clauses += 1;
            let params = sig.params.iter().map(|p| p.0).collect();
            let mut c = Clause { s, r: &mut r, d: d.clone(), params, depth: 0, products: 0 };
            c.check(&x);
            n.products += c.products;
        }
    }
    r.summary = format!(
        "{} functions, {} results that borrow, {} of them for writing, {} opaque types; {} clauses, {} products or \
quotients of unknowns",
        n.functions, n.borrows, n.exclusive, n.types, n.clauses, n.products
    );
    r
}
