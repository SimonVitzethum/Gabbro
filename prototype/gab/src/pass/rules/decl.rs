//! Declarations: what each must have, names that stand once, layouts, and declarations that nothing uses.
use super::super::root;
use super::Cx;
use crate::base::ast::{Bind, Ep, Sk, K};
use crate::pass::Func;
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::ty::*;
use crate::sem::{last_part, Decl, Sem};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

const ATTRIBUTES: [&str; 15] = [
    "constant_time", "inline", "align", "size", "tail", "bank", "sealed", "kind", "field", "guard", "fresh", "ends",
    "error", "outside", "protected",
];

pub fn check(x: &mut Cx) {
    let decls = in_programs(x);
    durable_names(x, &decls);
    complete(x, &decls);
    module_cycles(x);
    implemented_twice(x);
    named_twice(x, &decls);
    for d in decls.iter().filter(|d| d.kind == "layout") {
        layout(x, d);
    }
    one_handler_per_line(x);
    unused(x, &decls);
    revealed(x);
    keys_and_policies(x, &decls);
}

pub fn in_programs(x: &Cx) -> Vec<Arc<Decl>> {
    x.programs.iter().flat_map(|m| x.s.m(*m).all()).map(|i| x.s.d(i)).collect()
}

/// Behind the first `name:` a name alone says what `n: n` says. The first one itself is judged with the parameters, in
/// `arguments` of `sem`.
fn named_twice(x: &mut Cx, decls: &[Arc<Decl>]) {
    for d in decls {
        let mut found = vec![];
        d.node.visit(&mut |z| {
            if z.n != "arguments" {
                return;
            }
            let named = |a: &&crate::base::tree::Np| a.c.get(1).is_some_and(|c| c.is(&[":"]));
            for a in z.all(&["argument"]).filter(named).skip(1) {
                let t = a.text();
                if t.split_once(':').is_some_and(|(n, v)| n == v) {
                    found.push((a.l, a.c[0].s()));
                }
            }
        });
        for (l, n) in found {
            x.r.refuse(d, l, "argument-mismatch", format!("{n} alone says {n}: {n}"));
        }
    }
}

fn durable_names(x: &mut Cx, decls: &[Arc<Decl>]) {
    let mut seen: BTreeMap<String, Name> = BTreeMap::new();
    for d in decls.iter().filter(|d| d.kind == "static") {
        let t = d.text();
        let Some(c) = rx(r#"durable\.region\w*[^(]*\(\s*name:\s*("[^"]*")"#).cap(&t) else { continue };
        if let Some(first) = seen.insert(c.g(1).into(), d.name) {
            x.r.refuse_whole(d, "made-twice", format!("the region {} stands at {first}", c.g(1)));
        }
    }
}

fn complete(x: &mut Cx, decls: &[Arc<Decl>]) {
    let clause_fns = clause_functions(x);
    for d in decls {
        if d.kind == "const" && d.node.one("expr").is_none() {
            x.r.refuse_whole(d, "syntax-error", "a constant without a value");
        }
        for (n, f) in d.parts.iter().filter(|_| d.kind == "interface") {
            let f = x.s.d(*f);
            if f.body.is_none() && !f.mutable.is_empty() {
                x.r.refuse_whole(d, "syntax-error", format!("mut before a parameter of {n}, which has no body"));
            }
        }
        attributes(x, d);
        if d.kind != "fn" {
            integers(x, d, false, None);
        }
    }
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let d = &f.d;
        // A module of signatures only states its operations without bodies; a method of a type of the language
        // stands in the module of the language. Both are no error there.
        let library = x.s.m(d.m).is_std();
        if d.body.is_none() && !library {
            x.r.refuse_whole(d, "syntax-error", "a function without a body");
        }
        attributes(x, d);
        integers(x, d, clause_fns.contains(&f.i), Some(&f));
        let elsewhere = d.owner.is_some_and(|o| o != "Self" && !x.s.m(d.m).d.contains_key(o));
        let head: String = d.node.text_first(60);
        if elsewhere && !library && d.implements.is_none() && head.contains('.') {
            x.r.refuse_whole(d, "foreign-method", "its type stands in another module");
        }
    }
}

/// What only clauses have, so that a `check` cannot compute it.
const NO_CODE: [&str; 10] =
    ["old", "unchanged", "written", "given", "given_empty", "ring", "distinct", "elements", "objects_of", "depth_of"];

/// A `check` runs, so it holds nothing that only a clause can say.
fn check_runs(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let mut bad: Vec<(usize, Name)> = vec![];
        f.d.node.visit(&mut |n| {
            if !n.c.first().is_some_and(|c| c.is(&["check"])) {
                return;
            }
            let t = n.c[1].text();
            let words = rx(r"(^|[^.\w])(\w+)\(").all(&t);
            let found = words.iter().filter_map(|c| NO_CODE.iter().find(|w| **w == c.g(2)));
            bad.extend(found.map(|w| (n.l, *w)));
        });
        for (l, w) in bad {
            x.r.refuse(&f.d, l, "check-impossible", format!("{w} is a word of clauses"));
        }
    }
}

/// Has the expression a value that only a clause has?
fn of_clauses(s: &Sem, e: &Ep, names: &BTreeSet<Name>, functions: &BTreeSet<Di>) -> bool {
    let mut found = false;
    e.visit(&mut |e| {
        found |= match &e.k {
            K::Quant(..) | K::Sum(..) => true,
            K::Bin(op, ..) => *op == "==>",
            K::Id(n) => names.contains(n),
            K::Call(f, _) => s.i(e).func.is_none() && f.id().is_some_and(|n| n == "old" || n == "depth_of") || s.i(e).func.is_some_and(|i| functions.contains(&i)),
            _ => false,
        }
    });
    found
}

/// The locals of a function that hold such a value, and its `integer`
/// parameters: only a clause holds those.
fn ghosts(s: &mut Sem, f: &Func, functions: &BTreeSet<Di>) -> BTreeSet<Name> {
    let mut names: BTreeSet<Name> = s.signature(f.i).params.iter().filter(|p| p.1 == T::Int).map(|p| p.0).collect();
    f.each(&mut |t| {
        if let Sk::Let { b: Bind::Name { n, .. }, v: Some(v), .. } = &t.k {
            if t.said || of_clauses(s, v, &names, functions) {
                names.insert(*n);
            }
        }
    });
    names
}

/// Nobody runs a function without effect, result and failure; what it ensures is what it is for.
pub fn without_code(x: &mut Cx, i: Di) -> bool {
    let (s, d) = (x.s.signature(i), x.s.d(i));
    let changes = |t: &T| matches!(t.mode(), Some("mut" | "out")) || x.s.linear(t);
    let nothing = s.result.is_unit() && s.error.is_nil() && d.body.is_some() && d.clauses.iter().any(|c| c.0 == "ensures");
    nothing && !s.params.iter().any(|p| changes(&p.1)) && x.uses(i).is_empty()
}

/// The functions that are for clauses alone: a meaning, with the result
/// `integer`, and what returns what only a clause has (a predicate).
fn clause_functions(x: &mut Cx) -> BTreeSet<Di> {
    let mut functions = BTreeSet::new();
    loop {
        let before = functions.len();
        functions.extend(x.all.iter().map(|f| f.i).filter(|i| x.s.signature(*i).result == T::Int));
        for f in &x.all {
            let names = ghosts(&mut x.s, f, &functions);
            let mut found = false;
            f.each(&mut |t| {
                if let Sk::Return { v: Some(v), .. } = &t.k {
                    found |= of_clauses(x.s, v, &names, &functions);
                }
            });
            if found {
                functions.insert(f.i);
            }
        }
        if functions.len() == before {
            break;
        }
    }
    functions
}

/// What only clauses have makes no code: no code uses it.
fn values_of_clauses(x: &mut Cx) {
    let functions = clause_functions(x);
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        if functions.contains(&f.i) {
            let mut loops = false;
            f.each(&mut |t| loops |= matches!(t.k, Sk::Loop(_)));
            if loops || !x.uses(f.i).is_empty() {
                x.r.refuse_whole(&f.d, "check-impossible", "its result is for clauses, and it has an effect or a loop");
            }
            continue;
        }
        let names = ghosts(&mut x.s, &f, &functions);
        let mut runs = BTreeSet::new();
        f.d.node.visit(&mut |n| {
            if n.c.first().is_some_and(|c| c.is(&["check"])) {
                runs.insert(n.l);
            }
        });
        let (mut bad, mut unsaid) = (vec![], vec![]);
        f.each(&mut |t| {
            if let Sk::Expr { e, .. } = &t.k {
                unsaid.extend(x.s.i(e).func.filter(|i| without_code(x, *i)).map(|_| t.l));
            }
            if t.said || matches!(t.k, Sk::Assert(_)) || matches!(t.k, Sk::If { .. }) && runs.contains(&t.l) {
                return;
            }
            let clauses: Vec<u32> = if let Sk::Loop(l) = &t.k { l.clauses.iter().map(|c| c.1.id).collect() } else { vec![] };
            for e in t.exprs().into_iter().filter(|e| !clauses.contains(&e.id)) {
                if of_clauses(x.s, e, &names, &functions) {
                    bad.push(e.l);
                }
            }
        });
        for l in bad {
            x.r.refuse(&f.d, l, "check-impossible", "code uses what only a clause has; `assert let` names it");
        }
        for l in unsaid {
            x.r.refuse(&f.d, l, "value-unused", "a function without code is called by `assert`");
        }
    }
}

/// An `integer` has no width, so nothing of code holds one: no variable, field
/// or parameter of code [check-impossible]. A parameter of a function for
/// clauses may hold one, and so may a name of `assert let` (7.2); the result
/// of a meaning is one.
fn integers(x: &mut Cx, d: &Decl, clause_fn: bool, f: Option<&Func>) {
    let mut bad = vec![];
    d.node.visit(&mut |n| {
        let holds = matches!(n.n, "member" | "static_item" | "const_item") || n.n == "param" && !clause_fn;
        if holds && n.one("type").is_some_and(|t| t.text() == "integer") {
            bad.push(n.l);
        }
    });
    if let Some(f) = f {
        f.each(&mut |t| {
            if let Sk::Let { t: Some(ty), .. } = &t.k {
                if ty.text() == "integer" && !t.said {
                    bad.push(t.l);
                }
            }
        });
    }
    for l in bad {
        x.r.refuse(d, l, "check-impossible", "nothing holds an integer without a width");
    }
}

fn attributes(x: &mut Cx, d: &Decl) {
    const ORDER: [&str; 15] = [
        "align", "size", "bank", "clause_effort", "inline", "tail", "protected", "constant_time", "opaque", "ends", "guard", "fresh",
        "field", "error", "outside",
    ];
    let at: Vec<usize> = d.attrs.iter().filter_map(|a| ORDER.iter().position(|o| o == a)).collect();
    if at.windows(2).any(|w| w[0] >= w[1]) {
        x.r.refuse_whole(d, "syntax-error", "attributes stand in the order of section 3.2, each once");
    }
    for a in d.attrs.iter().filter(|a| !ATTRIBUTES.contains(a) && !a.starts_with("inline.") && !a.starts_with("align.") && !["loan", "linear", "unique", "borrow", "plain"].contains(a)) {
        x.r.refuse_whole(d, "name-unknown", a);
    }
    if d.has("sealed") && (d.kind != "record" || !(d.has("linear") || d.has("unique"))) {
        x.r.refuse_whole(d, "attribute-impossible", "a program seals a record as linear or unique");
    }
    // `@guard`, `@fresh` and `@error` are rights of the operations of the language themselves.
    if !x.s.m(d.m).is_std() {
        for a in ["guard", "fresh", "error", "outside"].into_iter().filter(|a| d.has(a)) {
            x.r.refuse_whole(d, "attribute-impossible", format!("@{a} is for the library"));
        }
    }
    if d.has("ends") {
        let owner = d.self_type.as_ref().map_or_else(|| x.s.named_owner(d.m, d.owner.unwrap_or("")), |t| x.s.owner_key(t));
        let i = x.s.method_at(owner, d.name).or_else(|| x.s.find_d(d.m, d.name));
        let own = i.is_some_and(|i| {
            let s = x.s.signature(i);
            let dd = x.s.d(i);
            s.params.iter().any(|p| {
                !p.1.is_ref() && (x.s.linear(&p.1) || holds_arguments(x, &p.1) || may_be_linear(x.s, &dd, &p.1))
            })
        });
        if !own {
            x.r.refuse_whole(d, "attribute-impossible", "@ends at a function that takes nothing linear");
        }
    }
}

/// May a parameter of this type be linear: a type parameter whose bounds
/// leave it open, or `Self` of an interface part. (The `linear_gens` of the
/// semantic pass stand for the last function checked, not this one.)
fn may_be_linear(s: &mut Sem, d: &Decl, t: &T) -> bool {
    match t {
        T::Gen(g) => d
            .gens
            .iter()
            .find(|q| &q.0 == g)
            .is_some_and(|q| q.1.iter().any(|b| s.leaves_open(b, d.m))),
        T::N(n, ..) if *n == "Self" => true,
        T::Array(_, t) | T::Slice(t) => may_be_linear(s, d, t),
        T::Tuple(p) => p.iter().any(|q| may_be_linear(s, d, &q.1)),
        T::N(_, a, ..) => a.iter().any(|q| may_be_linear(s, d, q)),
        _ => false,
    }
}

/// Does the type's declaration hold the arguments of a refused start, as the language's
/// `NotStarted[F]` does (section 7.6): ending it ends those, linear or not. Taken from the
/// declaration in a language module, not from the name a program gives its own record.
fn holds_arguments(x: &mut Cx, t: &T) -> bool {
    let t = t.deref();
    let Some(i) = t.decl() else { return false };
    let d = x.s.d(i);
    x.s.m(d.m).is_language()
        && &*d.kind == "record"
        && x.s.members(&t).iter().any(|(n, _)| &**n == "arguments")
}

fn module_cycles(x: &mut Cx) {
    let mut uses: BTreeMap<Name, BTreeSet<Name>> = BTreeMap::new();
    for m in &x.programs {
        let m = x.s.m(*m);
        let of = |p: &Vec<Name>| {
            let whole = x.s.module_at(p).is_some();
            name(&p[..p.len() - usize::from(!whole)].join("."))
        };
        uses.insert(m.name, m.uses.iter().map(|u| of(&u.1)).collect());
    }
    for a in x.programs.clone() {
        let a = x.s.m(a);
        let (mut todo, mut seen) = (vec![a.name], BTreeSet::new());
        while let Some(y) = todo.pop() {
            let next = uses.get(y).into_iter().flatten();
            todo.extend(next.filter(|n| seen.insert(**n)));
        }
        if seen.contains(a.name) {
            let first = &x.s.srcs[a.sources[0]];
            let text = a.name.to_string();
            let r = crate::sem::Refusal { file: first.file, line: first.line + 1, name: "declaration-cycle", text, site: crate::mutate::site_at(file!(), line!()) };
            if !crate::mutate::is_muted(r.site) { x.r.refusals.push(r); }
        }
    }
}

fn implemented_twice(x: &mut Cx) {
    let mut seen: HashMap<(Name, Name, bool), (Name, usize, Mi)> = HashMap::new();
    for i in x.s.impls.clone().iter() {
        let at = (i.at.0, i.at.1 + i.node.l, i.m);
        // One for all numbers and one for all with fields have no type in common.
        let head = i.node.text();
        let by_fields = head.split('{').next().is_some_and(|h| h.contains(":fields["));
        if let Some(old) = seen.insert((i.interface, i.target, by_fields), at) {
            if old.2 == i.m && old != at {
                let more = if i.interface == "caused_by" {
                    ": `?` puts any other error into the one case that has its type"
                } else {
                    ""
                };
                let text = format!("{} for {}{more}", i.interface, i.target);
                let r = crate::sem::Refusal { file: at.0, line: at.1, name: "made-twice", text, site: crate::mutate::site_at(file!(), line!()) };
                if !crate::mutate::is_muted(r.site) { x.r.refusals.push(r); }
            }
        }
    }
}

/// Bits of a type that a layout may hold.
fn bits(s: &Sem, t: &T) -> Option<u64> {
    if let Some((t, _)) = s.codes(t) {
        return bits(s, &t);
    }
    match t {
        T::N("le" | "be" | "atomic" | "register", a, ..) if !a.is_empty() => bits(s, &a[0]),
        T::N("usize" | "isize", ..) => None,
        T::N(n, ..) if is_int(n) => Some((width(n) as u64).div_ceil(8).max(1) * 8),
        T::N(n, ..) if is_float(n) => Some((width(n).div_ceil(8).max(1) as u64) * 8),
        T::Array(n, t) => Some(n.parse::<u64>().ok()? * bits(s, t)?).filter(|b| *b > 0),
        _ => None,
    }
}

/// Is a copy of the value longer than 64 bytes?
pub fn is_large(s: &Sem, t: &T) -> bool {
    matches!(t, T::Array(..)) && bits(s, t).is_some_and(|b| b > 512) && !s.linear(t)
}

/// A field of a layout: its bits, its name, its line, and how the program reaches it.
struct Piece {
    from: u64,
    to: u64,
    name: Name,
    l: usize,
    mode: String,
}

fn mode(t: &T) -> String {
    match (t.n(), t.arg(1)) {
        ("register", T::Nil) => "both".into(),
        ("register", m) => match m.to_string().as_str() {
            ".read" | ".read_clears" => "read".into(),
            ".write" | ".write_ones" | ".whole" => "write".into(),
            m => m.into(),
        },
        _ => "both".into(),
    }
}

fn layout(x: &mut Cx, d: &Decl) {
    let mut pieces = vec![];
    for z in d.node.all(&["place"]) {
        let t = z.text();
        if let (Some(at), Some(ty)) = (rx(r"at(0x[0-9a-fA-F_]+|\d+)[;{]").cap(&t), z.one("type")) {
            let ty = x.s.typ(ty, d.m, &d.gen_names(), None);
            let from = crate::sem::typ::number_literal(at.g(1)).unwrap_or(0) as u64 * 8;
            if let Some(b) = bits(x.s, &ty) {
                pieces.push(Piece { from, to: from + b, name: z.names()[0], l: z.l, mode: mode(&ty) });
            }
        }
        bit_fields(x, d, z);
    }
    pieces.sort_by_key(|p| (p.from, p.to));
    for w in pieces.windows(2) {
        let apart = [&w[0].mode, &w[1].mode];
        let split = apart.contains(&&"read".to_string()) && apart.contains(&&"write".to_string());
        if w[1].from < w[0].to && !split {
            x.r.refuse(d, w[1].l, "field-misplaced", format!("{} and {}", w[0].name, w[1].name));
        }
    }
    let size = format!(r"@size\((\d+)\)\s*(?:pub )?layout {}\b", d.name);
    let Some(size) = rx(&size).cap(&x.s.m(d.m).text).map(|c| c.g(1).parse::<u64>().unwrap()) else { return };
    for p in pieces.iter().filter(|p| p.to > size * 8) {
        x.r.refuse(d, p.l, "field-misplaced", p.name);
    }
}

fn bit_fields(x: &mut Cx, d: &Decl, z: &crate::base::tree::Np) {
    let mut seen: Vec<(u64, u64, Name)> = vec![];
    for y in z.all(&["place"]) {
        let t = y.text();
        let coded = y.one("type").map(|t| x.s.typ(t, d.m, &d.gen_names(), None)).and_then(|t| x.s.codes(&t));
        let t = match (coded, t.split_once("at")) {
            (Some((w, _)), Some((_, at))) => format!("{w}at{at}"),
            _ => t,
        };
        let Some(c) = rx(r"[ui](\d+)at(\d+)").cap(&t) else { continue };
        let from: u64 = c.g(2).parse().unwrap();
        let a = (from, from + c.g(1).parse::<u64>().unwrap(), y.names().first().copied().unwrap_or("?"));
        for b in &seen {
            if a.0 < b.1 && b.0 < a.1 {
                x.r.refuse(d, z.l, "field-misplaced", format!("{} and {}", a.2, b.2));
            }
        }
        seen.push(a);
    }
}

fn one_handler_per_line(x: &mut Cx) {
    let mut seen = BTreeSet::new();
    for f in &x.all {
        if !x.mine(f) {
            continue;
        }
        let Some(("interrupt" | "fault", args)) = f.on() else { continue };
        for (_, line) in args.iter().filter(|a| matches!(a.0, None | Some("line"))) {
            let key = match &line.k {
                K::Id(n) | K::Dot(n) | K::Fld(_, n) => n.to_string(),
                K::Lit(_, n) => n.to_string(),
                _ => dotted_call(line),
            };
            if !seen.insert((f.d.m, key.clone())) && !matches!(line.k, K::Dot(_)) {
                x.r.refuse_whole(&f.d, "made-twice", key);
            }
        }
    }
}

fn dotted_call(e: &crate::base::ast::Ep) -> String {
    let parts: Vec<String> = e.parts().iter().map(|x| super::super::dotted(x)).collect();
    format!("{}({})", super::super::dotted(e), parts.join(","))
}

/// Kinds of declarations that work without being named.
const SELF_ACTING: &str = r":(policy|platform|domain|tag_context|driver\b[^;]*|reveal|crash|project|workers|relation|device|interrupt|executable)";

fn unused(x: &mut Cx, decls: &[Arc<Decl>]) {
    // Counted in `Sem::drop_texts`, before the sources gave their texts back.
    let words = &x.s.words;
    for d in decls.iter().filter(|d| d.kind == "declare" && !d.public) {
        let named = words.get(d.name).copied().unwrap_or(0) >= 2;
        if !named && !rx(SELF_ACTING).is(&d.text()) {
            x.r.refuse_whole(d, "value-unused", "nothing names it");
        }
    }
    // A private function that nothing calls is refused like a constant that nothing names: the
    // conditions its body leaves to callers would be checked nowhere. Entries, implementations
    // and literals stand on their own; a name in the module — a test, a platform, an attribute
    // that names it — counts as a use, as does a call or a place as a value. The rule asks in
    // the library and in modules with an entry, as the document carries them; a file checked
    // by itself is named by the test that carries it, subjects and all, and a block without an
    // entry is named by the document.
    let called: BTreeSet<Di> = x.calls.values().flatten().copied().collect();
    let given: BTreeSet<Di> = x.s.values.iter().map(|v| v.1).collect();
    let mut module_words: HashMap<Mi, HashMap<String, usize>> = HashMap::new();
    for m in x.s.all_mods() {
        let mut counts: HashMap<String, usize> = HashMap::new();
        let t = rx(r"//.*").replace(&x.s.m(m).text, |_| String::new());
        for w in rx(r"\b[a-z_]\w*\b").all(&t) {
            *counts.entry(w.g(0).to_string()).or_default() += 1;
        }
        module_words.insert(m, counts);
    }
    for m in x.s.all_mods() {
        let own_entry = x.s.m(m).all().iter().any(|i| x.s.d(*i).on.is_some());
        if !x.s.m(m).is_std() && !own_entry {
            continue;
        }
        for i in x.s.m(m).all() {
            let d = x.s.d(i);
            if d.kind != "fn" || d.public || d.body.is_none() || d.on.is_some() || d.implements.is_some() || d.interface.is_some() {
                continue;
            }
            if d.at.0 != "SYNTAX" {
                continue;
            }
            if d.name.starts_with("literal_") || called.contains(&i) || given.contains(&i) {
                continue;
            }
            let named = d.owner.is_none()
                && module_words.get(&m).and_then(|w| w.get(&*d.name)).copied().unwrap_or(0) >= 2;
            if !named {
                x.r.refuse_whole(&d, "value-unused", "nothing calls it");
            }
        }
    }
}

/// A label falls only in the functions that a declaration names.
fn revealed(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let mut found = vec![];
        f.each_expr(&mut |e| {
            let Some(g) = x.s.i(e).func.filter(|_| e.call().is_some()).map(|g| x.s.d(g)) else { return };
            if matches!((g.owner, g.name), (Some("channel"), "reveal") | (Some("reveal"), "open")) {
                found.push((e.l, root(e.call().unwrap().0)));
            }
        });
        if found.is_empty() {
            continue;
        }
        let allowed = revealing(x, f.d.m);
        let callers = x.all.iter().filter(|z| z.i == f.i || x.reaches(z.i, f.i)).map(|z| z.d.name);
        let callers: BTreeSet<Name> = callers.collect();
        for (l, n) in found {
            let by = n.and_then(|n| allowed.get(n));
            if !by.is_some_and(|by| by.iter().any(|b| callers.contains(b.as_str()))) {
                x.r.refuse(&f.d, l, "reveal-undeclared", n.unwrap_or("-"));
            }
        }
    }
}

/// The channel or label, and the functions its declarations name.
fn revealing(x: &Cx, m: Mi) -> BTreeMap<String, BTreeSet<String>> {
    let mut all: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for i in x.s.m(m).all() {
        let d = x.s.d(i);
        if d.kind != "declare" || d.public {
            continue;
        }
        let t = d.text();
        if let Some(c) = rx(r"through:([\w.]+),by:(\w+)").cap(&t) {
            all.entry(c.g(1).into()).or_default().insert(c.g(2).into());
        }
        if let Some(c) = rx(r"reveal\(.*by:(\w+),times:").cap(&t) {
            all.entry(d.name.into()).or_default().insert(c.g(1).into());
        }
    }
    all
}

fn keys_and_policies(x: &mut Cx, decls: &[Arc<Decl>]) {
    check_runs(x);
    values_of_clauses(x);
    // The texts of the declarations of a module, made once: the policy of a module is asked
    // for every function in it, and the declarations are the same each time.
    let mut declared: BTreeMap<Mi, Vec<String>> = BTreeMap::new();
    let mut contexts: HashMap<(Mi, Name), &Arc<Decl>> = HashMap::new();
    for d in decls.iter().filter(|d| d.kind == "declare") {
        declared.entry(d.m).or_default().push(d.text().to_string());
        contexts.entry((d.m, d.name)).or_insert(d);
    }
    let policy = |m: Mi, w: &str| {
        declared
            .get(&m)
            .is_some_and(|ts| ts.iter().any(|t| t.contains("policy(") && t.contains(w)))
    };
    let mut checks: BTreeMap<Mi, usize> = BTreeMap::new();
    let mut most_of: HashMap<Mi, Option<usize>> = HashMap::new();
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let most = *most_of.entry(f.d.m).or_insert_with(|| x.s.policy_number(f.d.m, "checks"));
        let Some(most) = most else { continue };
        let mut here = 0;
        f.d.node.visit(&mut |n| here += usize::from(n.c.first().is_some_and(|c| c.is(&["check"]))));
        let n = checks.entry(f.d.m).or_insert(0);
        *n += here;
        if here > 0 && *n > most {
            x.r.refuse_whole(&f.d, "check-limit", format!("{n} checks where the policy allows {most}"));
        }
    }
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let exact = policy(f.d.m, "deterministic:true");
        f.each_expr(&mut |e| {
            if let K::Lend(a, ..) = &e.k {
                if x.s.i(a).ty.deref().n() == "durable" {
                    x.r.refuse(&f.d, e.l, "memory-kind", "durable memory is lent");
                }
            }
            let (Some((_, args)), Some(g)) = (e.call(), x.s.i(e).func) else { return };
            let g = x.s.d(g);
            if exact && (g.has("error") || g.name.ends_with("_approx")) {
                x.r.refuse(&f.d, e.l, "approximate-result", g.name);
            }
            if g.owner != Some("key") {
                return;
            }
            for n in args.iter().filter_map(|a| a.1.id()) {
                let context = contexts.get(&(f.d.m, n)).copied();
                let Some(t) = context.map(|d| d.text()).filter(|t| rx(r":tag_context\b").is(t)) else { continue };
                if g.name != "derive" && t.contains("raw:true") != g.name.ends_with("_raw") {
                    x.r.refuse(&f.d, e.l, "key-misuse", format!("{} with {n}", g.name));
                }
            }
        });
    }
    for d in decls.iter().filter(|d| d.kind == "static" && d.text().contains("protected[")) {
        if !policy(d.m, "faults:") {
            x.r.refuse_whole(d, "policy-missing", "no policy says how many faults there are");
        }
    }
}

/// The last name of the interface and of the type of an implementation stand in one line each.
pub fn interface_of(d: &Decl) -> Option<Name> {
    let t = d.text();
    rx(r"platform\[(?:\w+\.)*(\w+)\]").cap(&t).map(|c| name(last_part(c.g(1))))
}
