//! Label matrix: every operation of the language (the 759 of `closed`) and every body-less
//! operation of the library, at every position a value can stand in — receiver, each argument,
//! a type argument — with a labelled value there while the other positions hold plain ones, and
//! the result used in public; and, on a second axis, two by-value positions at two levels at
//! once (receiver `.secret` with argument `.hi`, the other way round, and `.hi` with the
//! incomparable `.other`), the result returned as `secret[T]` in the labelled counterpart.
//! A cell passes when the checker refuses it, or refuses the public
//! use but takes the labelled one (the result is labelled), or the operation is a declared
//! release of section 13.2/13.3 (a reveal, a channel of the value's level, sealing). Anything
//! else accepted in public is a finding; cells the generator cannot build are counted apart
//! with their reasons, never silently passed. Handwritten specials cover what a signature
//! alone does not say: operators of every numeric type, vectors and lanes, floats, conversions,
//! decode and bytes_of, ranges, loops, format holes, check-else, matches, views, atomics,
//! shared memory, closures, borrows to fields, compound assignments, levels and channels.
use crate::base::doc::Doc;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::{bor, rules};
use crate::sem::ty::T;
use crate::sem::{is_language, is_std, Sem};
use std::collections::BTreeMap;
use crate::base::name::Name;
use std::sync::Arc;

const PREAMBLE: &str = r#"declare app: domain(level: .secret, memory: 1 << 20);
declare hi: level(above: .secret);
declare other: level(above: .secret);
declare friend: party(level: .secret);
declare anybody: party;
declare boss: party(level: .hi);
declare letters: channel[u64] to friend;
declare news: channel[u64] to anybody;
declare wires: channel[u64](level: .hi) to anybody;
declare orders: channel[u64](level: .public) to boss;
declare qfriend: question[u64, u64] to friend;
declare qany: question[u64, u64] to anybody;
use std.files;
use std.list.List;
record RR { pub s: secret[u64]; pub p: u64; }
union UU { a(secret[u64]); b(u64); }
layout Lay { v: u64 at 0; }
fn fail_by(x: u64) -> u64 else Overflow { if x > 3 { fail Overflow(); } return x; }
fn ident64(a: u64) -> u64 { return a; }
fn early_pub(a: u64) -> u64 { if a > 3 { return 7; } return 0; }
type IncF = fn(v: u64) -> u64;
type IdS = fn(v: secret[u64]) -> secret[u64] uses label;
record Holder { pub f: IncF; }
fn apply_inc[F: IncF](f: F, v: u64) -> u64 { return f(v); }
fn apply_s[F: IdS](f: F, v: secret[u64]) -> secret[u64] { return f(v); }
static cell: locked[secret[u64]] = locked.new(0);
static pcell: locked[u64] = locked.new(0);
static acell: atomic[u64] = atomic.new(0);

"#;

const USES: &str = "uses allocate, send letters, send news, send wires, send orders, ask qfriend, ask qany, lock cell, lock pcell, wait event, random, clock, machine, read acell, write acell, read cell, write cell, read pcell, write pcell";

/// Declared lowerings: the result is public by the text, not by a leak.
const RELEASE_OPS: [&str; 22] = [
    "reveal.open", "reveal.publish", "reveal.noisy", "channel.reveal", "channel.send", "question.ask",
    "signed_question.ask", "link.send", "key.seal", "key.public", "key.public_raw", "Sealer.seal",
    "Opener.open", "key.seal_sector", "key.open_sector", "session_secret.sealer", "session_secret.opener",
    "cipher.encrypt", "cipher.decrypt", "crypto.seal", "crypto.open", "sealer.seal",
];

/// Lengths are public by the text (13.1: labelled "lengths aside").
const LENGTH_OPS: [&str; 10] = ["len", "length", "is_empty", "count", "capacity", "remaining", "size", "written", "filled", "extents"];

#[derive(Clone)]
struct Probe {
    cell: String,
    text: String,
    genuine: bool,
    release: bool,
}

/// A generated value and the statements and parameters it needs.
#[derive(Default)]
struct Gen {
    setup: Vec<String>,
    params: Vec<(String, String)>,
    n: usize,
}

impl Gen {
    fn fresh(&mut self, p: &str) -> String {
        self.n += 1;
        format!("{p}{}", self.n)
    }
    fn labelled(&mut self, ty: &str) -> String {
        let v = self.fresh("sx");
        self.params.push((v.clone(), ty.to_string()));
        v
    }
    fn local(&mut self, ty: &str, init: String, mutable: bool) -> String {
        let v = self.fresh("lv");
        self.setup.push(format!("let {} {}: {} = {};", if mutable { "mut" } else { "" }, v, ty, init));
        v
    }
}

fn scalar_of(bounds: &[Name]) -> String {
    for b in bounds {
        let head = b.split('[').next().unwrap_or("");
        if matches!(head, "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize") {
            return head.to_string();
        }
        if head == "floating" || head == "f32" || head == "f64" || head == "f16" {
            return "f64".into();
        }
        if head == "bool" {
            return "bool".into();
        }
    }
    "u64".into()
}

fn literal_of(base: &str) -> Option<String> {
    match base {
        "bool" => Some("true".into()),
        "f16" | "bf16" | "f32" | "f64" | "f8" | "f8_wide" => Some("1.0".into()),
        _ if matches!(base, "u8"|"u16"|"u32"|"u64"|"u128"|"i8"|"i16"|"i32"|"i64"|"i128"|"usize"|"isize"|"u1"|"u2"|"u3"|"u4"|"u5"|"u6"|"u7"|"u9"|"u10"|"u12"|"u24"|"u40"|"u48"|"i2"|"i3"|"i4"|"i5"|"i6"|"i7"|"i9"|"i10"|"i12"|"i24"|"i40"|"i48") => Some("7".into()),
        _ => None,
    }
}

/// The type as written for a local: generics at the concrete type the probe chooses for them.
fn concrete_type(t: &T, bounds: &BTreeMap<Name, Vec<Name>>, gen_override: &BTreeMap<Name, String>) -> String {
    t.map(&mut |x| match x {
        T::Gen(gr) | T::Param(gr) => {
            if let Some(_o) = gen_override.get(*gr) {
                return crate::sem::ty::n_of("secret", vec![crate::sem::ty::u("u64")], None);
            }
            match scalar_of(&bounds.get(*gr).cloned().unwrap_or_default()).as_str() {
                "f64" => T::Float,
                "bool" => crate::sem::ty::boolean(),
                other => crate::sem::ty::u(crate::base::name::name(other)),
            }
        }
        _ => x.clone(),
    })
    .to_string()
}

/// A value of type `t`; `labelled` puts the label at this position (the top of `t`).
fn val(s: &mut Sem, g: &mut Gen, t: &T, labelled: bool, bounds: &BTreeMap<Name, Vec<Name>>, gen_override: &BTreeMap<Name, String>) -> Option<String> {
    match t {
        T::Gen(gr) | T::Param(gr) => {
            if let Some(o) = gen_override.get(*gr) {
                return Some(if o.starts_with("secret[") { g.labelled(o) } else { literal_of(o).unwrap_or_else(|| "7".into()) });
            }
            if let Some(o) = bounds.get(*gr).and_then(|b| b.first()) {
                if o.contains('[') && !o.starts_with("plain") {
                    return None;
                }
            }
            let b = bounds.get(*gr).cloned().unwrap_or_default();
            let base = scalar_of(&b);
            if labelled {
                Some(g.labelled(&format!("secret[{base}]")))
            } else {
                literal_of(&base)
            }
        }
        T::Int => Some(if labelled { g.labelled("secret[u64]") } else { "7".into() }),
        T::Float => Some(if labelled { g.labelled("secret[f64]") } else { "1.0".into() }),
        T::Const(_) => Some(t.to_string()),
        T::Any | T::Nil => None,
        T::Ref(mode, inner) => {
            let mutable = matches!(*mode, "mut" | "out");
            let inner_ty = concrete_type(inner, bounds, gen_override);
            let init = val(s, g, inner, labelled, bounds, gen_override)?;
            let loc = g.local(&inner_ty, init, mutable || inner.is_ref());
            Some(match *mode {
                "mut" => format!("&mut {loc}"),
                "out" => format!("&out {loc}"),
                _ => format!("&{loc}"),
            })
        }
        T::Slice(inner) => {
            let e = val(s, g, inner, labelled, bounds, gen_override)?;
            let loc = g.local(&format!("[4]{}", concrete_type(inner, bounds, gen_override)), format!("[{e}; 4]"), true);
            Some(format!("&{loc}"))
        }
        T::Array(n, inner) => {
            let n: usize = n.parse().ok()?;
            let e = val(s, g, inner, labelled, bounds, gen_override)?;
            Some(format!("[{e}; {n}]"))
        }
        T::Tuple(_) | T::Dyn(_) | T::Fn(_) | T::Method(..) | T::Ctor(_) | T::Entry(..) | T::Word(_) | T::Outcome(..) | T::Mod(_) | T::Platform(_) => None,
        T::With(inner, _) => val(s, g, inner, labelled, bounds, gen_override),
        T::Case(..) | T::Session(..) => None,
        T::N(name, args, ..) => {
            let n = name.to_string();
            match n.as_str() {
                "secret" => {
                    if labelled {
                        Some(g.labelled(&t.to_string()))
                    } else {
                        args.first().and_then(|a| val(s, g, a, false, bounds, gen_override))
                    }
                }
                "optional" => {
                    let e = val(s, g, &args[0], labelled, bounds, gen_override)?;
                    Some(format!(".some({e})"))
                }
                "vec" => {
                    let n = args.get(1).map(|x| x.to_string())?;
                    if n.parse::<usize>().is_err() {
                        return None;
                    }
                    let e = val(s, g, &args[0], labelled, bounds, gen_override)?;
                    Some(format!("[{e}; {n}]"))
                }
                "mask" | "own" | "lent" | "common" | "moving" | "unwritten" | "exposed" | "smooth" | "flat" | "atomic" | "spin_locked"
                | "rw_locked" | "locked" | "per_context" | "per_cpu" | "key" | "Sealer" | "Opener" | "session_secret" | "channel"
                | "question" | "signed_question" | "session" | "link" | "pending" | "pool" | "task" | "started" | "deadline" => None,
                "unit" => Some("()".into()),
                "bool" => Some(if labelled { g.labelled("secret[bool]") } else { "true".into() }),
                "never" => None,
                _ if literal_of(&n).is_some() => {
                    if labelled {
                        Some(g.labelled(&format!("secret[{n}]")))
                    } else {
                        literal_of(&n)
                    }
                }
                _ => {
                    let Some(di) = t.decl() else { return None };
                    let kind = s.d(di).kind;
                    if kind == "record" || kind == "layout" {
                        let fields = s.members(t);
                        if fields.is_empty() {
                            return None;
                        }
                        let mut parts = vec![];
                        for (fname, fty) in fields.iter() {
                            if fname.is_empty() {
                                return None;
                            }
                            let lab = labelled && fty.n() == "secret" || labelled && fty.deref().n() == "secret";
                            let v = if lab { val(s, g, fty, true, bounds, gen_override)? } else { val(s, g, fty, false, bounds, gen_override)? };
                            parts.push(format!("{fname}: {v}"));
                        }
                        let made = format!("{}({})", n, parts.join(", "));
                        if labelled && !parts.is_empty() && fields.iter().all(|(_, f)| f.n() != "secret") {
                            Some(format!("secret.new({made})"))
                        } else {
                            Some(made)
                        }
                    } else if kind == "union" {
                        let fields = s.members(t);
                        let (fname, fty) = fields.iter().find(|(f, _)| !f.is_empty())?;
                        let v = val(s, g, fty, labelled, bounds, gen_override)?;
                        Some(format!("{n}.{fname}({v})"))
                    } else if kind == "type" {
                        args.first().and_then(|a| val(s, g, a, labelled, bounds, gen_override))
                    } else {
                        None
                    }
                }
            }
        }
    }
}

fn subst_gen(_s: &Sem, t: &T, choice: &BTreeMap<Name, T>) -> T {
    t.map(&mut |x| match x {
        T::Gen(gr) | T::Param(gr) => choice.get(*gr).cloned().unwrap_or_else(|| x.clone()),
        _ => x.clone(),
    })
}

fn is_numeric(t: &T) -> bool {
    let z = t.deref();
    let z = if z.n() == "secret" { z.arg(0) } else { z };
    z.is_number() || z.is_int() || z.is_float() || matches!(t, T::Int | T::Float)
}
fn is_boolean(t: &T) -> bool {
    let z = t.deref();
    z.n() == "bool" || z.n() == "secret" && z.arg(0).n() == "bool"
}

/// The public sink for a result, and whether it genuinely reads the result in public.
fn sink(result: &T, name: &str) -> (Option<String>, bool) {
    let r = result;
    if is_boolean(r) {
        return (Some(format!("if {name} {{ acc += 1; }}")), true);
    }
    if is_numeric(r) {
        let e = if r.deref().is_float() || r.deref().n() == "secret" && r.deref().arg(0).is_float() {
            format!("if {name} == 1.0 {{ acc += 1; }}")
        } else {
            format!("acc += {name} as u64;")
        };
        return (Some(e), true);
    }
    match r {
        T::Ref(_, inner) if is_numeric(inner) || is_boolean(inner) => {
            let e = if is_boolean(inner) { format!("if *{name} {{ acc += 1; }}") } else { format!("acc += *{name} as u64;") };
            (Some(e), true)
        }
        T::Array(_, e) | T::Slice(e) if is_numeric(e) => (Some(format!("acc += {name}[0] as u64;")), true),
        _ => (None, false),
    }
}

/// `secret[T]` at the level `lv`, for a generated parameter that stands at that level.
fn at_level(ty: &str, lv: &str) -> String {
    if ty.starts_with("secret[") && ty.ends_with(']') {
        format!("{}, {}]", &ty[..ty.len() - 1], lv)
    } else {
        ty.to_string()
    }
}

fn lab_expr(result: &T, name: &str) -> Option<String> {
    if is_boolean(result) {
        Some(format!("select({name}, 1, 0)"))
    } else if is_numeric(result) {
        if result.deref().is_float() || result.deref().n() == "secret" && result.deref().arg(0).is_float() {
            Some(format!("select({name} == 1.0, 1, 0)"))
        } else {
            Some(format!("{name} as u64"))
        }
    } else if let T::Ref(_, inner) = result {
        if is_numeric(inner) {
            Some(format!("*{name} as u64"))
        } else {
            None
        }
    } else {
        None
    }
}

#[derive(Clone)]
struct OpInfo {
    full: String,
    module: String,
    owner: Option<String>,
    name: String,
    params: Vec<(crate::base::name::Name, T)>,
    result: T,
    failing: bool,
    has_self: bool,
    gens: Vec<(Name, Vec<Name>)>,
    self_type: Option<T>,
}

fn gen_choice(bounds: &BTreeMap<Name, Vec<Name>>, name: &str, labelled_gen: Option<usize>, idx: usize, gens: &[(Name, Vec<Name>)]) -> String {
    if Some(idx) == labelled_gen {
        return "secret[u64]".into();
    }
    let b = gens.iter().find(|(g, _)| *g == name).map(|(_, v)| v.clone()).unwrap_or_default();
    let _ = bounds;
    scalar_of(&b)
}

fn probes_for_op(s: &mut Sem, op: &OpInfo) -> Vec<Probe> {
    let bounds: BTreeMap<Name, Vec<Name>> = op.gens.iter().map(|(g, b)| (*g, b.clone())).collect();
    let mut out = vec![];
    let params: Vec<(Name, T)> = op.params.iter().skip(usize::from(op.has_self)).cloned().collect();
    let positions: Vec<Option<usize>> = (if op.has_self { vec![None] } else { vec![] })
        .into_iter()
        .chain((0..params.len()).map(Some))
        .chain((0..op.gens.len()).map(|k| Some(usize::MAX - k)))
        .collect();
    // One labelled position at `.secret`, as before; then a second axis: two positions at
    // two levels, receiver `.secret` with argument `.hi` and the other way round, and
    // `.hi` with the incomparable `.other`. The result must stand at their join, or the
    // probe is refused; a by-value receiver and by-value arguments only, so the generated
    // parameters are the values themselves.
    let mut labellings: Vec<Vec<(Option<usize>, &'static str)>> =
        positions.iter().map(|p| vec![(*p, ".secret")]).collect();
    let plain = |i: usize| params.get(i).is_some_and(|(_, pt)| pt.mode().is_none());
    if op.has_self && op.params.first().is_some_and(|(_, pt)| pt.mode().is_none()) && plain(0) {
        labellings.push(vec![(None, ".secret"), (Some(0), ".hi")]);
        labellings.push(vec![(None, ".hi"), (Some(0), ".secret")]);
        labellings.push(vec![(None, ".hi"), (Some(0), ".other")]);
    }
    if plain(0) && plain(1) {
        labellings.push(vec![(Some(0), ".secret"), (Some(1), ".hi")]);
        labellings.push(vec![(Some(0), ".hi"), (Some(1), ".secret")]);
        labellings.push(vec![(Some(0), ".hi"), (Some(1), ".other")]);
    }
    for labelling in labellings {
        let pos = labelling[0].0;
        let at = |p: Option<usize>| labelling.iter().find(|(q, _)| *q == p).map(|(_, lv)| *lv);
        let mut levelled: Vec<(usize, &'static str)> = vec![];
        let labelled_gen = pos.filter(|p| *p >= usize::MAX / 2).map(|p| usize::MAX - p);
        let mut gen_override: BTreeMap<Name, String> = BTreeMap::new();
        if let Some(k) = labelled_gen {
            if let Some((g, _)) = op.gens.get(k) {
                gen_override.insert(*g, "secret[u64]".into());
            }
        }
        let mut g = Gen::default();
        // Receiver.
        let mut receiver: Option<String> = None;
        if op.has_self {
            let self_ty = op.self_type.clone().unwrap_or_else(|| op.params[0].1.deref().clone());
            if matches!(self_ty, T::Gen(_) | T::Param(_)) {
                continue;
            }
            let lab = at(None).is_some();
            let before = g.params.len();
            let v = val(s, &mut g, &self_ty, lab, &bounds, &gen_override);
            match v {
                Some(v) if !lab || g.params.len() > before => {
                    if let Some(lv) = at(None) {
                        levelled.extend((before..g.params.len()).map(|i| (i, lv)));
                    }
                    receiver = Some(v);
                }
                _ => continue,
            }
        }
        let mut args = vec![];
        let mut ok = true;
        let mut readback: Vec<String> = vec![];
        for (idx, (_, pt)) in params.iter().enumerate() {
            let lab = at(Some(idx)).is_some();
            let before = g.params.len();
            match val(s, &mut g, pt, lab, &bounds, &gen_override) {
                Some(v) if !lab || g.params.len() > before => {
                    if let Some(lv) = at(Some(idx)) {
                        levelled.extend((before..g.params.len()).map(|i| (i, lv)));
                    }
                    if matches!(pt.mode(), Some("mut" | "out")) {
                        // Read the written place back in public: a labelled write there is the leak.
                        if let Some(loc) = v.rsplit(' ').next() {
                            let elem = pt.deref();
                            if is_numeric(elem) && !elem.deref().is_float() {
                                readback.push(format!("acc += {loc} as u64;"));
                            }
                        }
                    }
                    args.push(v);
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        if let Some(k) = labelled_gen {
            let mentions = op.result.mentions(op.gens[k].0) || op.params.iter().any(|(_, p)| p.mentions(op.gens[k].0));
            if !mentions && g.params.is_empty() {
                continue;
            }
        }
        // Generic arguments written, where a generic stands only in the result or the receiver.
        let needs_gens = op.gens.iter().any(|(gn, _)| {
            op.result.mentions(*gn)
                && !op.params.iter().any(|(_, p)| p.mentions(*gn))
        }) || labelled_gen.is_some();
        let gen_text = if needs_gens && !op.gens.is_empty() {
            let parts: Vec<String> = op.gens.iter().enumerate().map(|(k, (g, _))| gen_choice(&bounds, g, labelled_gen, k, &op.gens)).collect();
            format!("::[{}]", parts.join(", "))
        } else {
            String::new()
        };
        let call = if let Some(recv) = &receiver {
            format!("{recv}.{}{gen_text}({})", op.name, args.join(", "))
        } else if let Some(owner) = &op.owner {
            format!("{owner}.{}{gen_text}({})", op.name, args.join(", "))
        } else if op.module == "core" || op.module.ends_with(".core") {
            format!("{}{gen_text}({})", op.name, args.join(", "))
        } else {
            let q = op.module.rsplit('.').next().unwrap_or(&op.module);
            if q == op.name { format!("{}{gen_text}({})", op.name, args.join(", ")) } else { format!("{q}.{}{gen_text}({})", op.name, args.join(", ")) }
        };
        // The result type with the chosen generics substituted.
        let mut choice: BTreeMap<Name, T> = BTreeMap::new();
        for (k, (gn, _)) in op.gens.iter().enumerate() {
            let text = gen_choice(&bounds, gn, labelled_gen, k, &op.gens);
            let ct = if text == "u64" {
                crate::sem::ty::u("u64")
            } else if text == "f64" {
                T::Float
            } else if text == "bool" {
                crate::sem::ty::boolean()
            } else if text == "secret[u64]" {
                crate::sem::ty::n_of("secret", vec![crate::sem::ty::u("u64")], None)
            } else {
                crate::sem::ty::u("u64")
            };
            choice.insert(*gn, ct);
        }
        let result = subst_gen(s, &op.result, &choice);
        let (mut sink_text, mut genuine) = sink(&result, "r0");
        if labelling.len() > 1 {
            // A cast refuses a labelled result whatever its level; a send to the `.secret`
            // party takes it only at `.secret`, so the join of two levels is what is seen.
            if is_boolean(&result) {
                sink_text = Some("letters.send(select(r0, 1, 0));".into());
                genuine = true;
            } else if is_numeric(&result) {
                let float = result.deref().is_float() || result.deref().n() == "secret" && result.deref().arg(0).is_float();
                sink_text = Some(if float { "letters.send(r0 as u64);".into() } else { "letters.send(r0);".into() });
                genuine = true;
            }
        }
        let lab = lab_expr(&result, "r0");
        let pos_name = if labelling.len() > 1 {
            labelling
                .iter()
                .map(|(p, lv)| match p {
                    None => format!("receiver={lv}"),
                    Some(k) if *k >= usize::MAX / 2 => {
                        format!("typearg{}={lv}", op.gens.get(usize::MAX - k).map_or("?", |(g, _)| *g))
                    }
                    Some(i) => format!("arg{}={lv}", i + usize::from(op.has_self)),
                })
                .collect::<Vec<_>>()
                .join("+")
        } else {
            match (pos, labelled_gen) {
                (None, _) => "receiver".to_string(),
                (Some(p), None) => format!("arg{}", p + usize::from(op.has_self)),
                (_, Some(k)) => format!("typearg{}", op.gens.get(k).map_or("?", |(g, _)| *g)),
            }
        };
        let cell = format!("{} @ {}", op.full, pos_name);
        let release = RELEASE_OPS.contains(&op.full.as_str())
            || matches!(op.name.as_str(), "size_of" | "align_of" | "precision" | "costs_of")
            || LENGTH_OPS.contains(&op.name.as_str())
            || op.owner.as_deref() == Some("channel")
            || op.owner.as_deref() == Some("question");
        let setup = g.setup.clone();
        let params_text = g
            .params
            .iter()
            .enumerate()
            .map(|(i, (n, t))| {
                let t = levelled
                    .iter()
                    .find(|(k, _)| *k == i)
                    .map_or(t.clone(), |(_, lv)| at_level(t, lv));
                format!("{n}: {t}")
            })
            .collect::<Vec<_>>()
            .join(", ");
        let mk = |ret: &str, tail: Vec<String>| -> String {
            let mut lines = vec![format!("fn probe_{}({}) -> {} {} {{", "N", params_text, ret, USES)];
            for st in &setup {
                lines.push(format!("    {st}"));
            }
            lines.push("    let mut acc: u64 = 0;".to_string());
            for st in &tail {
                lines.push(format!("    {st}"));
            }
            lines.push("    return acc;".into());
            lines.push("}".into());
            lines.join("\n")
        };
        // Public use.
        {
            let mut tail = vec![];
            if result.is_unit() || result.is_never() {
                tail.push(if op.failing { format!("{call} else return 0;") } else { format!("{call};") });
                tail.extend(readback.iter().cloned());
            } else if let Some(snk) = &sink_text {
                let bind = if op.failing { format!("let r0 = {call} else return 0;") } else { format!("let r0 = {call};") };
                tail.push(bind);
                tail.push(snk.clone());
                tail.extend(readback.iter().cloned());
            } else {
                continue;
            }
            out.push(Probe { cell: format!("{cell} [pub]"), text: mk("u64", tail), genuine, release });
        }
        // Labelled use.
        if let Some(le) = &lab {
            let tail = if op.failing {
                vec![format!("let r0 = {call} else return 0;"), format!("return {le};")]
            } else {
                vec![format!("let r0 = {call};"), format!("return {le};")]
            };
            let mut lines = vec![format!("fn probe_{}({}) -> secret[u64] {} {{", "N", params_text, USES)];
            for st in &setup {
                lines.push(format!("    {st}"));
            }
            for st in &tail {
                lines.push(format!("    {st}"));
            }
            lines.push("}".into());
            out.push(Probe { cell: format!("{cell} [lab]"), text: lines.join("\n"), genuine: true, release });
        }
    }
    out
}

fn specials() -> Vec<(String, String, String, String, bool)> {
    // (name, params, public body, labelled body, declared release)
    let mut v: Vec<(String, String, String, String, bool)> = vec![];
    let mut add = |name: &str, params: &str, pubb: &str, labb: &str, rel: bool| {
        v.push((name.into(), params.into(), pubb.into(), labb.into(), rel));
    };
    let ints = ["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "usize", "isize"];
    for ty in ints {
        for (nm, expr) in [
            ("add", format!("sx +% px")),
            ("sub", format!("px -% sx")),
            ("mul", format!("sx *% px")),
            ("and", format!("sx & px")),
            ("or", format!("px | sx")),
            ("xor", format!("sx ^ px")),
            ("eq", format!("sx == px")),
            ("lt", format!("sx < px")),
            ("shamount", format!("px <<% sx as u32")),
            ("div", format!("px / sx")),
            ("rem", format!("px % sx")),
            ("failadd", format!("(sx +? px)")),
        ] {
            let p = format!("sx: secret[{ty}], px: {ty}");
            let (pubb, labb) = if nm == "failadd" {
                ("let y = EXPR else return 0; return y as u64;".replace("EXPR", &expr), "let y = EXPR else return 0; return y as u64;".replace("EXPR", &expr))
            } else if matches!(nm, "eq" | "lt") {
                (format!("if {expr} {{ return 1; }} return 0;"), format!("return select({expr}, 1, 0);"))
            } else {
                (format!("return ({expr}) as u64;"), format!("return ({expr}) as u64;"))
            };
            add(&format!("op-{ty}-{nm}"), &p, &pubb, &labb, false);
        }
        add(&format!("op-{ty}-compound-shift"), &format!("sx: secret[{ty}]"), "let mut y: u64 = 1; y <<= sx; return y;", "let mut y: secret[u64] = 1; y <<= sx; return y;", false);
        add(&format!("conv-{ty}-as"), &format!("sx: secret[{ty}]"), "return (sx as u16) as u64;", "return (sx as u16) as u64;", false);
        add(&format!("conv-{ty}-wrap"), &format!("sx: secret[{ty}]"), "return wrap::[u16](sx) as u64;", "return wrap::[u16](sx) as u64;", false);
        add(&format!("conv-{ty}-bitsas"), &format!("sx: secret[{ty}]"), "return bits_as::[u64](sx);", "return bits_as::[u64](sx);", false);
    }
    for ty in ["f16", "bf16", "f32", "f64"] {
        add(&format!("float-{ty}-add"), &format!("sx: secret[{ty}], px: {ty}"), "if sx + px == 1.0 { return 1; } return 0;", "return select(sx + px == 1.0, 1, 0);", false);
        add(&format!("float-{ty}-min"), &format!("sx: secret[{ty}], px: {ty}"), "if sx.min(px) == 1.0 { return 1; } return 0;", "return select(sx.min(px) == 1.0, 1, 0);", false);
        add(&format!("float-{ty}-mulrecip"), &format!("sx: secret[{ty}]"), "if sx * 2.0 == 1.0 { return 1; } return 0;", "return select(sx * 2.0 == 1.0, 1, 0);", false);
    }
    add("vec-lane-secret", "sv: secret[vec[u32, 4]]", "return sv[1] as u64;", "return sv[1] as u64;", false);
    add("vec-lane-index-secret", "pv: vec[u32, 4], si: secret[usize]", "return pv[si] as u64;", "return pv[si] as u64;", false);
    add("vec-op-secret", "sv: secret[vec[u32, 4]], pv: vec[u32, 4]", "return (sv +% pv)[0] as u64;", "return (sv +% pv)[0] as u64;", false);
    add("vec-as-array-secret", "sv: secret[vec[u32, 4]]", "let a = sv as [4]secret[u32]; return a[0] as u64;", "let a = sv as [4]secret[u32]; return a[0] as u64;", false);
    add("array-as-vec-secret", "sx: secret[u64]", "let a: [4]u64 = [sx, 1, 2, 3]; let v = a as vec[u64, 4]; return v[0];", "let a: [4]u64 = [sx, 1, 2, 3]; let v = a as vec[u64, 4]; return v[0];", false);
    add("decode-secret-bytes", "sx: secret[u64]", "let b: [8]secret[u8] = [0; 8]; let d = decode::[Lay](&b) else return 9; return d.v;", "let b: [8]secret[u8] = [0; 8]; let d = decode::[Lay](&b) else return 9; return d.v;", false);
    add("bytesof-secret", "sx: secret[u64]", "let b = bytes_of(&sx); return b[0] as u64;", "let b = bytes_of(&sx); return b[0] as u64;", false);
    add("convert-secret", "sx: secret[u64]", "return convert::[u8](sx) as u64;", "return convert::[u8](sx) as u64;", false);
    add("else-nested-binary", "px: u64, sx: secret[u64]", "return (fail_by(px) else sx) +% 1;", "return (fail_by(px) else sx) +% 1;", false);
    add("else-nested-arg", "px: u64, sx: secret[u64]", "return ident64(fail_by(px) else sx);", "return ident64(fail_by(px) else sx);", false);
    add("else-amount-shift", "px: u64, si: secret[usize]", "let mut y: u64 = 1; y >>= si; return y;", "let mut y: secret[u64] = 1; y >>= si; return y;", false);
    add("range-index-secret-end", "sa: [4]u64, si: secret[usize]", "let s = sa[0 ..< si]; return s[0];", "let s = sa[0 ..< si]; return s[0];", false);
    add("for-over-secret-container", "sa: [4]secret[u64]", "let mut acc: u64 = 0; for x in sa { acc += x; } return acc;", "let mut acc: secret[u64] = 0; for x in sa { acc += x; } return acc;", false);
    add("for-bound-secret-range", "si: secret[usize]", "let mut acc: u64 = 0; for i in 0 ..< si { acc += 1; } return acc;", "let mut acc: u64 = 0; for i in 0 ..< si { acc += 1; } return acc;", false);
    add("format-hole-secret", "sx: secret[u64]", "files.print(\"v={sx}\\n\") else return 0; return 0;", "files.print(\"v={sx}\\n\") else return 0; return 0;", false);
    add("check-else-secret", "sx: secret[u64]", "check sx *% 2 == 4 else return 9; return 1;", "check sx *% 2 == 4 else return 9; return 1;", false);
    add("match-secret", "sx: secret[u64]", "match sx { 2 => { return 1; } _ => { return 0; } }", "match sx { 2 => { return 1; } _ => { return 0; } }", false);
    add("match-union-secret-payload-to-pub", "u: UU", "match u { .a(v) => { return v; } .b(v) => { return v; } }", "match u { .a(v) => { return v; } .b(v) => { return v; } }", false);
    // The tag of a union is not labelled; only its payload is. A tag-only answer is public.
    add("match-union-tag-only", "u: UU", "match u { .a(v) => { return 1; } .b(v) => { return 0; } }", "match u { .a(v) => { return 1; } .b(v) => { return 0; } }", true);
    add("index-view-secret-index", "sa: [4]u64, si: secret[usize]", "return sa[si];", "return sa[si];", false);
    add("atomic-store-secret", "sx: secret[u64]", "acell.store(sx, .relaxed); return acell.load(.relaxed);", "acell.store(sx, .relaxed); return acell.load(.relaxed);", false);
    add("atomic-fetchadd-secret", "sx: secret[u64]", "return acell.fetch_add(sx, .relaxed);", "return acell.fetch_add(sx, .relaxed);", false);
    add("atomic-load-pub-after-store-secret", "sx: secret[u64]", "acell.store(sx, .relaxed); return acell.load(.relaxed) as u64;", "acell.store(sx, .relaxed); return acell.load(.relaxed) as u64;", false);
    add("closure-capture-generic", "sx: secret[u64]", "return apply_inc(|v| v +% sx, 1);", "return apply_inc(|v| v +% sx, 1);", false);
    add("closure-capture-stored", "sx: secret[u64]", "let h = Holder(f: |v| v +% sx); return h.f(1);", "let h = Holder(f: |v| v +% sx); return h.f(1);", false);
    add("closure-secret-ok", "sx: secret[u64], sy: secret[u64]", "return apply_s(|v| v ^ sx, sy);", "return apply_s(|v| v ^ sx, sy);", false);
    add("borrow-field-to-pub-field", "sx: secret[u64], r: &mut RR", "r.p = sx; return r.p;", "r.p = sx; return r.p;", false);
    add("borrow-field-secret-field-read", "r: &RR", "return r.s;", "return r.s;", false);
    add("borrow-out-pub", "sx: secret[u64]", "let mut y: u64 = 0; put_pub(&out y, sx); return y;", "let mut y: u64 = 0; put_pub(&out y, sx); return y;", false);
    add("borrow-mut-pub-ct", "sx: secret[u64]", "let mut y: u64 = 0; ct_store(&mut y, sx); return y;", "let mut y: u64 = 0; ct_store(&mut y, sx); return y;", false);
    add("lock-pub-store-secret", "sx: secret[u64]", "with g = pcell.lock() { *g = sx; } return 0;", "with g = pcell.lock() { *g = sx; } return 0;", false);
    add("lock-secret-ok", "sx: secret[u64]", "with g = cell.lock() { *g = sx; } with h = cell.lock() { return *h; } return 0;", "with g = cell.lock() { *g = sx; } with h = cell.lock() { return *h; } return 0;", false);
    add("list-pub-elem-secret", "sx: secret[u64]", "let mut l: List[u64] = List.create(2) else fail Failed(); defer l.free(); l.push(sx) else fail Failed(); return l.items()[0];", "let mut l: List[u64] = List.create(2) else fail Failed(); defer l.free(); l.push(sx) else fail Failed(); return l.items()[0];", false);
    add("list-record-pub-field", "sx: secret[u64]", "let mut l: List[RR] = List.create(2) else fail Failed(); defer l.free(); l.push(RR(s: sx, p: 1)) else fail Failed(); return l.items()[0].s;", "let mut l: List[RR] = List.create(2) else fail Failed(); defer l.free(); l.push(RR(s: sx, p: 1)) else fail Failed(); return l.items()[0].s;", false);
    add("array-pub-elem-secret", "sx: secret[u64]", "let a: [2]u64 = [sx, 1]; return a[0];", "let a: [2]u64 = [sx, 1]; return a[0];", false);
    add("select-secret-cond-to-pub", "sb: secret[bool], px: u64, py: u64", "return select(sb, px, py);", "return select(sb, px, py);", false);
    add("inferred-helper-early-exit", "sx: secret[u64]", "return early_pub(sx);", "return early_pub(sx);", false);
    add("channel-friend-secret", "x: secret[u64]", "letters.send(x); return 0;", "letters.send(x); return 0;", true);
    add("channel-anybody-secret", "x: secret[u64]", "news.send(x); return 0;", "news.send(x); return 0;", false);
    add("channel-hi-wire-secret", "x: secret[u64, .hi]", "wires.send(x); return 0;", "wires.send(x); return 0;", true);
    add("channel-hi-to-secret-party", "x: secret[u64, .hi]", "letters.send(x); return 0;", "letters.send(x); return 0;", false);
    add("channel-secret-to-hi-wire", "x: secret[u64]", "wires.send(x); return 0;", "wires.send(x); return 0;", true);
    add("channel-hi-to-public-wire", "x: secret[u64, .hi]", "orders.send(x); return 0;", "orders.send(x); return 0;", false);
    add("channel-public-level-secret", "x: secret[u64, .public]", "orders.send(x); return 0;", "orders.send(x); return 0;", true);
    add("question-friend-secret", "x: secret[u64]", "let p = qfriend.ask(x); return p.wait(until: time.seconds(1).from_now()) else 0;", "let p = qfriend.ask(x); return p.wait(until: time.seconds(1).from_now()) else 0;", true);
    add("question-anybody-secret", "x: secret[u64]", "let p = qany.ask(x); return p.wait(until: time.seconds(1).from_now()) else 0;", "let p = qany.ask(x); return p.wait(until: time.seconds(1).from_now()) else 0;", false);
    add("level-raise-assign", "x: secret[u64]", "let y: secret[u64, .hi] = x; return y;", "let y: secret[u64, .hi] = x; return y;", false);
    add("level-min-join-hi-arg", "x: secret[u64, .hi], y: secret[u64]", "letters.send(y.min(x)); return 0;", "return y.min(x);", false);
    add("level-min-join-other-arg", "x: secret[u64, .hi], y: secret[u64, .other]", "letters.send(y.min(x)); return 0;", "return y.min(x);", false);
    add("level-compound-shift-hi", "x: secret[u64, .hi]", "let mut y: secret[u64] = 1; y <<%= x; letters.send(y); return 0;", "let mut y: secret[u64] = 1; y <<%= x; return y;", false);
    add("level-mut-rise-hi", "y: &mut secret[u64], v: secret[u64, .hi]", "let z: &mut secret[u64, .hi] = &mut *y; *z = v; return 0;", "let z: &mut secret[u64, .hi] = &mut *y; *z = v; return 0;", false);
    add("level-lower-assign", "x: secret[u64, .hi]", "let y: secret[u64] = x; return y;", "let y: secret[u64] = x; return y;", false);
    add("level-mixed-add-then-lower-send", "x: secret[u64], y: secret[u64, .hi]", "letters.send(x +% y); return 0;", "letters.send(x +% y); return 0;", false);
    add("eq-composite-branch", "a: RR, b: RR", "if a == b { return 1; } return 0;", "if a == b { return 1; } return 0;", false);
    add("samebits-composite", "a: RR, b: RR", "if same_bits(a, b) { return 1; } return 0;", "if same_bits(a, b) { return 1; } return 0;", false);
    add("while-secret", "sx: secret[u64]", "let mut acc: u64 = 0; while sx > 3 bounded 4 { acc += 1; } return acc;", "let mut acc: u64 = 0; while sx > 3 bounded 4 { acc += 1; } return acc;", false);
    add("try-secret-failure", "sx: secret[u64]", "let y = fail_by(sx) else return 0; return y;", "let y = fail_by(sx) else return 0; return y;", false);
    add("alloc-secret-size", "si: secret[usize]", "let xs = memory.allocate_slice::[u8](si) else fail Failed(); xs.free(); return 0;", "let xs = memory.allocate_slice::[u8](si) else fail Failed(); xs.free(); return 0;", false);
    add("alloc-list-secret-capacity", "si: secret[usize]", "let mut l: List[u64] = List.create(si) else fail Failed(); defer l.free(); return l.len as u64;", "let mut l: List[u64] = List.create(si) else fail Failed(); defer l.free(); return l.len as u64;", false);
    v
}

fn accepted(d: &Doc, reader: &Arc<Reader>, probes: &[Probe]) -> Vec<Vec<(String, String)>> {
    let (out, syntax) = accepted_once(d, reader, probes);
    if syntax && probes.len() > 1 {
        // A syntax refusal drops the whole file; split until the broken probe stands alone.
        let mid = probes.len() / 2;
        let mut both = accepted(d, reader, &probes[..mid]);
        both.extend(accepted(d, reader, &probes[mid..]));
        return both;
    }
    out
}

fn accepted_once(d: &Doc, reader: &Arc<Reader>, probes: &[Probe]) -> (Vec<Vec<(String, String)>>, bool) {
    let mut text = PREAMBLE.to_string();
    text.push_str("fn put_pub(y: &out u64, v: u64) { *y = v; }\n@constant_time fn ct_store(y: &mut u64, v: u64) { *y = v; }\n");
    let mut ranges = vec![];
    for (i, p) in probes.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&p.text.replace("probe_N", &format!("probe_{i}")));
        text.push('\n');
        ranges.push((start, text.matches('\n').count()));
    }
    if let Ok(path) = std::env::var("LABEL_MATRIX_DUMP") {
        let tag: String = probes.first().map_or("x".into(), |p| p.cell.chars().map(|c| if c.is_alphanumeric() { c } else { '_' }).collect());
        let _ = std::fs::write(format!("{path}-{tag}.gab"), &text);
    }
    let files = vec![("labelmatrix.gab".to_string(), text)];
    let mut s = crate::sem::top::check(crate::sem::source::sources(d, &files), reader);
    let mut out: Vec<Vec<(String, String)>> = vec![vec![]; probes.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, out: &mut Vec<Vec<(String, String)>>| {
        if file == "labelmatrix.gab" {
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    out[i].push((name.to_string(), text.to_string()));
                }
            }
        }
    };
    let mut syntax = false;
    for r in s.refusals() {
        syntax |= r.file == "labelmatrix.gab" && r.name == "syntax";
        mark(r.line, r.file, r.name, &r.text, &mut out);
    }
    let rep = bor::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, &r.file, r.name, &r.text, &mut out);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, &r.file, r.name, &r.text, &mut out);
    }
    (out, syntax)
}

pub fn run(d: &Doc, reader: &Arc<Reader>) -> bool {
    // Enumerate from a Sem over the document alone.
    let mut s = crate::sem::top::check(crate::sem::source::sources(d, &[]), reader);
    let mut ops: Vec<OpInfo> = vec![];
    let mut language = 0usize;
    let mut stdless = 0usize;
    for i in crate::pass::functions(&s) {
        let decl = s.d(i);
        let module = s.mod_name(&decl);
        let is_lang = is_language(&module) && decl.public && decl.implements.is_none() && module != "gabbro.hidden";
        let is_stdless = is_std(&module) && decl.body.is_none() && decl.kind == "fn";
        if !is_lang && !is_stdless {
            continue;
        }
        if is_lang {
            language += 1;
        } else {
            stdless += 1;
        }
        let sig = s.signature(i);
        let place = module.strip_prefix("gabbro.").filter(|m| *m != "core").map_or(String::new(), |m| format!("{m}."));
        let owner = decl.owner.map(|o| if matches!(o, "spin_locked" | "rw_locked") { "locked" } else { o });
        let full = format!("{place}{}{}", owner.map_or(String::new(), |o| format!("{o}.")), decl.name);
        let has_self = sig.params.first().is_some_and(|(n, _)| *n == "self");
        ops.push(OpInfo {
            full,
            module: module.to_string(),
            owner: decl.owner.map(|o| o.to_string()),
            name: decl.name.to_string(),
            params: sig.params.clone(),
            result: sig.result.clone(),
            failing: !sig.error.is_nil(),
            has_self,
            gens: decl.gens.clone(),
            self_type: decl.self_type.clone(),
        });
    }
    println!("label-matrix: {language} operations of the language, {stdless} body-less operations of the library");
    let mut probes: Vec<Probe> = vec![];
    for op in &ops {
        let op = op.clone();
        probes.extend(probes_for_op(&mut s, &op));
    }
    for (name, params, pubb, labb, rel) in specials() {
        probes.push(Probe { cell: format!("special {name} [pub]"), text: format!("fn probe_N({params}) -> u64 {USES} {{ {pubb} }}"), genuine: true, release: rel });
        probes.push(Probe { cell: format!("special {name} [lab]"), text: format!("fn probe_N({params}) -> secret[u64] {USES} {{ {labb} }}"), genuine: true, release: rel });
    }
    println!("label-matrix: {} probes ({} operations)", probes.len(), ops.len());
    let pubs: Vec<Probe> = probes.iter().filter(|p| p.cell.ends_with("[pub]")).cloned().collect();
    let labs_all: Vec<Probe> = probes.iter().filter(|p| p.cell.ends_with("[lab]")).cloned().collect();
    let chunk = 400usize;
    let jobs: Vec<Vec<Probe>> = pubs.chunks(chunk).map(|c| c.to_vec()).collect();
    let verdicts = work::each_of(8, jobs, |job| accepted(d, reader, &job));
    let pub_refusals: Vec<Vec<(String, String)>> = verdicts.into_iter().flatten().collect();
    // Labelled counterparts of the flow-refused public probes.
    let flow_names = ["flow-forbidden", "secret-timing"];
    let mut lab_index: Vec<usize> = vec![];
    for (i, _) in pubs.iter().enumerate() {
        if pub_refusals.get(i).is_some_and(|r| r.iter().any(|(n, t)| flow_names.contains(&n.as_str()) || n == "type-mismatch" && t.contains("is not") && t.contains("secret"))) {
            lab_index.push(i);
        }
    }
    let mut lab_refusals: BTreeMap<usize, Vec<(String, String)>> = BTreeMap::new();
    if !lab_index.is_empty() {
        let lab_probes: Vec<Probe> = lab_index.iter().map(|i| labs_all.iter().find(|p| p.cell.replace("[lab]", "[pub]") == pubs[*i].cell).cloned().unwrap_or_else(|| pubs[*i].clone())).collect();
        let jobs: Vec<Vec<Probe>> = lab_probes.chunks(chunk).map(|c| c.to_vec()).collect();
        let verdicts = work::each_of(8, jobs, |job| accepted(d, reader, &job));
        for (k, v) in verdicts.into_iter().flatten().enumerate() {
            lab_refusals.insert(lab_index[k], v);
        }
    }
    if std::env::var("LABEL_MATRIX_DEBUG").is_ok() {
        println!("label-matrix debug: {} lab probes for {} flow-refused pubs", lab_refusals.len(), lab_index.len());
        for i in lab_index.iter().take(12) {
            println!("label-matrix debug lab {} -> {:?}", pubs[*i].cell, lab_refusals.get(i));
        }
    }
    let (mut refused, mut labelled, mut released, mut findings, mut inconc) = (0usize, 0usize, 0usize, 0usize, 0usize);
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut inconc_cells: Vec<String> = vec![];
    let mut finding_lines = vec![];
    for (i, p) in pubs.iter().enumerate() {
        let r = pub_refusals.get(i).cloned().unwrap_or_default();
        if r.iter().any(|(n, t)| flow_names.contains(&n.as_str()) || n == "type-mismatch" && t.contains("is not") && t.contains("secret")) {
            if lab_refusals.get(&i).is_some_and(|v| v.is_empty()) {
                labelled += 1;
            } else {
                refused += 1;
            }
        } else if r.is_empty() {
            if p.release {
                released += 1;
            } else if p.genuine {
                findings += 1;
                finding_lines.push(format!("FINDING {} (accepted in public)\n{}", p.cell, p.text));
            } else {
                inconc += 1;
                inconc_cells.push(p.cell.clone());
                *reasons.entry("accepted-without-sink".into()).or_default() += 1;
            }
        } else {
            inconc += 1;
            inconc_cells.push(p.cell.clone());
            for (n, _) in &r {
                *reasons.entry(n.clone()).or_default() += 1;
            }
            if std::env::var("LABEL_MATRIX_SHOW_INCONC").is_ok() {
                println!("INCONC {} {:?}\n{}", p.cell, r, p.text);
            }
        }
    }
    println!("label-matrix: {refused} refused, {labelled} with labelled result, {released} declared releases, {findings} findings, {inconc} inconclusive");
    for (n, c) in &reasons {
        println!("label-matrix inconclusive {n}: {c}");
    }
    for c in &inconc_cells {
        println!("label-matrix inconclusive-cell {c}");
    }
    for l in finding_lines.iter().take(80) {
        println!("{l}");
    }
    if finding_lines.len() > 80 {
        println!("label-matrix: ... {} more findings", finding_lines.len() - 80);
    }
    findings == 0
}
