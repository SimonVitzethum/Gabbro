//! What a target, a policy or a stack has too little of: instances without end, the stack of an entry, rights that no
//! table has, rows of memory between domains, the code of a kernel beside the arguments of another.
use super::super::Func;
use super::Cx;
use crate::base::ast::{Bind, Ep, Sk, K};
use crate::base::name::Name;
use crate::base::rx::rx;
use crate::sem::ty::*;
use crate::sem::typ::literal_value;
use crate::sem::Decl;
use std::sync::Arc;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// One call in a body: whom it calls, the expression it calls through, and its arguments.
struct Site {
    callee: Option<Di>,
    call: Ep,
    via: Ep,
    args: Vec<(Option<Name>, Ep)>,
    method: bool,
    /// The type a `for` goes over, whose `next` this is.
    next: Option<T>,
}

/// What the calls of a body stand for, where they are known in that body: the named
/// functions its locals and record fields were built or set with, by function.
struct Flow {
    sites: HashMap<Di, Vec<Site>>,
    locals: HashMap<Di, HashMap<String, Di>>,
    fields: HashMap<(Di, String), Di>,
}

pub fn check(x: &mut Cx) {
    // Frames are counted per instance, as they are called: a generic
    // function's frame is that of the instance on the way (`frame_of`).
    let mut frames = Frames { cache: HashMap::new(), instances: HashMap::new() };
    for f in x.all.clone() {
        if x.mine(&f) {
            instances(x, &f);
            rights(x, &f);
        }
    }
    // What may stand for a function type, from every giving in the program. The
    // representative of a function type is made anew wherever it is read, so the
    // type is known by its module and name.
    let cand = super::ways::values(x.s);
    // The calls of every body, with what their function values stand for there.
    let mut flow = Flow { sites: HashMap::new(), locals: HashMap::new(), fields: HashMap::new() };
    for di in 0..x.s.decls.len() as u32 {
        let di = Di(di);
        if x.s.d(di).kind != "fn" || x.s.d(di).body.is_none() {
            continue;
        }
        x.s.effects(di);
        let Some(body) = x.s.known(di).body.clone() else { continue };
        let mut sites = vec![];
        super::ways::each_run(&body, &mut |e| {
            let info = x.s.i(e).clone();
            if let Some(n) = info.next {
                let next = Some(info.ty.deref().clone());
                sites.push(Site { callee: Some(n), call: e.clone(), via: e.clone(), args: vec![], method: true, next });
            }
            let Some((via, args)) = e.call() else { return };
            let callee = info.func.or_else(|| match &x.s.i(via).ty {
                T::Fn(d) | T::Method(d, ..) => Some(*d),
                T::N(_, _, Some(d), _) if x.s.is_function_type(*d) => Some(*d),
                _ => None,
            });
            sites.push(Site { callee, call: e.clone(), via: via.clone(), args: args.clone(), method: info.receiver.is_some(), next: None });
        });
        flow.sites.insert(di, sites);
        {
            let body2 = body.clone();
            super::ways::each_run(&body2, &mut |e| {
                let info = x.s.i(e);
                let Some(bound) = &info.bound else { return };
                if bound.values().any(|v| v.has_gen()) {
                    return;
                }
                let mut targets: Vec<Di> = vec![];
                if let Some(c) = info.func {
                    targets.push(c);
                }
                if let Some(c) = info.ctor {
                    targets.push(c);
                }
                if let Some((via, _)) = e.call() {
                    match &x.s.i(via).ty {
                        T::Fn(d) | T::Method(d, ..) => targets.push(*d),
                        T::N(_, _, Some(d), _) if x.s.is_function_type(*d) => {
                            let dd = x.s.d(*d);
                            if let Some(set) = cand.get(&(dd.m.0, dd.name.to_string())) {
                                targets.extend(set.iter().copied());
                            }
                        }
                        _ => {}
                    }
                }
                let v: Bound = bound.iter().map(|(k, v)| (*k, v.clone())).collect();
                for c in targets {
                    let list = frames.instances.entry(c).or_default();
                    if !list.contains(&v) {
                        list.push(v.clone());
                    }
                }
            });
        }
        let flat: HashMap<String, Di> = crate::pass::steps::local_bindings(x.s, di, &body)
            .into_iter()
            .map(|((_, n), g)| (n.to_string(), g))
            .collect();
        flow.locals.insert(di, flat);
        flow.fields.extend(crate::pass::steps::field_bindings(x.s, di, &body));
    }
    let mut memo: HashMap<Di, u64> = HashMap::new();
    let handler_list = handler_needs(x, &mut frames, &cand, &flow, &mut memo);
    let mut handler_cache: HashMap<Mi, u64> = HashMap::new();
    for f in x.all.clone() {
        if x.mine(&f) {
            stack(x, &f, &mut frames, &cand, &flow, &handler_list, &mut handler_cache, &mut memo);
        }
    }
    pools(x, &mut frames, &cand, &flow, &handler_list, &mut handler_cache, &mut memo);
    for f in x.all.clone() {
        if x.s.d(f.i).interface.is_none() {
            continue;
        }
        let mut need: u64 = 0;
        for h in super::ways::runs(x.s, f.i, None) {
            if h != f.i {
                need = need.max(deepest_entry(x, h, &mut frames, &cand, &flow, &mut memo));
            }
        }
        if need > 0 {
            let iface = x.s.d(f.i).interface.map(|i| x.s.d(i));
            let key = format!(
                "{}|{}|{}",
                iface.map_or_else(|| x.s.mod_name(&f.d).to_string(), |d| x.s.mod_name(&d).to_string()),
                f.d.owner.unwrap_or(""),
                f.d.name
            );
            if let Ok(mut m) = MODULE_NEEDS.lock() {
                let e = m.entry(key).or_insert(0);
                *e = (*e).max(need);
            }
        }
    }
    let every: Vec<_> = x.s.all_mods().flat_map(|m| x.s.m(m).all()).map(|i| x.s.d(i)).collect();
    for m in x.programs.clone() {
        rows(x, m, &every);
        kernels(x, m);
    }
    count(x);
}

/// A generic function that comes back to itself with a larger type has instances without end.
fn instances(x: &mut Cx, f: &Func) {
    let gens = f.d.gen_names();
    let mut found = None;
    f.each_expr(&mut |e| {
        let i = x.s.i(e);
        let (Some(to), Some(b)) = (i.func, &i.bound) else { return };
        if e.call().is_none() || to != f.i && !x.reaches(to, f.i) {
            return;
        }
        let larger = |t: &T| !matches!(t, T::Gen(_)) && gens.iter().any(|g| t.mentions(g));
        if let Some((g, t)) = b.iter().find(|(_, t)| larger(t)) {
            found.get_or_insert((e.l, format!("{g} = {t} in each round")));
        }
    });
    if let Some((l, text)) = found {
        x.r.refuse(&f.d, l, "limit-exceeded", text);
    }
}

/// Every instance that a function without parameters needs: how deep one is made by another, and how many there are.
fn count(x: &mut Cx) {
    const DEEPEST: usize = 16;
    let all: BTreeMap<Di, Func> = x.all.iter().map(|f| (f.i, f.clone())).collect();
    let most = x.programs.clone().into_iter().filter_map(|m| x.s.policy_number(m, "instances")).min().unwrap_or(4096);
    let mut makes: BTreeMap<Di, Vec<(usize, Di, Bound)>> = BTreeMap::new();
    for f in all.values() {
        let mut v = vec![];
        f.each_expr(&mut |e| {
            let i = x.s.i(e);
            let (Some(to), Some(b)) = (i.func, &i.bound) else { return };
            if e.call().is_some() && !x.s.d(to).gens.is_empty() {
                v.push((e.l, to, (**b).clone()));
            }
        });
        makes.insert(f.i, v);
    }
    if let Some(d) = x.ways.endless.map(|i| x.s.d(i)) {
        x.r.refuse_whole(&d, "limit-exceeded", "its instances have no end");
        return;
    }
    let mut seen = BTreeSet::new();
    let mut open: VecDeque<(Di, Bound, usize)> =
        all.values().filter(|f| f.d.gens.is_empty()).map(|f| (f.i, Bound::new(), 0)).collect();
    while let Some((i, b, depth)) = open.pop_front() {
        for (l, to, with) in makes.get(&i).into_iter().flatten() {
            let bound: Bound = with.iter().map(|(k, t)| (*k, x.s.subst(t, &b))).collect();
            let key = bound.values().map(|t| t.to_string()).collect::<Vec<_>>().join(", ");
            if !seen.insert((*to, key)) {
                continue;
            }
            if depth == DEEPEST || seen.len() > most {
                let text = if depth == DEEPEST { "deeper than 16".into() } else { format!("more than {most}") };
                x.r.refuse(&all[&i].d, *l, "limit-exceeded", text);
                return;
            }
            open.push_back((*to, bound, depth + 1));
        }
    }
}

/// The tables of a processor have no page that a space or a guest may write and not read.
fn rights(x: &mut Cx, f: &Func) {
    let mut found = vec![];
    f.each_expr(&mut |e| {
        if let K::Lend(..) = &e.k {
            let t = x.s.i(e).ty.to_string();
            if rx(r"\b(space|guest), \.write\]").is(&t) {
                found.push((e.l, t));
            }
        }
    });
    for (l, t) in found {
        x.r.refuse(&f.d, l, "capability-missing", t);
    }
}

/// What a call saves besides the variables: the registers and the address it returns to.
const SAVED: u64 = 128;

/// The frames counted so far, by declaration and the types the instance is
/// called with (`None` where a size in it is not known), with every concrete
/// instance the program calls, for the abstract walks (a `dyn`, a candidate
/// through a value) that cannot name their instance.
struct Frames {
    cache: HashMap<(Di, String), Option<u64>>,
    instances: HashMap<Di, Vec<Bound>>,
}

/// A rule of the stack check switched off, for `stack-fuzz` planted errors.
pub fn stack_plant() -> u8 {
    static P: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *P.get_or_init(|| std::env::var("GAB_PLANT_STACK").ok().and_then(|v| v.parse().ok()).unwrap_or(0))
}

/// The frame if no register held a variable: more than any translation needs.
/// Counted besides the parameters and the `let`s: the place of a result given
/// by value (in this frame or the caller's, on the stack either way while this
/// runs), the slots of names bound by patterns, `for` and `with` that no `let`
/// holds, and the temporaries of a statement. A temporary lives to the end of
/// its statement (section 23), so the temporaries of one statement add up and
/// the frame takes the most over its statements. A size that is not known
/// makes the frame unknown (`None`): it is refused as too small wherever a
/// stack is measured against it, never counted as nothing.
/// Names whose values are one word pair wherever they stand: owners and
/// handles to memory or work elsewhere, never the memory itself.
const WORD_PAIR: [&str; 14] = [
    "own", "lent", "common", "pages", "moving", "ticket", "started", "execution", "pending", "channel", "question",
    "signed_question", "session", "link",
];

/// The parts of a record, union or layout, counted whether a reader may
/// name them or not: the prepared fields where `members_of` has none.
fn parts_of(x: &mut Cx, i: Di, t: &T) -> Vec<T> {
    let parts = x.s.members_of(i, t);
    if !parts.is_empty() {
        return parts;
    }
    let d = x.s.d(i).clone();
    let fields = x.s.fields(i).clone();
    let b: Bound = d.gens.iter().map(|g| g.0).zip(t.args().iter().cloned()).collect();
    fields.iter().map(|(_, ft)| x.s.subst(ft, &b)).collect()
}

/// A length expression at an instance: numbers, the instance's constants,
/// constants of module `m` (the module the type stands in), `size_of`, and
/// `+ - * / % << >>` with parentheses. Nothing else names a length.
fn eval_len(x: &mut Cx, expr: &str, types: &Bound, m: Mi) -> Option<u64> {
    fn ws(s: &str, pos: &mut usize) {
        while s.as_bytes().get(*pos).is_some_and(|c| c.is_ascii_whitespace()) {
            *pos += 1;
        }
    }
    fn eat(s: &str, pos: &mut usize, tok: &str) -> bool {
        ws(s, pos);
        if s[*pos..].starts_with(tok) {
            *pos += tok.len();
            true
        } else {
            false
        }
    }
    fn ident(s: &str, pos: &mut usize) -> Option<String> {
        ws(s, pos);
        let bytes = s.as_bytes();
        let start = *pos;
        while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
            *pos += 1;
        }
        if *pos == start {
            return None;
        }
        let mut name = s[start..*pos].to_string();
        loop {
            let save = *pos;
            ws(s, pos);
            if *pos < bytes.len() && bytes[*pos] == b'.' && bytes.get(*pos + 1).is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_') {
                *pos += 1;
                let st = *pos;
                while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
                    *pos += 1;
                }
                name.push('.');
                name.push_str(&s[st..*pos]);
            } else {
                *pos = save;
                break;
            }
        }
        Some(name)
    }
    fn atom(x: &mut Cx, s: &str, pos: &mut usize, types: &Bound, m: Mi) -> Option<i128> {
        ws(s, pos);
        let bytes = s.as_bytes();
        if *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
            let start = *pos;
            while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
                *pos += 1;
            }
            let text: String = s[start..*pos].chars().filter(|c| *c != '_').collect();
            return if let Some(hex) = text.strip_prefix("0x") {
                i128::from_str_radix(hex, 16).ok()
            } else {
                text.parse::<i128>().ok()
            };
        }
        let name = ident(s, pos)?;
        if name == "size_of" {
            if !eat(s, pos, "::") || !eat(s, pos, "[") {
                return None;
            }
            ws(s, pos);
            let start = *pos;
            while *pos < bytes.len() && bytes[*pos] != b']' {
                *pos += 1;
            }
            let inner = s[start..*pos].trim().to_string();
            if !eat(s, pos, "]") || !eat(s, pos, "(") || !eat(s, pos, ")") {
                return None;
            }
            let t = match types.get(&crate::base::name::name(&inner)) {
                Some(t) => t.clone(),
                None => {
                    let head = inner.split('[').next().unwrap_or("").trim();
                    let mut found = None;
                    for kind in ["record", "layout", "union", "type"] {
                        if let Some(d) = x.s.find_kind(m, crate::base::name::name(head), kind) {
                            found = Some(d);
                            break;
                        }
                    }
                    T::N(crate::base::name::name(head), vec![].into(), found, None)
                }
            };
            let t = x.s.subst(&t, types);
            return match x.s.size(&t) {
                Some(s) => Some(s as i128),
                None => est(x, &t, &[], m, types).map(|v| v as i128),
            };
        }
        if let Some(v) = types.get(&crate::base::name::name(&name)) {
            return match v {
                T::Const(c) => eval_len(x, c, types, m).map(|v| v as i128),
                T::Gen(g) if *g == crate::base::name::name(&name) => None,
                other => other.to_string().parse::<i128>().ok(),
            };
        }
        if let Some((head, tail)) = name.rsplit_once('.') {
            for mm in x.s.all_mods() {
                let mn = x.s.m(mm).name;
                if mn == crate::base::name::name(head) || mn.to_string().ends_with(&format!(".{head}")) {
                    if let Some(d) = x.s.find_kind(mm, crate::base::name::name(tail), "const") {
                        // A target constant without a value in the text
                        // (`cpu.vector_state_bytes`): named guess, a word
                        // pair; the build's measured frames are the backstop.
                        let Some(de) = crate::sem::typ::expr_of(&x.s.d(d)) else { return Some(16) };
                        let dm = x.s.d(d).m;
                        return eval_len(x, &crate::sem::typ::len_text(&de), types, dm).map(|v| v as i128);
                    }
                }
            }
            return None;
        }
        if let Some(d) = x.s.find_kind(m, crate::base::name::name(&name), "const") {
            match crate::sem::typ::expr_of(&x.s.d(d)) {
                None => return Some(16),
                Some(de) => {
                    let dm = x.s.d(d).m;
                    return eval_len(x, &crate::sem::typ::len_text(&de), types, dm).map(|v| v as i128);
                }
            }
        }
        let v = x.s.value_of(Some(m), &name);
        v.parse::<i128>().ok()
    }
    fn unary(x: &mut Cx, s: &str, pos: &mut usize, types: &Bound, m: Mi) -> Option<i128> {
        if eat(s, pos, "-") {
            return unary(x, s, pos, types, m)?.checked_neg();
        }
        if eat(s, pos, "+") {
            return unary(x, s, pos, types, m);
        }
        if eat(s, pos, "(") {
            let v = parse_expr(x, s, pos, types, m)?;
            if !eat(s, pos, ")") {
                return None;
            }
            return Some(v);
        }
        atom(x, s, pos, types, m)
    }
    fn mul(x: &mut Cx, s: &str, pos: &mut usize, types: &Bound, m: Mi) -> Option<i128> {
        let mut v = unary(x, s, pos, types, m)?;
        loop {
            if eat(s, pos, "*") {
                v = v.checked_mul(unary(x, s, pos, types, m)?)?;
            } else if eat(s, pos, "/") {
                let r = unary(x, s, pos, types, m)?;
                if r == 0 {
                    return None;
                }
                v = v.checked_div(r)?;
            } else if eat(s, pos, "%") {
                let r = unary(x, s, pos, types, m)?;
                if r == 0 {
                    return None;
                }
                v = v.checked_rem(r)?;
            } else {
                return Some(v);
            }
        }
    }
    fn add(x: &mut Cx, s: &str, pos: &mut usize, types: &Bound, m: Mi) -> Option<i128> {
        let mut v = mul(x, s, pos, types, m)?;
        loop {
            if eat(s, pos, "+") {
                v = v.checked_add(mul(x, s, pos, types, m)?)?;
            } else if eat(s, pos, "-") {
                v = v.checked_sub(mul(x, s, pos, types, m)?)?;
            } else {
                return Some(v);
            }
        }
    }
    fn parse_expr(x: &mut Cx, s: &str, pos: &mut usize, types: &Bound, m: Mi) -> Option<i128> {
        let mut v = add(x, s, pos, types, m)?;
        loop {
            if eat(s, pos, "<<") {
                let r = add(x, s, pos, types, m)?;
                v = v.checked_shl(r as u32)?;
            } else if eat(s, pos, ">>") {
                let r = add(x, s, pos, types, m)?;
                v = v.checked_shr(r as u32)?;
            } else {
                return Some(v);
            }
        }
    }
    let mut pos = 0usize;
    let v = parse_expr(x, expr, &mut pos, types, m)?;
    ws(expr, &mut pos);
    if pos != expr.len() {
        return None;
    }
    u64::try_from(v).ok()
}

fn est(x: &mut Cx, t: &T, seen: &[Name], m: Mi, types: &Bound) -> Option<u64> {

    let round = |s: u64| s.div_ceil(8).saturating_mul(8);
    if stack_plant() == 4 {
        return Some(if t.is_ref() { 16 } else { round(x.s.size(t).unwrap_or(16)) });
    }
    if t.is_ref() {
        return Some(16);
    }
    if let Some(s) = x.s.size(t) {
        return Some(round(s));
    }
    match t.deref() {
        T::Array(n, e) => {
            let len = eval_len(x, n, types, m)?;
            Some(est(x, e, seen, m, types)?.saturating_mul(len))
        }
        T::Tuple(ps) => {
            let mut sum: u64 = 0;
            for (_, p) in &**ps {
                sum = sum.saturating_add(est(x, p, seen, m, types)?);
            }
            Some(sum)
        }
        // A generic parameter an abstract walk did not bind counts a word
        // pair here; `frame_of` bounds it by the concrete instances, whose
        // slots are exact. (Named guess: with no concrete instance in the
        // program the word pair stands.)
        T::Gen(_) => Some(16),
        T::Slice(_) | T::Fn(_) | T::Method(..) | T::Dyn(_) | T::Nil | T::Any | T::Const(_) | T::Int | T::Float | T::Word(_)
        | T::Mod(_) | T::Platform(_) | T::Param(_) | T::Entry(..) | T::Case(..) => Some(16),
        T::Session(_, _, t) | T::With(t, _) => est(x, t, seen, m, types),
        T::Outcome(a, b) => {
            let ra = est(x, a, seen, m, types)?;
            let rb = est(x, b, seen, m, types)?;
            Some(ra.max(rb))
        }
        T::N(..) => {
            if WORD_PAIR.contains(&t.n().as_ref()) {
                return Some(16);
            }
            match t.decl() {
                Some(i) => {
                    let d = x.s.d(i).clone();
                    if seen.contains(&d.name) {
                        // A cycle only through an owner or a borrow, whose
                        // place is above: a word pair there.
                        return Some(16);
                    }
                    let mut seen2: Vec<Name> = seen.to_vec();
                    seen2.push(d.name);
                    let parts = parts_of(x, i, t);
                    if d.kind == "union" {
                        if parts.is_empty() {
                            // Cases without a payload: the tag alone.
                            return Some(16);
                        }
                        let mut best: Option<u64> = None;
                        for p in &parts {
                            let s = est(x, p, &seen2, d.m, types)?;
                            best = Some(best.map_or(s, |b: u64| b.max(s)));
                        }
                        Some(best.unwrap_or(16).saturating_add(16))
                    } else if matches!(d.kind, "record" | "layout") {
                        if parts.is_empty() {
                            if d.parts.is_empty() {
                                return Some(8);
                            }
                            return None;
                        }
                        let mut sum: u64 = 0;
                        for p in &parts {
                            sum = sum.saturating_add(est(x, p, &seen2, d.m, types)?);
                        }
                        Some(sum)
                    } else {
                        // A type with no parts to count here (an alias, a
                        // function type): a word pair.
                        Some(16)
                    }
                }
                None => Some(16),
            }
        }
        _ => None,
    }
}

/// The temporaries one expression tree leaves standing to the end of its
/// statement: the outermost arrays, records and calls whose result is a
/// wide value, each counted once. `direct` holds the expressions whose place
/// is a `let`, assignment or result already counted.
fn temp_sum(x: &mut Cx, e: &Ep, direct: &BTreeSet<u32>, types: &Bound, m: Mi) -> Option<u64> {
    let wide = matches!(e.k, K::Arr(..) | K::Rep(..) | K::Call(..)) && !direct.contains(&e.id);
    if wide {
        let t = x.s.subst(&x.s.i(e).ty.clone(), types);
        let s = est(x, &t, &[], m, types)?;
        if s > 16 {
            return Some(s);
        }
    }
    if stack_plant() == 8 {
        // Planted: only the largest single array counts (the old rule).
        return Some(0);
    }
    let mut sum: u64 = 0;
    for p in e.parts() {
        sum = sum.saturating_add(temp_sum(x, p, direct, types, m)?);
    }
    Some(sum)
}

fn inst_key(types: &Bound) -> String {
    types.iter().map(|(n, t)| format!("{n}={t};")).collect()
}

fn frame_of(x: &mut Cx, i: Di, types: &Bound, frames: &mut Frames) -> Option<u64> {
    let types: &Bound = if stack_plant() == 7 { &Bound::new() } else { types };
    let key = inst_key(types);
    if let Some(v) = frames.cache.get(&(i, key.clone())) {
        return *v;
    }
    let v = frame_inst(x, i, types);
    // Standing in the cache before the abstract maximum below walks the
    // instances, so a cycle of instances finds this frame and stops.
    frames.cache.insert((i, key.clone()), v);
    let is_abstract = stack_plant() != 7
        && (x.s.d(i).gens.iter().any(|g| !types.contains_key(&g.0)) || types.values().any(|v| v.has_gen()));
    let v = if is_abstract {
        // No instance is named here (a `dyn`, a candidate through a value):
        // the frame is the largest concrete instance in the program, and
        // or the abstract one where there is none.
        let insts: Vec<Bound> = frames.instances.get(&i).cloned().unwrap_or_default();
        let mut best = v;
        for conc in &insts {
            match frame_of(x, i, conc, frames) {
                Some(f) => best = Some(best.map_or(f, |b: u64| b.max(f))),
                None => {
                    best = None;
                    break;
                }
            }
        }
        best
    } else {
        v
    };
    frames.cache.insert((i, key), v);
    v
}

fn frame_inst(x: &mut Cx, i: Di, types: &Bound) -> Option<u64> {
    let f = Func::of(x.s, i);
    fn slot(x: &mut Cx, t: &T, types: &Bound, m: Mi) -> Option<u64> {
        let r = est(x, &x.s.subst(t, types), &[], m, types);
        r
    }
    let mut sum: u64 = SAVED;
    for p in &f.sig.params {
        match slot(x, &p.1, types, f.d.m) {
            Some(s) => sum = sum.saturating_add(s.max(8)),
            None => {  return None; }
        }
    }
    if stack_plant() != 4 {
        let r = slot(x, &f.sig.result, types, f.d.m)?;
        if r > 16 {
            sum = sum.saturating_add(r);
        }
    }
    fn bind_names(b: &Bind, into: &mut BTreeSet<Name>) {
        match b {
            Bind::Name { n, .. } => {
                into.insert(*n);
            }
            Bind::Parts(ps) => ps.iter().for_each(|(_, b)| bind_names(b, into)),
            Bind::Skip => {}
        }
    }
    let mut held: BTreeSet<Name> = f.sig.params.iter().map(|p| p.0).collect();
    // A value written straight into a `let`, a result or an assignment takes
    // that place, not a temporary besides it.
    let mut direct: BTreeSet<u32> = BTreeSet::new();
    let mut failed = false;
    f.each(&mut |s| {
        match &s.k {
            Sk::Let { b, v: Some(v), .. } => {
                bind_names(b, &mut held);
                match slot(x, &x.s.i(v).ty.clone(), types, f.d.m) {
                    Some(s) => sum = sum.saturating_add(s.max(8)),
                    None => failed = true,
                }
                direct.insert(v.id);
            }
            Sk::Return { v: Some(v), .. } => {
                direct.insert(v.id);
            }
            Sk::Assign { v, .. } => {
                direct.insert(v.id);
            }
            _ => {}
        }
    });
    if failed {
        return None;
    }
    let mut bound: BTreeMap<Name, u64> = BTreeMap::new();
    let mut temp: u64 = 0;
    if stack_plant() == 8 {
        if let Some(body) = &f.body {
            super::ways::each_run(body, &mut |e| {
                if matches!(e.k, K::Arr(..) | K::Rep(..)) && !direct.contains(&e.id) {
                    if let Some(s) = est(x, &x.s.subst(&x.s.i(e).ty.clone(), types), &[], f.d.m, types) {
                        temp = temp.max(s);
                    }
                }
            });
        }
    } else {
        // The most temporaries standing at once: per statement, to its end.
        let mut bad = false;
        f.each(&mut |s| {
            if bad || s.said {
                return;
            }
            let mut stmt: u64 = 0;
            for e in s.exprs() {
                let clauses: Vec<u32> = if let Sk::Loop(l) = &s.k { l.clauses.iter().map(|c| c.1.id).collect() } else { vec![] };
                let _ = &clauses;
                match temp_sum(x, e, &direct, types, f.d.m) {
                    Some(v) => stmt = stmt.saturating_add(v),
                    None => bad = true,
                }
            }
            temp = temp.max(stmt);
        });
        if bad {
            return None;
        }
        if let Some(body) = &f.body {
            let mut bad2 = false;
            super::ways::each_run(body, &mut |e| {
                if let K::Id(n) = &e.k {
                    if held.contains(n)
                        || x.s.find_kind(f.d.m, n, "static").is_some()
                        || x.s.find_kind(f.d.m, n, "const").is_some()
                        || ["record", "layout", "union", "type", "fn", "interface"].iter().any(|k| x.s.find_kind(f.d.m, n, k).is_some())
                    {
                        return;
                    }
                    match est(x, &x.s.subst(&x.s.i(e).ty.clone(), types), &[], f.d.m, types) {
                        Some(s) if s > 16 => {
                            let v = bound.entry(*n).or_insert(0);
                            *v = (*v).max(s);
                        }
                        Some(_) => {}
                        None => bad2 = true,
                    }
                }
            });
            if bad2 {
                return None;
            }
        }
    }
    if stack_plant() != 4 {
        sum = sum.saturating_add(bound.values().sum::<u64>()).saturating_add(temp);
    }
    let mult = super::ways::deepest_round(x, &f).unwrap_or(1);
    Some(sum.saturating_mul(mult))
}

/// The need of every handler that meets a context on its stack, by its module:
/// `(module, is exception, priority, need)`. A handler with a stack of its own
/// stands on that stack, not on the one it meets.
fn handler_needs(x: &mut Cx, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, memo: &mut HashMap<Di, u64>) -> Vec<(Mi, bool, i128, u64)> {
    let mut out = vec![];
    for f in x.all.clone() {
        let Some((kind, args)) = f.on() else { continue };
        if args.iter().any(|a| a.0 == Some("stack")) {
            continue;
        }
        match kind {
            "interrupt" => {
                let at = args.iter().find(|a| a.0 == Some("priority")).and_then(|a| literal_value(&a.1)).unwrap_or(0);
                let need = deepest_entry(x, f.i, frames, cand, flow, memo);
                out.push((f.d.m, false, at, need));
            }
            "exception" => {
                let need = deepest_entry(x, f.i, frames, cand, flow, memo);
                out.push((f.d.m, true, 0, need));
            }
            _ => {}
        }
    }
    out
}

/// What an interrupt or an exception adds on the stack of a context in module
/// `m`: the largest handler of each priority in `m` and the modules it uses
/// (a nested one of higher priority meets a handler that yielded), and the
/// largest exception handler, which runs in the faulting context.
fn handler_add(x: &mut Cx, m: Mi, list: &[(Mi, bool, i128, u64)], cache: &mut HashMap<Mi, u64>) -> u64 {
    if stack_plant() == 1 {
        return 0;
    }
    if let Some(v) = cache.get(&m) {
        return *v;
    }
    let mut seen: BTreeSet<Mi> = BTreeSet::new();
    let mut open = vec![m];
    while let Some(q) = open.pop() {
        if !seen.insert(q) {
            continue;
        }
        for (_, p, _) in x.s.m(q).uses.clone() {
            if let Some(r) = x.s.module_at(&p) {
                open.push(r);
            }
            if p.len() > 1 {
                if let Some(r) = x.s.module_at(&p[..p.len() - 1]) {
                    open.push(r);
                }
            }
        }
    }
    let mut by_priority: BTreeMap<i128, u64> = BTreeMap::new();
    let mut exception: u64 = 0;
    for (hm, is_exc, at, need) in list {
        if !seen.contains(hm) {
            continue;
        }
        if *is_exc {
            exception = exception.max(*need);
        } else {
            let v = by_priority.entry(*at).or_insert(0);
            *v = (*v).max(*need);
        }
    }
    let sum = exception.saturating_add(by_priority.values().fold(0u64, |a, v| a.saturating_add(*v)));
    cache.insert(m, sum);
    sum
}

/// The memory of the domain an entry stands in, where it states one.
fn domain_memory(x: &mut Cx, f: &Func, args: &[(Option<Name>, Ep)]) -> Option<u64> {
    let name = args.iter().find(|a| a.0 == Some("domain")).and_then(|a| a.1.id())?;
    let d = x.s.find(f.d.m, name)?;
    let i = match d {
        crate::sem::Named::D(i) => i,
        _ => return None,
    };
    let decl = x.s.d(i).clone();
    let node = decl.node.one("arguments")?;
    let mem = crate::base::ast::args(node).into_iter().find(|(n, _)| *n == Some(crate::base::name::name("memory"))).map(|(_, e)| e)?;
    let v = x.s.const_value(&mem, decl.m, 0)?;
    u64::try_from(v).ok().filter(|v| *v > 0)
}

/// The computed stack need of every entry, by `module|owner|name`, for the
/// hosted driver: a thread of the program gets exactly this much stack.
pub static ENTRY_NEEDS: std::sync::Mutex<BTreeMap<String, u64>> = std::sync::Mutex::new(BTreeMap::new());

pub fn take_needs() -> BTreeMap<String, u64> {
    ENTRY_NEEDS.lock().map(|mut m| std::mem::take(&mut *m)).unwrap_or_default()
}

pub fn peek_needs() -> BTreeMap<String, u64> {
    ENTRY_NEEDS.lock().map(|m| m.clone()).unwrap_or_default()
}

/// Raise a recorded need (the build does this from measured frames).
pub fn put_need(key: String, need: u64) {
    if let Ok(mut m) = ENTRY_NEEDS.lock() {
        let e = m.entry(key).or_insert(0);
        *e = (*e).max(need);
    }
}

/// The stack need of every function of an interface, by `module|owner|name`
/// of the interface function, for code that is loaded (`code.load`): the
/// compiler writes the largest need over the implementations it compiled
/// into the module's header, and the loader refuses the module
/// (`Rejected[own[pages]]`, the pages handed back) where a thread that may
/// call it, by the needs recorded for its entries, has less stack than
/// that. A call through a loaded module whose implementations are not in
/// the program has no recorded need here and is refused at the entry.
pub static MODULE_NEEDS: std::sync::Mutex<BTreeMap<String, u64>> = std::sync::Mutex::new(BTreeMap::new());

pub fn take_module_needs() -> BTreeMap<String, u64> {
    MODULE_NEEDS.lock().map(|mut m| std::mem::take(&mut *m)).unwrap_or_default()
}

pub fn peek_module_needs() -> BTreeMap<String, u64> {
    MODULE_NEEDS.lock().map(|m| m.clone()).unwrap_or_default()
}

fn record_need(x: &Cx, f: &Func, need: u64) {
    let key = format!("{}|{}|{}", x.s.mod_name(&f.d), f.d.owner.unwrap_or(""), f.d.name);
    if let Ok(mut m) = ENTRY_NEEDS.lock() {
        let e = m.entry(key).or_insert(0);
        *e = (*e).max(need);
    }
}

/// The deepest need of a function standing alone, counted once per check.
fn deepest_entry(x: &mut Cx, i: Di, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, memo: &mut HashMap<Di, u64>) -> u64 {
    if let Some(v) = memo.get(&i) {
        return *v;
    }
    let v = deepest(x, i, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut vec![]);
    memo.insert(i, v);
    v
}

/// Does `g` call through a loaded module (`code.Module[_, .running]`) into
/// an interface function that no implementation in the program fills? Its
/// need stands in the loaded module's header, not here: not known.
fn loaded_call(x: &mut Cx, g: Di) -> bool {
    let Some(body) = x.s.known(g).body.clone() else { return false };
    let mut found = false;
    super::ways::each_run(&body, &mut |e| {
        if found {
            return;
        }
        let info = x.s.i(e).clone();
        let Some(recv) = &info.receiver else { return };
        if x.s.i(recv).ty.deref().n() != "Module" && x.s.i(recv).ty.n() != "Module" {
            return;
        }
        if let Some(f) = info.func {
            let d = x.s.d(f);
            if d.interface.is_some() && super::ways::runs(x.s, f, None).iter().all(|h| *h == f) {
                found = true;
            }
        }
    });
    found
}

/// Is the deepest need of `f` known? A recursion on a way to it whose measure
/// has no limit (and that is no jump and no clause-only function) makes it
/// unbounded, however the frames are counted.
fn need_known(x: &mut Cx, f: &Func) -> bool {
    let mut seen: BTreeSet<Di> = BTreeSet::new();
    let mut open = vec![f.i];
    while let Some(g) = open.pop() {
        if !seen.insert(g) {
            continue;
        }
        if loaded_call(x, g) {
            return false;
        }
        if x.ways.recursive(g) && !x.s.d(g).has("tail") {
            let gf = Func::of(x.s, g);
            if super::ways::deepest_round(x, &gf).is_none() && stack_plant() != 6 && !super::flow::clause_only(x, g) {
                return false;
            }
        }
        open.extend(x.ways.to.get(&g).into_iter().flatten().copied());
    }
    true
}

fn stack(x: &mut Cx, f: &Func, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, handler_list: &[(Mi, bool, i128, u64)], handler_cache: &mut HashMap<Mi, u64>, memo: &mut HashMap<Di, u64>) {
    let Some((kind, args)) = f.on() else { return };
    let given = args.iter().find(|a| a.0 == Some("stack")).and_then(|a| literal_value(&a.1));
    let have = given.and_then(|v| u64::try_from(v).ok());
    if have == Some(0) {
        if !args.iter().any(|a| a.0 == Some("count")) && matches!(f.on(), Some(("worker", _))) {
            x.r.refuse_whole(&f.d, "argument-mismatch", "a context without a stack states its count");
        }
        let (mut open, mut seen) = (vec![f.i], BTreeSet::new());
        while let Some(i) = open.pop() {
            if !seen.insert(i) {
                continue;
            }
            let d = x.s.d(i);
            let params = x.s.signature(i).params.clone();
            let through = |t: &T| {
                let named = t.deref().decl().map(|d| x.s.d(d)).is_some_and(|d| d.kind == "type" && d.text().contains("fn("));
                named || matches!(t.deref(), T::Fn(_) | T::Dyn(_))
            };
            let value = params.iter().any(|p| through(&p.1));
            if x.ways.recursive(i) && !d.has("tail") || value {
                let text = format!("{} calls itself or through a value, which needs a stack", d.name);
                x.r.refuse_whole(&f.d, "stack-too-small", text);
            }
            // Every way a call can go, also through a value, a `dyn`, a generic
            // parameter and what a `for` calls: the graph of section 7.5.
            if stack_plant() == 5 {
                open.extend(x.calls.get(&i).into_iter().flatten().copied());
            } else {
                open.extend(x.ways.to.get(&i).into_iter().flatten().copied());
            }
        }
        let need0 = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(handler_add(x, f.d.m, handler_list, handler_cache));
        record_need(x, f, need0);
        return;
    }
    // A lane has no stack; a handler stands on the stack it meets.
    if matches!(kind, "grid" | "batch" | "vertices" | "fragments" | "interrupt" | "exception") {
        return;
    }
    // The need the driver builds thread stacks by is the need this rule
    // computes, for every thread entry, exact: where it is not known the
    // entry is refused and never built, and where it does not fit its
    // stack (or, at the first context, its domain) likewise.
    let recordable = matches!(kind, "start" | "worker" | "task" | "thread");
    if recordable && !need_known(x, f) {
        x.r.refuse_whole(&f.d, "stack-too-small", "its stack need is not known, so no stack can be measured for it");
        return;
    }
    let need = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(handler_add(x, f.d.m, handler_list, handler_cache));
    if recordable {
        record_need(x, f, need);
    }
    if kind == "task" {
        return;
    }
    if let Some(have) = have {
        if need > have {
            x.r.refuse_whole(&f.d, "stack-too-small", format!("it may need {need} bytes of {have}"));
        }
        return;
    }
    // A context without `stack:` gets what it needs from its domain, and a
    // start that cannot get it fails `NotStarted`; that leaves the first
    // context, whose stack the system made: no start can fail for it, so its
    // need must fit its domain (under which it takes its own stack first),
    // as a test's under the 16 MiB of its own domain.
    let bound = if stack_plant() == 3 {
        None
    } else if kind == "start" {
        domain_memory(x, &f.clone(), args)
    } else if kind == "test" {
        domain_memory(x, &f.clone(), args).or(Some(16 << 20))
    } else {
        None
    };
    if let Some(mem) = bound {
        if need > mem {
            x.r.refuse_whole(&f.d, "stack-too-small", format!("it may need {need} bytes of a domain of {mem}"));
        }
    }
}

/// The stack of a pool of workers: every task of the program and every pass of
/// a loop `on` the pool runs on it, beside what an interrupt adds there.
fn pools(x: &mut Cx, frames: &mut Frames, cand: &BTreeMap<(u32, String), BTreeSet<Di>>, flow: &Flow, handler_list: &[(Mi, bool, i128, u64)], handler_cache: &mut HashMap<Mi, u64>, memo: &mut HashMap<Di, u64>) {
    let modules: BTreeSet<Mi> = x.all.iter().filter(|f| x.mine(f)).map(|f| f.d.m).collect();
    let mut pools: Vec<(Di, u64, bool)> = vec![];
    for m in &modules {
        for i in x.s.m(*m).all() {
            let d = x.s.d(i);
            if d.kind != "declare" || !d.text().contains("workers") {
                continue;
            }
            let Some(node) = d.node.one("arguments") else { continue };
            let pargs = crate::base::ast::args(node);
            let Some(stack) = pargs.iter().find(|a| a.0 == Some("stack")).and_then(|a| literal_value(&a.1)).and_then(|v| u64::try_from(v).ok()) else { continue };
            pools.push((i, stack, pargs.iter().any(|a| a.0 == Some("tasks"))));
        }
    }
    for (pi, stack, tasks) in &pools {
        let pname = x.s.d(*pi).name.to_string();
        if (*tasks || *stack == 0) && stack_plant() != 2 {
            for f in x.all.clone() {
                let Some((kind, _)) = f.on() else { continue };
                if kind != "task" {
                    continue;
                }
                if *stack == 0 {
                    let (mut open, mut seen) = (vec![f.i], BTreeSet::new());
                    while let Some(i) = open.pop() {
                        if !seen.insert(i) {
                            continue;
                        }
                        let d = x.s.d(i);
                        let params = x.s.signature(i).params.clone();
                        let through = |t: &T| {
                            let named = t.deref().decl().map(|dd| x.s.d(dd)).is_some_and(|dd| dd.kind == "type" && dd.text().contains("fn("));
                            named || matches!(t.deref(), T::Fn(_) | T::Dyn(_))
                        };
                        let value = params.iter().any(|p| through(&p.1));
                        if x.ways.recursive(i) && !d.has("tail") || value {
                            x.r.refuse_whole(&f.d, "stack-too-small", format!("{pname} has no stack, so {} cannot call itself or through a value", d.name));
                        }
                        open.extend(x.ways.to.get(&i).into_iter().flatten().copied());
                    }
                    continue;
                }
                let add = handler_add(x, x.s.d(*pi).m, handler_list, handler_cache);
                let need = deepest_entry(x, f.i, frames, cand, flow, memo).saturating_add(add);
                if need > *stack {
                    x.r.refuse_whole(&f.d, "stack-too-small", format!("it may need {need} bytes of the stack {stack} of {pname}"));
                }
            }
        }
        // The passes of a loop `on` the pool stand on its stack, with the
        // frame of the function that writes them as their base.
        for f in x.all.clone() {
            if !x.mine(&f) || f.d.m != x.s.d(*pi).m {
                continue;
            }
            let Some(body) = &f.body else { continue };
            let mut loops: Vec<(usize, Vec<u32>)> = vec![];
            f.each(&mut |s| {
                if let Sk::Loop(l) = &s.k {
                    let on_it = l.on.as_ref().is_some_and(|e| e.id().is_some_and(|n| n.to_string() == pname));
                    if on_it {
                        let mut ids = vec![];
                        crate::base::ast::each_expr(&l.b, &mut |e| ids.push(e.id));
                        loops.push((s.l, ids));
                    }
                }
            });
            if loops.is_empty() {
                continue;
            }
            let base = frame_of(x, f.i, &Bound::new(), frames).unwrap_or(u64::MAX);
            for (line, ids) in loops {
                let mut below: u64 = 0;
                if let Some(sites) = flow.sites.get(&f.i) {
                    for site in sites.iter().filter(|s| ids.contains(&s.call.id)) {
                        let Some(c) = &site.callee else { continue };
                        let d = x.s.d(*c);
                        let with: Bound = x.s.i(&site.call).bound.clone().iter().flat_map(|b| b.iter().map(|(n, t)| (*n, t.clone()))).collect();
                        if let Some(next) = &site.next {
                            for g in super::ways::runs(x.s, *c, Some(&next.clone())) {
                                below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::from([("Self", next.clone())]), &mut vec![]));
                            }
                        } else if d.interface.is_some() {
                            let b = flow.child(x, f.i, site, *c, &HashMap::new());
                            for g in super::ways::runs(x.s, *c, with.get("Self")) {
                                below = below.max(deepest(x, g, frames, cand, flow, &b, &with, &mut vec![]));
                            }
                        } else if d.node.n == "type_item" {
                            match flow.value(x, f.i, &site.via, &HashMap::new()) {
                                Some(g) => {
                                    let b = flow.child(x, f.i, site, g, &HashMap::new());
                                    below = below.max(deepest(x, g, frames, cand, flow, &b, &with, &mut vec![]));
                                }
                                None => match cand.get(&(d.m.0, d.name.to_string())) {
                                    Some(set) if !set.is_empty() => {
                                        for g in set.clone() {
                                            below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut vec![]));
                                        }
                                    }
                                    _ => below = below.max(deepest(x, *c, frames, cand, flow, &HashMap::new(), &Bound::new(), &mut vec![])),
                                },
                            }
                        } else {
                            let b = flow.child(x, f.i, site, *c, &HashMap::new());
                            below = below.max(deepest(x, *c, frames, cand, flow, &b, &with, &mut vec![]));
                        }
                    }
                }
                let add = handler_add(x, x.s.d(*pi).m, handler_list, handler_cache);
                let need = base.saturating_add(below).saturating_add(add);
                if *stack == 0 {
                    if below > 0 && x.ways.recursive(f.i) {
                        x.r.refuse(&f.d, line, "stack-too-small", format!("{pname} has no stack, and a pass calls in a circle"));
                    }
                } else if need > *stack {
                    x.r.refuse(&f.d, line, "stack-too-small", format!("a pass may need {need} bytes of the stack {stack} of {pname}"));
                }
            }
            let _ = body;
        }
    }
}

impl Flow {
    /// The function an expression of `i` stands for at this call, under the givings
    /// the callers on the way to `i` made for its parameters.
    fn value(&self, x: &mut Cx, i: Di, e: &Ep, binds: &HashMap<String, Di>) -> Option<Di> {
        if let K::Id(n) = &e.k {
            if let Some(g) = binds.get(&n.to_string()) {
                return Some(*g);
            }
        }
        if let K::Fld(base, field) = &e.k {
            if let K::Id(b) = &base.k {
                if let Some(g) = binds.get(&format!("{b}.{field}")) {
                    return Some(*g);
                }
            }
        }
        if let Some(g) = self.fields.get(&(i, crate::pass::dotted(e))) {
            return Some(*g);
        }
        let locals = self.locals.get(&i).cloned().unwrap_or_default();
        crate::pass::steps::fn_value(x.s, i, e, &locals)
    }
    /// The function a field of a record argument stands for at this call.
    fn field_value(&self, x: &mut Cx, i: Di, arg: &Ep, fname: Name, binds: &HashMap<String, Di>) -> Option<Di> {
        if let Some(info) = arg.call().map(|_| x.s.i(arg).clone()) {
            if let Some(rec) = info.ctor {
                if let Some(filled) = &info.filled {
                    for (n, a) in filled.iter() {
                        if *n == Some(fname) {
                            return self.value(x, i, a, binds);
                        }
                    }
                }
                let fields = x.s.fields(rec).clone();
                if let Some((_, args)) = arg.call() {
                    for (j, (n, a)) in args.iter().enumerate() {
                        if n.or(fields.get(j).map(|f| f.0)) == Some(fname) {
                            return self.value(x, i, a, binds);
                        }
                    }
                }
            }
        }
        if let K::Id(n) = &arg.k {
            if let Some(g) = self.fields.get(&(i, format!("{n}.{fname}"))) {
                return Some(*g);
            }
        }
        None
    }
    /// The function a generic parameter was given at this call, where the bound names it.
    fn bound_value(&self, x: &mut Cx, i: Di, site: &Site, pty: &T) -> Option<Di> {
        let T::Gen(g) = pty else { return None };
        let bound = x.s.i(&site.call).bound.clone()?;
        let T::Const(n) = bound.get(g)? else { return None };
        let m = x.s.d(i).m;
        x.s.find_d(m, n).filter(|d| x.s.d(*d).kind == "fn")
    }
    /// What a call gives for the parameters of its callee, as far as it stands there.
    fn child(&self, x: &mut Cx, i: Di, site: &Site, c: Di, binds: &HashMap<String, Di>) -> HashMap<String, Di> {
        let mut out = HashMap::new();
        let mut ps: Vec<(Name, T)> = x.s.signature(c).params.iter().cloned().collect();
        if site.method && ps.first().is_some_and(|p| p.0 == "self") {
            ps.remove(0);
        }
        // The parameters a closure captures stand before the declared ones.
        let skip = ps.len().saturating_sub(site.args.len());
        let mut pos = 0;
        for (an, arg) in &site.args {
            let idx = match an {
                Some(n) => ps.iter().position(|p| p.0 == *n),
                None => {
                    let t = skip + pos;
                    pos += 1;
                    Some(t)
                }
            };
            let Some((pname, pty)) = idx.and_then(|j| ps.get(j)) else { continue };
            let (pname, pty) = (*pname, pty.clone());
            if let Some(g) = self.value(x, i, arg, binds).or_else(|| self.bound_value(x, i, site, &pty)) {
                out.insert(pname.to_string(), g);
            }
            if let Some(rd) = pty.deref().decl().filter(|d| x.s.d(*d).kind == "record") {
                for (fname, _) in x.s.fields(rd).iter().cloned().collect::<Vec<_>>() {
                    if let Some(g) = self.field_value(x, i, arg, fname, binds) {
                        out.insert(format!("{pname}.{fname}"), g);
                    }
                }
            }
        }
        out
    }
}

/// The deepest stack a call chain from `i` may need. A call through a function
/// value follows the value given at that call where it is known there (a parameter
/// given at the call, a closure given to a generic, a field built in the caller);
/// where it is not known, what may stand for the function type stands there.
fn deepest(
    x: &mut Cx,
    i: Di,
    frames: &mut Frames,
    cand: &BTreeMap<(u32, String), BTreeSet<Di>>,
    flow: &Flow,
    binds: &HashMap<String, Di>,
    types: &Bound,
    way: &mut Vec<(Di, String)>,
) -> u64 {
    // An instance that stands on the way already is counted there, as often as its measure allows.
    let own = (i, types.iter().map(|(n, t)| format!("{n}={t};")).collect::<String>());
    if own.1.len() > 4096 || way.len() > 1024 {
        // Instances that grow without end (or a way longer than any program
        // has): the need is not known, and the entry is refused for it.
        return u64::MAX;
    }
    if way.contains(&own) {
        return 0;
    }
    way.push(own);
    let mut below = 0u64;
    if let Some(sites) = flow.sites.get(&i) {
        for site in sites {
            let Some(c) = &site.callee else { continue };
            let call = &site.call;
            let d = x.s.d(*c);
            let with = x.s.i(call).bound.clone();
            let with: Bound = with.iter().flat_map(|b| b.iter()).map(|(n, t)| (*n, x.s.subst(t, types))).collect();
            if let Some(next) = &site.next {
                let of = x.s.subst(next, types);
                for g in super::ways::runs(x.s, *c, Some(&of)) {
                    let with = Bound::from([("Self", of.clone())]);
                    below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &with, way));
                }
            } else if d.interface.is_some() {
                let b = flow.child(x, i, site, *c, binds);
                for g in super::ways::runs(x.s, *c, with.get("Self")) {
                    below = below.max(deepest(x, g, frames, cand, flow, &b, &with, way));
                }
            } else if d.node.n == "type_item" {
                match flow.value(x, i, &site.via, binds) {
                    Some(g) => {
                        let b = flow.child(x, i, site, g, binds);
                        below = below.max(deepest(x, g, frames, cand, flow, &b, &with, way));
                    }
                    None => match cand.get(&(d.m.0, d.name.to_string())) {
                        Some(set) if !set.is_empty() => {
                            for g in set.clone() {
                                below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::new(), way));
                            }
                        }
                        _ => below = below.max(deepest(x, *c, frames, cand, flow, &HashMap::new(), &Bound::new(), way)),
                    },
                }
            } else {
                let b = flow.child(x, i, site, *c, binds);
                below = below.max(deepest(x, *c, frames, cand, flow, &b, &with, way));
            }
        }
    } else {
        // Callees of a function no module lists are read from its body.
        let own: Vec<Di> = match x.calls.get(&i) {
            Some(c) => c.iter().copied().collect(),
            None => {
                let mut v = vec![];
                if let Some(b) = x.s.known(i).body.clone() {
                    crate::base::ast::each_expr(&b, &mut |e| v.extend(e.call().and(x.s.i(e).func)));
                }
                v
            }
        };
        for c in own {
            let d = x.s.d(c);
            match cand.get(&(d.m.0, d.name.to_string())).filter(|_| d.node.n == "type_item") {
                Some(set) if !set.is_empty() => {
                    for g in set.clone() {
                        below = below.max(deepest(x, g, frames, cand, flow, &HashMap::new(), &Bound::new(), way));
                    }
                }
                _ => below = below.max(deepest(x, c, frames, cand, flow, &HashMap::new(), &Bound::new(), way)),
            }
        }
    }
    way.pop();
    below.saturating_add(frame_of(x, i, types, frames).unwrap_or(u64::MAX))
}

/// Where memory keeps rows apart, a program of several domains says whose rows it allocates.
fn rows(x: &mut Cx, m: Mi, every: &[Arc<Decl>]) {
    let all: Vec<_> = x.s.m(m).all().into_iter().map(|i| x.s.d(i)).collect();
    let domains = all.iter().filter(|d| d.kind == "declare" && d.text().contains(":domain(")).count();
    if domains < 2 {
        return;
    }
    let faces: Vec<_> = all.iter().filter(|d| d.kind == "declare").map(|d| d.text()).collect();
    let near = |t: &str| faces.iter().any(|f| f.contains(&format!("platform[{t}]")));
    let boards = x.s.impls.iter().filter(|i| near(i.interface)).map(|i| i.target).collect::<Vec<_>>();
    let apart = every.iter().filter(|d| boards.contains(&d.name)).any(|d| d.text().contains("disturbance:.guard_rows("));
    if !apart {
        return;
    }
    let fs: Vec<&Func> = x.all.iter().filter(|f| f.d.m == m).collect();
    for f in fs {
        if !x.mine(f) {
            continue;
        }
        let mut found = vec![];
        f.each_expr(&mut |e| {
            let Some((_, args)) = e.call() else { return };
            let Some(d) = x.s.i(e).func.map(|i| x.s.d(i)) else { return };
            let of_pages = x.s.mod_name(&d) == "gabbro.pages" && d.name.starts_with("allocate");
            if of_pages && !args.iter().any(|a| a.1.any(&mut |e| matches!(e.k, K::Dot("rows_of")))) {
                found.push((e.l, d.name));
            }
        });
        for (l, n) in found {
            x.r.refuse(&f.d, l, "rows-shared", format!("pages.{n} beside a second domain"));
        }
    }
}

/// The code and the arguments in one packet are of one kernel and one device.
fn kernels(x: &mut Cx, m: Mi) {
    for i in x.s.m(m).all() {
        let d = x.s.d(i);
        if d.kind != "layout" {
            continue;
        }
        let fields = x.s.fields(i).to_vec();
        let of = |n: &str| {
            let hit = fields.iter().filter(|f| f.1.n() == "launch" && f.1.arg(2).to_string() == n);
            hit.map(|f| f.1.args()[..2].to_vec()).collect::<Vec<_>>()
        };
        let (code, given) = (of(".code"), of(".arguments"));
        // an array or a choice of them would leave open which of them the other one belongs to
        let hidden = |t: &T| t.n() != "launch" && rx(r"\blaunch\[").is(&t.to_string());
        let hidden = fields.iter().any(|f| hidden(&f.1));
        let alone = code.len().max(given.len()) > 1 || code != given;
        if hidden || alone {
            x.r.refuse_whole(&d, "kernel-mismatch", "not one code and the arguments of it");
        }
    }
}
