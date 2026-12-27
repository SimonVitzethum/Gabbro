//! Rights of the standard modules: every opaque type states its kind; no signature copies, loses or invents a right.
use super::Report;
use crate::base::name::Name;
use crate::sem::ty::*;
use crate::sem::{is_std, Decl, Sem, Sig};
use std::collections::BTreeSet;
use std::sync::Arc;

type Rights = BTreeSet<String>;
const KINDS: [&str; 4] = ["plain", "linear", "unique", "borrow"];

/// Containers that take and give through a borrow: an operation of each gives back what was put in.
const HOLDERS: [&str; 15] = [
    "ticket", "own", "fifo", "chain", "stealing", "pool", "table", "published", "cursor", "Provider", "resources", "batch_of", "Module",
    "Machine", "window",
];
const ENDLESS: [&str; 6] = ["pending.wait_endless", "wait_for_interrupt", "idle", "run", "step", "suspend"];
/// Types that a form of the language makes, not an operation.
const MADE_BY_FORMS: &str = " f4 f6 f6_wide started task ended register launch memory tables window fault \
Handoff capability lane_id group_id subgroup_id cluster_id grid_id pixel_id smooth flat ticket flushed \
moving chunk be inverted cleared less_one units exposed ";
/// Types that a form of the language or the hardware uses.
const USED_BY_FORMS: &str = " f4 f6 f6_wide passes drain job_scope lanes message_target launch \
draw_command fair_queue priority_queue slot group_memory flushed window inverted cleared less_one ";

/// The rights that a value of the type holds, not behind a borrow: type parameters and linear types.
struct Holder<'a> {
    s: &'a mut Sem,
    gens: Vec<Name>,
}

impl Holder<'_> {
    fn of(&mut self, t: &T, seen: &[Name]) -> Rights {
        match t {
            T::Slice(t) | T::Array(_, t) => self.of(t, seen),
            T::Gen(n) => Rights::from_iter(self.gens.contains(n).then(|| n.to_string())),
            T::Tuple(p) => p.iter().flat_map(|x| self.of(&x.1, seen)).collect(),
            T::N(n, a, d, _) => self.named(t, n, a, d.or(self.s.core_d(n)), seen),
            _ => Rights::new(),
        }
    }
    fn named(&mut self, t: &T, n: Name, a: &[T], d: Option<Di>, seen: &[Name]) -> Rights {
        let Some(i) = d.filter(|_| !is_primitive(n) && !seen.contains(&n)) else { return Rights::new() };
        let d = self.s.d(i);
        if d.has("borrow") {
            return Rights::new();
        }
        if let ("own", Some(x)) = (n, a.first()) {
            let mut r = self.of(x, seen);
            r.insert(format!("own {x}"));
            return r;
        }
        let mut r: Rights = a.iter().flat_map(|x| self.of(x, seen)).collect();
        if d.has("linear") || n == "NotStarted" {
            r.insert(n.into());
        } else if !d.has("opaque") && matches!(d.kind, "record" | "union") {
            let (bound, seen) = (self.s.bound_of(t), [seen, &[n]].concat());
            for (_, x) in self.s.fields(i).iter() {
                let x = self.s.subst(x, &bound);
                r.extend(self.of(&x, &seen));
            }
        }
        r
    }
    fn all<'t>(&mut self, types: impl Iterator<Item = &'t T>) -> Rights {
        types.flat_map(|t| self.of(t, &[])).collect()
    }
}

/// Does the type mention the named one anywhere?
fn mentions(t: &T, n: Name) -> bool {
    match t {
        T::N(m, a, ..) => *m == n || a.iter().any(|x| mentions(x, n)),
        T::Ref(_, t) | T::Slice(t) | T::Dyn(t) | T::Array(_, t) => mentions(t, n),
        T::Tuple(p) => p.iter().any(|x| mentions(&x.1, n)),
        _ => false,
    }
}

fn list(r: &Rights) -> String {
    r.iter().cloned().collect::<Vec<_>>().join(" and ")
}

struct Pass<'a> {
    s: &'a mut Sem,
    r: Report,
    fresh: usize,
}

impl Pass<'_> {
    fn say(&mut self, d: &Decl, name: Name, text: impl std::fmt::Display) {
        let module = self.s.mod_name(d);
        self.r.refuse_whole(d, name, format!("{text} (in {module})"));
    }
    fn signature(&mut self, i: Di) {
        let (d, sig) = (self.s.d(i), self.s.signature(i));
        let values = |g: &&(Name, Vec<Name>)| g.1.contains(&"type") || g.1.contains(&"pipeline");
        let gens: Vec<Name> = d.gens.iter().filter(values).map(|g| g.0).collect();
        let behind = |m: Name| sig.params.iter().filter(move |p| p.1.mode() == Some(m)).map(|p| p.1.deref());
        let mut h = Holder { s: self.s, gens: gens.clone() };
        let given = h.all(sig.params.iter().map(|p| &p.1));
        let (changed, read) = (h.all(behind("mut")), h.all(behind("")));
        let (out, failed) = (h.of(&sig.result, &[]), h.of(&sig.error, &[]));
        let holder = HOLDERS.contains(&d.owner.unwrap_or(d.name.split('_').next().unwrap()));
        let role = d.interface.is_some();
        let new: Rights = out.iter().filter(|x| !given.contains(*x) && !changed.contains(*x)).cloned().collect();
        let new: Rights = new.into_iter().filter(|x| !gens.contains(&x.as_str())).collect();
        let gone: Rights = given.iter().filter(|x| !out.contains(*x) && !changed.contains(*x)).cloned().collect();
        let made = d.has("fresh") || d.has("guard");
        if !new.is_empty() && gone.is_empty() && changed.is_empty() && !role && !made && !holder {
            self.say(&d, "right-from-nothing", format!("makes {} from nothing without @fresh", list(&new)));
        }
        if d.has("fresh") {
            self.fresh += 1;
            if !gone.is_empty() || new.is_empty() && out.is_empty() && !sig.result.is_ref() {
                self.say(&d, "attribute-impossible", "@fresh on an operation that makes no right");
            }
        }
        let copied: Rights = new.intersection(&read).cloned().collect();
        if !copied.is_empty() && !holder && !d.has("fresh") {
            self.say(&d, "right-copied", format!("copies {}", list(&copied)));
        }
        let ends = d.has("ends") || holder;
        if !gone.is_empty() && new.is_empty() && !sig.result.is_never() && !role && !ends {
            self.say(&d, "right-lost", format!("loses {}", list(&gone)));
        }
        let lost: Rights = given.difference(&failed).cloned().collect();
        if !sig.error.is_nil() && !lost.is_empty() && !ends && !lost.is_subset(&read) {
            self.say(&d, "right-lost", format!("failure loses {}", list(&lost)));
        }
        let takes_self = sig.params.iter().any(|p| p.1.n() == "Self" || matches!(&p.1, T::Gen(g) if &**g == "Self"));
        if d.has("ends") && given.is_empty() && !takes_self {
            self.say(&d, "attribute-impossible", "@ends on an operation that consumes nothing");
        }
        if let Some(k) = sig.result.decl().map(|k| self.s.d(k)).filter(|k| k.has("plain")) {
            if !gone.is_empty() && new.is_empty() {
                self.say(&d, "right-lost", format!("a plain {} carries {}", k.name, list(&gone)));
            }
        }
        self.waits(&d, &sig);
    }
    /// A declaration without a body (an interface part, a signature of the
    /// program's own modules) promises as its signature says: a right it
    /// takes and neither returns, changes behind a borrow nor fails with
    /// ends there, so without `@ends` the caller is refused at compile
    /// time by the signature itself (SYNTAX line 287; the name is
    /// `contract-missing`, SYNTAX line 9155, until the text names it).
    fn ends_loss(&mut self, i: Di) {
        let (d, sig) = (self.s.d(i), self.s.signature(i));
        if d.has("ends") {
            return;
        }
        let holder = HOLDERS.contains(&d.owner.unwrap_or(d.name.split('_').next().unwrap()));
        if holder {
            return;
        }
        let values = |g: &&(Name, Vec<Name>)| g.1.contains(&"type") || g.1.contains(&"pipeline");
        let gens: Vec<Name> = d.gens.iter().filter(values).map(|g| g.0).collect();
        let behind = |m: Name| sig.params.iter().filter(move |p| p.1.mode() == Some(m)).map(|p| p.1.deref());
        let mut h = Holder { s: self.s, gens: gens.clone() };
        let given = h.all(sig.params.iter().map(|p| &p.1));
        let (changed, read) = (h.all(behind("mut")), h.all(behind("")));
        let (out, failed) = (h.of(&sig.result, &[]), h.of(&sig.error, &[]));
        let new: Rights = out.iter().filter(|x| !given.contains(*x) && !changed.contains(*x)).cloned().collect();
        let new: Rights = new.into_iter().filter(|x| !gens.contains(&x.as_str())).collect();
        let gone: Rights = given.iter().filter(|x| !out.contains(*x) && !changed.contains(*x)).cloned().collect();
        if !gone.is_empty() && new.is_empty() && !sig.result.is_never() {
            self.say(&d, "contract-missing", format!("loses {} without @ends", list(&gone)));
        }
        let lost: Rights = given.difference(&failed).cloned().collect();
        if !sig.error.is_nil() && !lost.is_empty() && !lost.is_subset(&read) {
            self.say(&d, "contract-missing", format!("failure loses {} without @ends", list(&lost)));
        }
    }
    fn waits(&mut self, d: &Decl, sig: &Sig) {
        let full = d.owner.map_or(d.name.to_string(), |o| format!("{o}.{}", d.name));
        let timed = sig.params.iter().any(|p| p.1.n() == "Instant");
        if d.uses.contains(&("wait", "event")) && !timed && !ENDLESS.contains(&full.as_str()) {
            self.r.notes.push(format!("{full} waits for the outside without until"));
        }
    }
    /// Every type is made, used and, when linear, ended somewhere.
    fn life(&mut self, d: &Decl, signatures: &[Arc<Sig>], fields: &[T]) {
        let n = d.name;
        let word = |all: &str| all.contains(&format!(" {n} "));
        let mut h = Holder { s: self.s, gens: vec![] };
        let inside = |h: &mut Holder, q: &Sig| h.of(&q.result, &[]).contains(n);
        let made = signatures.iter().any(|q| mentions(&q.result, n) || mentions(&q.error, n) || inside(&mut h, q));
        if d.has("opaque") && !made && !word(MADE_BY_FORMS) {
            self.say(d, "type-not-made", "nothing makes it");
        }
        let used = signatures.iter().any(|q| q.params.iter().any(|p| mentions(&p.1, n)));
        if d.has("opaque") && !used && !fields.iter().any(|t| mentions(t, n)) && !word(USED_BY_FORMS) {
            self.say(d, "type-not-used", "nothing uses it");
        }
        let first = signatures.iter().filter_map(|q| q.params.first()).map(|p| &p.1).filter(|t| !t.is_ref());
        let ended = first.into_iter().any(|t| matches!(t, T::N(..)) && mentions(t, n));
        if d.has("linear") && !ended && !word(USED_BY_FORMS) {
            self.say(d, "type-not-ended", "nothing ends it");
        }
    }
}

pub fn run(s: &mut Sem) -> Report {
    let all: Vec<Di> = s.all_mods().filter(|m| is_std(s.m(*m).name)).flat_map(|m| s.m(m).all()).collect();
    let mut functions: Vec<Di> = all.iter().copied().filter(|i| s.d(*i).kind == "fn").collect();
    let methods = s.method_order.iter().map(|k| s.methods[k]);
    functions.extend(methods.filter(|i| is_std(s.mod_name(&s.d(*i))) && s.d(*i).implements.is_none()));
    let interfaces = all.iter().map(|i| s.d(*i)).filter(|d| d.kind == "interface");
    functions.extend(interfaces.flat_map(|d| d.parts.clone()).map(|p| p.1).filter(|i| s.d(*i).kind == "fn"));
    let signatures: Vec<Arc<Sig>> = functions.iter().map(|i| s.signature(*i)).collect();
    let data: Vec<Di> = s.all_mods().flat_map(|m| s.m(m).all()).filter(|i| s.d(*i).is_data()).collect();
    let fields: Vec<T> = data.iter().flat_map(|i| s.fields(*i).to_vec()).map(|f| f.1).collect();
    let bodiless: Vec<Di> = s
        .all_mods()
        .filter(|m| {
            !s.m(*m).is_language()
                && !s.m(*m).sources.iter().any(|&i| {
                    s.srcs.get(i).is_some_and(|x| x.file == crate::sem::source::DOCUMENT)
                })
        })
        .flat_map(|m| {
            let mut v: Vec<Di> = s
                .m(m)
                .all()
                .iter()
                .copied()
                .filter(|i| {
                    let d = s.d(*i);
                    d.kind == "fn" && d.body.is_none()
                })
                .collect();
            v.extend(
                s.m(m)
                    .all()
                    .iter()
                    .map(|i| s.d(*i))
                    .filter(|d| d.kind == "interface")
                    .flat_map(|d| d.parts.clone())
                    .map(|q| q.1)
                    .filter(|i| s.d(*i).body.is_none()),
            );
            v
        })
        .collect();
    let mut p = Pass { s, r: Report::new("auth"), fresh: 0 };
    for i in &all {
        let d = p.s.d(*i);
        if d.has("opaque") && KINDS.iter().filter(|k| d.has(k)).count() != 1 {
            p.say(&d, "kind-missing", "an opaque type states one kind");
        }
    }
    for i in &functions {
        p.signature(*i);
    }
    for i in &bodiless {
        p.ends_loss(*i);
    }
    for i in &all {
        let d = p.s.d(*i);
        if matches!(d.kind, "record" | "union") && !d.has("kind") {
            p.life(&d, &signatures, &fields);
        }
    }
    let mut r = p.r;
    r.summary = format!(
        "{} signatures, {} sources of rights, {} that wait without a time",
        functions.len(), p.fresh, r.notes.len()
    );
    r
}
