//! Order towards a device (section 11.4): a store is ordered before the device is told, and a read of the device
//! before its memory is read.
use super::super::{dotted, Func};
use super::Cx;
use crate::base::ast::{Args, Bind, Body, End, Ep, Loop, Sk, K, S};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::ty::{Di, T};
use crate::sem::{last_part, Sem};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub fn check(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let Some(body) = &f.body else { continue };
        let mut w = Order::new(x.s, &f);
        let message = f.d.on.is_some() && w.s.m(f.d.m).text.contains(".message_ordered");
        let start = State { stored: Set::new(), seen: Set::from([if message { ANY } else { "" }]) };
        let end = w.block(body, Some(start));
        w.leave(0, &end);
        let coherent = rx(r"^[^{]*needs[^;{]*\.device_coherent").is(&f.d.text())
            || rx(r"(?m)^needs [^;]*\.device_coherent").is(&w.s.m(f.d.m).text);
        for l in w.whole.iter().filter(|_| !coherent) {
            x.r.refuse(&f.d, *l, "capability-missing", ".device_coherent, which one step on memory of a device asks for");
        }
        for (l, t, site) in w.found {
            x.r.refuse_site(&f.d, f.d.at.1 + l, "order-missing", t, site);
        }
    }
}

type Set = BTreeSet<Name>;
/// A message of a device orders the reads of every device.
const ANY: Name = "*";

/// Devices with stores that no operation has ordered yet, and devices whose memory may be read.
#[derive(Clone)]
struct State {
    stored: Set,
    seen: Set,
}
/// None where the way does not go on.
type Way = Option<State>;

fn join(a: Way, b: Way) -> Way {
    let (Some(a), Some(b)) = (&a, &b) else { return a.or(b) };
    Some(State { stored: &a.stored | &b.stored, seen: &a.seen & &b.seen })
}

struct Order<'a> {
    s: &'a mut Sem,
    f: &'a Func,
    /// Variables that borrow memory of a device.
    alias: BTreeMap<Name, Option<Name>>,
    /// Devices whose stores the caller orders.
    callers: BTreeSet<Option<Name>>,
    /// The states of `break` and of `continue`.
    loops: Vec<(Way, Way)>,
    /// The `defer` bodies registered by the blocks around, the last one behind, and whether
    /// each runs on a failure alone: they run at the exits, not where they stand.
    defers: Vec<(Body, bool)>,
    /// How many `defer` blocks stood around each loop.
    loop_defers: Vec<usize>,
    /// Set while a `defer` body itself is walked.
    in_defer: usize,
    found: BTreeSet<(usize, String, u32)>,
    /// Where one step reads and writes memory of a device.
    whole: BTreeSet<usize>,
}

fn is_memory(t: &T) -> bool {
    matches!(t, T::Ref(_, t) if matches!(t.n(), "exposed" | "lent"))
}

impl<'a> Order<'a> {
    fn new(s: &'a mut Sem, f: &'a Func) -> Order<'a> {
        let shared = f.sig.params.iter().filter(|p| is_memory(&p.1));
        let alias: BTreeMap<_, _> = shared.map(|(n, t)| (*n, loan_of(s, t))).collect();
        let callers = alias.values().copied().collect();
        Order { s, f, alias, callers, loops: vec![], defers: vec![], loop_defers: vec![], in_defer: 0, found: BTreeSet::new(), whole: BTreeSet::new() }
    }
    #[track_caller]
    fn refuse(&mut self, l: usize, text: impl Into<String>) {
        let loc = std::panic::Location::caller();
        let site = crate::mutate::site_at(loc.file(), loc.line());
        if !crate::mutate::is_muted(site) {
            self.found.insert((l, text.into(), site));
        }
    }
    fn leave(&mut self, l: usize, s: &Way) {
        for k in s.iter().flat_map(|s| &s.stored) {
            if !self.callers.contains(&Some(*k)) {
                let site = crate::mutate::site_at(file!(), line!()); if !crate::mutate::is_muted(site) { self.found.insert((l, format!("returns before the stores for {k} are ordered"), site)); }
            }
        }
    }
    /// Runs the `defer` bodies registered from the `from`th on, the last one first, on the way
    /// `s` leaves: the plain ones on every exit, the `defer else` ones only on a failure.
    fn exits(&mut self, s: Way, from: usize, failing: bool) -> Way {
        let all: Vec<(Body, bool)> = self.defers[from..].to_vec();
        let mut cur = s;
        self.in_defer += 1;
        for (b, on_error) in all.iter().rev() {
            if *on_error && !failing {
                continue;
            }
            cur = self.block(b, cur);
            if cur.is_none() {
                break;
            }
        }
        self.in_defer -= 1;
        cur
    }
    /// The device whose memory the place reaches.
    fn memory(&self, e: &Ep) -> Option<Name> {
        if let Some(k) = loan_of(self.s, &self.s.i(e).ty) {
            return Some(k);
        }
        match &e.k {
            K::Id(n) => self.alias.get(n).copied().flatten(),
            K::Un(_, a) | K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _) | K::Gen(a, _) => self.memory(a),
            K::Try(a) | K::OrElse(a, _) => self.memory(a),
            K::Call(f, _) => self.memory(self.s.i(e).receiver.as_ref().unwrap_or(f)),
            _ => None,
        }
    }
    /// The device of a register.
    fn device(&self, e: &Ep) -> Name {
        let t = self.s.i(e).ty.deref();
        let t = if t.n() == "own" { t.arg(0) } else { t };
        match (t.n(), &e.k) {
            ("device", _) => name(last_part(&dotted(e))),
            ("region", _) => name(last_part(&t.arg(1).to_string())),
            (_, K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _)) => self.device(a),
            _ => e.id().unwrap_or(""),
        }
    }
    /// The text of the declaration behind a question or its answer.
    fn question(&self, e: &Ep) -> String {
        let t = self.s.i(e).ty.deref();
        let n = if t.n() == "pending" { t.arg(0).to_string() } else { dotted(e) };
        for m in [self.f.d.m].into_iter().chain(self.s.all_mods()) {
            let d = self.s.m(m).d.get(last_part(&n)).map(|i| self.s.d(*i));
            if let Some(t) = d.filter(|d| d.kind == "declare").map(|d| d.text().to_string()) {
                if t.contains("question[") {
                    return t;
                }
            }
        }
        String::new()
    }
    fn expressions(&mut self, all: &[&Ep], s: Way) -> Way {
        all.iter().fold(s, |s, e| self.expression(e, s))
    }
    fn expression(&mut self, e: &Ep, s: Way) -> Way {
        let mut s = self.expressions(&e.parts(), s)?;
        if let K::Try(_) = e.k {
            let out = if self.in_defer == 0 { self.exits(Some(s.clone()), 0, true) } else { Some(s.clone()) };
            self.leave(e.l, &out);
        }
        let (Some((f, args)), info) = (e.call(), self.s.i(e)) else { return Some(s) };
        let Some(g) = info.func else { return Some(s) };
        let of = if let K::Fld(a, _) = &f.k { Some(a) } else { None };
        let on = info.receiver.as_ref().or(of).cloned();
        self.call(e.l, g, on, args, &mut s);
        Some(s)
    }
    fn call(&mut self, l: usize, g: Di, on: Option<Ep>, args: &Args, s: &mut State) {
        let d = self.s.d(g);
        let memory = on.as_ref().and_then(|r| self.memory(r));
        let asked = |f: &Self| on.as_ref().map_or(String::new(), |r| f.question(r));
        let told = |s: &mut State, k: Name| {
            s.stored.remove(k);
            s.seen.remove(k);
        };
        match (d.owner.unwrap_or(""), d.name) {
            ("register", what) => {
                let k = on.as_ref().map_or("", |r| self.device(r));
                match what {
                    "read" | "take" => {
                        s.seen.insert(k);
                    }
                    "start" | "write_whole" | "submit" => told(s, k),
                    _ if s.stored.contains(k) => {
                        self.refuse(l, format!("{what} after a store that the device may not see"));
                    }
                    _ => {}
                }
                if what == "change" {
                    s.seen.insert(k);
                }
            }
            ("question", "ask") => {
                let t = asked(self);
                if t.contains("start:") {
                    told(s, target(&t));
                }
            }
            ("pending", "wait" | "wait_endless" | "poll") => {
                let t = asked(self);
                if t.contains("value:") {
                    s.seen.insert(target(&t));
                }
            }
            ("lent", what) if memory.is_some() => match what {
                "before_device" => {
                    s.stored.remove(memory.unwrap());
                }
                "take_back" | "free" => told(s, memory.unwrap()),
                _ => {}
            },
            ("atomic", what) if memory.is_some() => {
                if !matches!(what, "load" | "store") {
                    self.whole.insert(l);
                }
                let order = |all: &[&str]| args.iter().any(|a| all.iter().any(|n| a.1.is_dot(n)));
                if what != "load" && order(&["release", "acquire_release", "sequential"]) {
                    s.stored.remove(memory.unwrap());
                } else if what != "load" {
                    s.stored.insert(memory.unwrap());
                }
                if what != "store" && order(&["acquire", "acquire_release", "sequential"]) {
                    s.seen.insert(memory.unwrap());
                }
            }
            ("device_address" | "device_part", "write") => s.stored.extend(memory),
            (owner, _) => self.memory_given(g, args, owner == "accelerator", s),
        }
    }
    /// Memory of a device that a function reads or writes for the caller.
    fn memory_given(&mut self, g: Di, args: &Args, trusted: bool, s: &mut State) {
        let sig = self.s.signature(g);
        let params: Vec<_> = sig.params.iter().filter(|p| p.0 != "self").collect();
        for (i, (n, a)) in args.iter().enumerate() {
            let t = self.s.i(a).ty.clone();
            let Some(k) = Some(a).filter(|_| is_memory(&t)).and_then(|a| self.memory(a)) else { continue };
            let named = n.and_then(|n| params.iter().find(|p| p.0 == n));
            let mode = named.or(params.get(i)).and_then(|p| p.1.mode()).or(t.mode());
            if mode == Some("mut") {
                s.stored.insert(k);
            } else if !s.seen.contains(k) && !s.seen.contains(ANY) && !trusted {
                self.refuse(a.l, "a copy before anything orders it after the device");
            }
        }
    }
    fn block(&mut self, b: &[Arc<S>], s: Way) -> Way {
        let base = self.defers.len();
        let mut cur = s;
        for y in b {
            if cur.is_none() {
                break;
            }
            cur = self.statement(y, cur);
        }
        // The block's own `defer` blocks run as it falls through; the ones that leave by a
        // `return`, a failure or a jump ran there, where the way was.
        if let Some(st) = cur {
            cur = self.exits(Some(st), base, false);
        }
        self.defers.truncate(base);
        cur
    }
    fn statement(&mut self, y: &S, s: Way) -> Way {
        match &y.k {
            Sk::If { c, a, e, .. } => {
                let s = self.expression(c, s);
                let first = self.block(a, s.clone());
                join(first, self.block(e.as_deref().map_or(&[], |e| e), s))
            }
            Sk::Match { e, arms, .. } => {
                let s = self.expression(e, s);
                arms.iter().fold(None, |r, a| join(r, self.block(&a.b, s.clone())))
            }
            Sk::Loop(x) => self.looped(x, s),
            Sk::With { guards, b, e, .. } => {
                let s = self.expressions(&guards.iter().map(|g| &g.1).collect::<Vec<_>>(), s);
                let inside = self.block(b, s.clone());
                e.as_ref().map_or(inside.clone(), |e| join(inside, self.block(e, s)))
            }
            Sk::Block(b) => self.block(b, s),
            Sk::Repeated { b, e, .. } => {
                let inside = self.block(b, s.clone());
                e.as_ref().map_or(inside.clone(), |e| join(inside, self.block(&e.1, s)))
            }
            Sk::Jump { word, .. } => {
                let from = if self.in_defer == 0 { self.loop_defers.last().copied().unwrap_or(0) } else { self.defers.len() };
                let s = self.exits(s, from, false);
                if let Some(l) = self.loops.last_mut() {
                    let to = if *word == "break" { &mut l.0 } else { &mut l.1 };
                    *to = join(to.take(), s);
                }
                None
            }
            Sk::Return { v, end, err, .. } => {
                let s = self.failing(v.as_ref(), end, s).0;
                let s = if self.in_defer == 0 { self.exits(s, 0, err.is_some()) } else { s };
                self.leave(y.l, &s);
                None
            }
            Sk::Let { b, v, end, .. } => {
                let s = self.failing(v.as_ref(), end, s).0;
                if let (Bind::Name { n, .. }, Some(v)) = (b, v) {
                    if let Some(k) = self.memory(v).filter(|_| self.s.i(v).ty.is_ref()) {
                        self.alias.insert(n, Some(k));
                    }
                }
                s
            }
            Sk::Assign { p, v, end, .. } => {
                let (s, other) = self.failing(Some(v), end, s);
                let mut s = self.expression(p, join(s, other))?;
                if self.s.i(p).ty.n() != "lent" {
                    s.stored.extend(self.memory(p));
                }
                Some(s)
            }
            Sk::Expr { e, end } => {
                let (s, other) = self.failing(Some(e), end, s);
                if self.s.i(e).never { other } else { join(s, other) }
            }
            Sk::Assert(_) => s,
            Sk::Defer { b, on_error } => {
                self.defers.push((b.clone(), *on_error));
                s
            }
        }
    }
    /// The state after the expression, and the one after its `else`.
    fn failing(&mut self, v: Option<&Ep>, end: &End, s: Way) -> (Way, Way) {
        let s = v.map_or(s.clone(), |v| self.expression(v, s));
        let other = match end {
            End::Block(_, b) | End::Arm(_, b) => self.block(b, s.clone()),
            _ => None,
        };
        (s, other)
    }
    fn looped(&mut self, x: &Loop, s: Way) -> Way {
        let mut s = self.expressions(&x.src.iter().collect::<Vec<_>>(), s);
        let head: Vec<&Ep> = x.c.iter().collect();
        self.loops.push((None, None));
        self.loop_defers.push(self.defers.len());
        // The second time sees what the first one left behind.
        for _ in 0..2 {
            let inside = self.expressions(&head, s.clone());
            let end = self.block(&x.b, inside);
            s = join(join(s, end), self.loops.last().unwrap().1.clone());
        }
        s = self.expressions(&head, s);
        self.loop_defers.pop();
        let (broken, _) = self.loops.pop().unwrap();
        if let Some(e) = &x.e {
            let other = self.block(e, s.clone());
            s = if x.c.is_some() { join(s, other) } else { other };
        }
        join(s, broken)
    }
}

/// The device that a question goes to.
fn target(t: &str) -> Name {
    let to = t.trim_end_matches(';').rsplit(")to").next().unwrap();
    name(last_part(to))
}

/// The device of a loan that both sides reach.
fn loan_of(s: &Sem, t: &T) -> Option<Name> {
    let t = t.deref();
    let t = if t.n() == "own" { t.arg(0) } else { t };
    if t.n() != "lent" || !matches!(t.lent_for(), ".shared" | ".watched") {
        return None;
    }
    device_named(s, &t.arg(1).to_string())
}

/// Memory lent to another party of the program is ordered by the program's own means.
fn device_named(s: &Sem, n: &str) -> Option<Name> {
    if matches!(n, "space" | "guest" | "world" | "world.world" | "host.system") {
        return None;
    }
    let k = name(last_part(n));
    let texts = |kind: Name| s.all_mods().flat_map(move |m| s.m(m).all()).map(|i| s.d(i)).filter(move |d| d.kind == kind);
    for d in texts("declare").filter(|d| d.name == k) {
        let t = d.text();
        if [":accelerator", ":party", ":platform"].iter().any(|w| t.contains(w)) {
            return None;
        }
        if t.contains(":device[") {
            return Some(k);
        }
    }
    let party = format!("declare{k}:(accelerator|party)");
    (!texts("interface").any(|d| rx(&party).is(&d.text()))).then_some(k)
}
