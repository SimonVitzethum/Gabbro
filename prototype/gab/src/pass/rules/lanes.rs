//! What lanes do together stands where all of them arrive: the five rules of section 19.1.
//!
//! Every value has a level: the largest set of lanes in which it is the same. A branch by a value of a lower level
//! divides the lanes, and an operation that a whole group does together must not stand behind it.
use super::super::{root, Func};
use super::Cx;
use crate::base::ast::{self, Bind, End, Ep, Loop, Pat, Sk, K, S};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::sem::ty::T;
use crate::sem::{Decl, Sem};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Level = usize;
const LEVELS: [&str; 5] = ["lane", "subgroup", "group", "cluster", "grid"];
const LANE: Level = 0;
const GROUP: Level = 2;
const GRID: Level = 4;

pub fn check(x: &mut Cx) {
    for f in x.all.clone() {
        if !x.mine(&f) {
            continue;
        }
        let kind = f.on_kind();
        if kind == "grid" || !asks(&f.d, "requires", r"\btogether\s*\(\s*\.\s*(\w+)").is_empty() {
            let mut w = Lanes::new(x, &f);
            w.scopes_of_atomics();
            w.go(f.body.as_deref().map_or(&[][..], |b| b), GRID);
            for (l, n, t, site) in w.found {
                x.r.refuse_site(&f.d, f.d.at.1 + l, n, t, site);
            }
            kernel_form(x, &f, kind);
        }
        if kind == "vertices" || kind == "fragments" {
            // A stage reads its parameters and gives a result; it does nothing else.
            kernel_form(x, &f, kind);
            through_reading(x, &f);
            stage_writes(x, &f);
        }
        if kind == "batch" {
            batch_form(x, &f);
        }
        if kind == "interrupt" {
            locks_of_interrupt(x, &f);
        }
    }
}

fn kernel_form(x: &mut Cx, f: &Func, kind: Name) {
    if kind == "grid" && !f.sig.result.is_unit() {
        x.r.refuse_whole(&f.d, "kernel-form", format!("a result {}", f.sig.result));
    }
    if kind == "fragments" {
        // A stage gives the color, an optional color, named parts, or nothing (depth alone).
        let r = f.sig.result.deref();
        let ok = r.is_unit()
            || matches!(r, T::Tuple(_))
            || matches!(r, T::N(n, a, ..) if (*n == "optional" && a.len() == 1 && a[0].deref().n() == "vec") || *n == "vec");
        if !ok {
            x.r.refuse_whole(&f.d, "kernel-form", format!("a result {}", f.sig.result));
        }
    }
    if kind == "grid" {
        through_reading(x, f);
        if f.d.error.is_some() {
            x.r.refuse_whole(&f.d, "kernel-form", "a kernel that fails");
        }
    }
    for (a, _) in f.uses.iter().filter(|u| matches!(u.0, "allocate" | "wait" | "lock")) {
        x.r.refuse_whole(&f.d, "kernel-form", a);
    }
    // `lane.regroup` puts lanes with equal keys together and the lanes go on
    // alone (19.9): a kernel that calls it has neither `group:` nor
    // `subgroup:` in its header, and no operation that needs lanes together.
    let named: Vec<Name> = f.on().map_or(vec![], |(_, a)| a.iter().filter_map(|x| x.0).collect());
    let mut regrouped: Vec<usize> = vec![];
    let mut together_seen = false;
    f.each_expr(&mut |e| {
        let Some(g) = x.s.i(e).func.map(|g| x.s.d(g).clone()) else { return };
        if g.owner == Some("lane_id") && g.name == "regroup" {
            regrouped.push(e.l);
        }
        if !asks(&g, "requires", r"together\s*\(\s*\.\s*(\w+)").is_empty() {
            together_seen = true;
        }
    });
    for l in regrouped {
        for n in named.iter().filter(|n| matches!(**n, "group" | "subgroup")) {
            x.r.refuse(&f.d, l, "kernel-form", format!("lane.regroup in a kernel with {n}:"));
        }
        if together_seen {
            x.r.refuse(&f.d, l, "kernel-form", "lane.regroup with an operation that needs lanes together");
        }
    }
}

/// A stage writes nothing: no place behind a parameter is set, and no parameter is given for writing.
fn stage_writes(x: &mut Cx, f: &Func) {
    let params: BTreeSet<Name> = f.sig.params.iter().map(|p| p.0).collect();
    f.each(&mut |s| {
        if let Sk::Assign { p, .. } = &s.k {
            if let Some(n) = root(p).filter(|n| params.contains(n)) {
                x.r.refuse(&f.d, s.l, "kernel-form", format!("a stage writes {n}"));
            }
        }
    });
    f.each_expr(&mut |e| {
        let Some((_, args)) = e.call() else { return };
        let info = x.s.i(e);
        let mut given = args.iter().map(|a| &a.1).collect::<Vec<_>>();
        given.extend(info.receiver.iter());
        for a in given {
            let behind = match &a.k {
                K::Un(m, inner) if &**m == "&mut" => Some(inner),
                _ => None,
            };
            if let Some(inner) = behind {
                if let Some(n) = root(inner).filter(|n| params.contains(n)) {
                    x.r.refuse(&f.d, e.l, "kernel-form", format!("a stage writes {n}"));
                }
            }
        }
        if let Some(r) = info.receiver.as_ref() {
            if x.s.i(r).ty.is_mut() {
                if let Some(n) = root(r).filter(|n| params.contains(n)) {
                    x.r.refuse(&f.d, e.l, "kernel-form", format!("a stage writes {n}"));
                }
            }
        }
    });
}

/// Through `&` a kernel only reads, atomics and appenders too: their loan may be one for `.read`.
fn through_reading(x: &mut Cx, f: &Func) {
    let shared = |t: &T| t.is_ref() && !t.is_mut() && ["atomic", "appender"].iter().any(|n| t.to_string().contains(n));
    let shared: BTreeSet<Name> = f.sig.params.iter().filter(|p| shared(&p.1)).map(|p| p.0).collect();
    let images: BTreeSet<Name> =
        f.sig.params.iter().filter(|p| !p.1.is_mut() && p.1.deref().n() == "image").map(|p| p.0).collect();
    let mut found = vec![];
    f.each_expr(&mut |e| {
        let Some((_, args)) = e.call() else { return };
        let info = x.s.i(e);
        let called = info.func.map_or("", |g| x.s.d(g).name);
        let given = args.iter().map(|a| &a.1).chain(&info.receiver).filter_map(root);
        for n in given {
            let writes = shared.contains(n) && !matches!(called, "load" | "get" | "len")
                || images.contains(n) && matches!(called, "fetch_add" | "add");
            if writes {
                found.push((e.l, n));
            }
        }
    });
    let mut outside = vec![];
    f.each_expr(&mut |e| match &e.k {
        K::Id(n) => {
            let known = x.s.m(f.d.m).d.get(n).copied();
            if known.is_some_and(|i| x.s.d(i).kind == "static") {
                outside.push((e.l, format!("{n} is memory of the program")));
            }
        }
        K::Call(..) => {
            if let Some(g) = x.s.i(e).func.map(|g| x.s.d(g)) {
                let of = x.s.m(g.m).name;
                if matches!(of, "gabbro.time" | "gabbro.cpu" | "gabbro.debug") {
                    outside.push((e.l, format!("{} is an operation of the processor", g.name)));
                }
            }
        }
        _ => {}
    });
    for (l, t) in outside {
        x.r.refuse(&f.d, l, "kernel-form", t);
    }
    for (l, n) in found {
        x.r.refuse(&f.d, l, "kernel-form", format!("{n} comes through & and is changed"));
    }
}

/// The extents of a slice or a view, which the processor knows.
fn is_extent(n: &str) -> bool {
    matches!(n, "len" | "extents")
}

/// Does the expression name memory of the device, a part of it included?
fn of_device(e: &Ep, device: &BTreeSet<Name>) -> bool {
    match &e.k {
        K::Id(n) => device.contains(n),
        K::Fld(a, n) => !is_extent(n) && of_device(a, device),
        K::Idx(a, _) | K::Idxn(a, _) | K::Un("&" | "&mut" | "*", a) => of_device(a, device),
        K::Try(a) | K::OrElse(a, _) | K::Gen(a, _) => of_device(a, device),
        K::Call(f, args) => of_device(f, device) || args.iter().any(|a| of_device(&a.1, device)),
        _ => false,
    }
}

/// The places of the device that an expression of a batch reads. `named` is one that only names its place.
fn read_of_device(e: &Ep, named: bool, device: &BTreeSet<Name>, found: &mut Vec<usize>) {
    if !named && matches!(&e.k, K::Idx(..) | K::Idxn(..) | K::Fld(..) | K::Un("*", _)) && of_device(e, device) {
        found.push(e.l);
        return;
    }
    match &e.k {
        K::Un("&" | "&mut", a) => read_of_device(a, true, device, found),
        K::Fld(a, _) | K::Un("*", a) => read_of_device(a, true, device, found),
        K::Idx(a, i) => {
            read_of_device(a, true, device, found);
            read_of_device(i, false, device, found);
        }
        K::Idxn(a, all) => {
            read_of_device(a, true, device, found);
            all.iter().for_each(|i| read_of_device(i, false, device, found));
        }
        K::Call(f, args) => {
            read_of_device(f, true, device, found);
            args.iter().for_each(|a| read_of_device(&a.1, false, device, found));
        }
        _ => e.parts().into_iter().for_each(|a| read_of_device(a, false, device, found)),
    }
}

/// A batch runs on the processor and only records: it names memory of the device, and parts of it, and reads none.
fn batch_form(x: &mut Cx, f: &Func) {
    let borrowed = f.sig.params.iter().filter(|p| matches!(p.1, T::Ref(..) | T::Slice(_)));
    let mut device: BTreeSet<Name> = borrowed.map(|p| p.0).collect();
    let mut found = vec![];
    f.each(&mut |s| {
        if let Sk::Let { b, v: Some(v), .. } = &s.k {
            if of_device(v, &device) {
                device.extend(names_of(b));
            }
        }
        if !matches!(s.k, Sk::Assert(_)) {
            s.exprs().into_iter().for_each(|e| read_of_device(e, false, &device, &mut found));
        }
    });
    for l in found {
        x.r.refuse(&f.d, l, "kernel-form", "a batch reads memory of the device");
    }
}

fn locks_of_interrupt(x: &mut Cx, f: &Func) {
    for (_, p) in f.uses.iter().filter(|u| u.0 == "lock") {
        if matches!(x.s.levels.get(&x.s.named_key(f.d.m, name(p.trim_end_matches("[]")))), Some(&(".thread" | ".context"))) {
            x.r.refuse_whole(&f.d, "interrupt-deadlock", p);
        }
    }
}

/// What the clauses of one kind ask for by a word such as `together(.group)`.
fn asks(d: &Decl, kind: &str, pattern: &str) -> Vec<Name> {
    let mut all = vec![];
    for (_, c) in d.clauses.iter().filter(|c| c.0 == kind) {
        all.extend(rx(pattern).all(&c.text()).iter().map(|c| name(c.g(1))));
    }
    all
}

/// `uniform(name, .set)` in a clause.
fn uniform(d: &Decl) -> Vec<(Name, Name)> {
    let mut all = vec![];
    for (_, c) in d.clauses.iter().filter(|c| c.0 == "requires") {
        let t = c.text();
        let found = rx(r"\buniform\s*\(\s*(\w+)\s*,\s*\.\s*(\w+)").all(&t);
        all.extend(found.iter().map(|c| (name(c.g(1)), name(c.g(2)))));
    }
    all
}

/// The set in which the result is the same, where the function says so.
fn result_level(d: &Decl) -> Option<Level> {
    level_of(asks(d, "ensures", r"\buniform\s*\(\s*result\s*,\s*\.\s*(\w+)").first()?)
}

fn level_of(n: &str) -> Option<Level> {
    LEVELS.iter().position(|x| *x == n)
}

/// The level of a field of the values that every kernel has.
fn builtin(of: Name, field: Name) -> Option<Level> {
    level_of(of)?;
    Some(match (of, field) {
        ("group", "index" | "present" | "first" | "plane" | "row" | "column") => GROUP,
        ("group", "size") => GRID,
        ("subgroup", "index" | "size" | "present") => 1,
        ("cluster", "index") => 3,
        ("cluster", "group") => GROUP,
        _ => LANE,
    })
}

struct Lanes<'a> {
    s: &'a mut Sem,
    f: &'a Func,
    level: BTreeMap<Name, Level>,
    wrote: BTreeSet<Name>,
    /// Memory written since the last barrier.
    dirty: BTreeSet<Name>,
    /// Lanes that may have left the function, and each loop around.
    left: Level,
    loops: Vec<Level>,
    result: Option<Level>,
    found: Vec<(usize, Name, String, u32)>,
}

fn names(b: &Bind, all: &mut Vec<Name>) {
    match b {
        Bind::Skip => {}
        Bind::Name { n, .. } => all.push(n),
        Bind::Parts(b) => b.iter().for_each(|b| names(&b.1, all)),
    }
}

fn names_of(b: &Bind) -> Vec<Name> {
    let mut all = vec![];
    names(b, &mut all);
    all
}

impl<'a> Lanes<'a> {
    fn new(x: &'a mut Cx, f: &'a Func) -> Lanes<'a> {
        let mut wrote = BTreeSet::new();
        f.each(&mut |s| {
            if let Sk::Assign { p, .. } = &s.k {
                wrote.extend(root(p));
            }
        });
        f.each_expr(&mut |e| {
            if let K::Un("&mut", a) = &e.k {
                wrote.extend(root(a));
            }
        });
        let result = result_level(&f.d);
        let (level, dirty, loops, found) = Default::default();
        Lanes { s: x.s, f, level, wrote, dirty, left: GRID, loops, result, found }
    }
    #[track_caller]
    fn refuse(&mut self, l: usize, name: Name, text: String) {
        let loc = std::panic::Location::caller();
        let site = crate::mutate::site_at(loc.file(), loc.line());
        if !crate::mutate::is_muted(site) {
            self.found.push((l, name, text, site));
        }
    }
    /// The atomics of an array have one scope: that of the group by its part, or that of the grid.
    fn scopes_of_atomics(&mut self) {
        let (mut parts, mut whole) = (BTreeSet::new(), BTreeMap::new());
        self.f.each_expr(&mut |e| {
            let (Some((_, args)), info) = (e.call(), self.s.i(e)) else { return };
            let Some(g) = info.func.map(|g| self.s.d(g)) else { return };
            if (g.owner, g.name) == (Some("group_id"), "part") {
                parts.extend(args.iter().filter_map(|a| root(&a.1)));
            }
            if let (Some("atomic"), Some(r)) = (g.owner, &info.receiver) {
                root(r).into_iter().for_each(|r| {
                    whole.entry(r).or_insert(e.l);
                });
            }
        });
        for n in parts {
            if let Some(l) = whole.get(n) {
                self.refuse(*l, "passes-conflict", format!("{n} by its part and directly"));
            }
        }
    }
    fn level(&self, e: &Ep) -> Level {
        let mut r = GRID;
        let info = self.s.i(e);
        if let K::Fld(a, n) = &e.k {
            if let Some(l) = a.id().filter(|a| !self.level.contains_key(a)).and_then(|a| builtin(a, n)) {
                return l;
            }
        }
        match &e.k {
            K::Id("lane") => r = LANE,
            K::Id(n) => r = self.level.get(n).copied().unwrap_or(GRID),
            K::Idx(..) | K::Idxn(..) => {
                if let Some(n) = root(e).filter(|n| self.wrote.contains(n)) {
                    r = if self.dirty.contains(n) { LANE } else { GROUP };
                }
            }
            K::Bin(_, a, b) if [a, b].iter().any(|x| self.s.i(x).ty.deref().n() == "flushed") => r = LANE,
            K::Call(f, args) => {
                if let Some(g) = info.func.map(|g| self.s.d(g)) {
                    if let Some(l) = result_level(&g) {
                        return l;
                    }
                    if differs(&g) {
                        r = LANE;
                    }
                }
                let word = if let K::Gen(f, _) = &f.k { f.id() } else { f.id() };
                let float = args.iter().any(|a| self.s.i(&a.1).ty.deref().is_float());
                if matches!(word, Some("bits_as" | "same_bits")) && float {
                    r = LANE;
                }
            }
            _ => {}
        }
        e.parts().into_iter().fold(r, |r, x| r.min(self.level(x)))
    }
    /// The level of the lanes that go on here.
    fn here(&self, l: Level) -> Level {
        l.min(self.left).min(self.loops.last().copied().unwrap_or(GRID))
    }
    fn leave_loop(&mut self, l: Level) {
        self.loops.last_mut().into_iter().for_each(|x| *x = l.min(*x));
    }
    /// The operations in an expression that a set of lanes does together.
    fn calls(&mut self, e: &Ep, l: Level) {
        let mut all = vec![];
        e.visit(&mut |y| all.push(y.clone()));
        for y in all {
            match &y.k {
                K::Un("&mut", a) => self.dirty.extend(root(a)),
                K::Try(a) => self.left = self.left.min(l).min(self.level(a)),
                K::Call(_, args) => {
                    if let Some(g) = self.s.i(&y).func {
                        self.together(&y, args, g, l);
                    }
                }
                _ => {}
            }
        }
    }
    fn together(&mut self, y: &Ep, args: &ast::Args, g: crate::sem::ty::Di, l: Level) {
        let d = self.s.d(g);
        if d.name == "barrier" && matches!(d.owner, Some("group_id" | "grid_id")) {
            self.dirty.clear();
        }
        let sets = asks(&d, "requires", r"\btogether\s*\(\s*\.\s*(\w+)");
        if sets.iter().filter_map(|q| level_of(q)).any(|q| q > l) {
            self.refuse(y.l, "barrier-divergent", d.name.into());
        }
        let params: Vec<Name> = self.s.signature(g).params.iter().map(|p| p.0).filter(|p| *p != "self").collect();
        for (v, set) in uniform(&d) {
            let at = params.iter().position(|p| *p == v);
            let named = args.iter().find(|a| a.0 == Some(v));
            let mut a = named.or_else(|| args.get(at?).filter(|a| a.0.is_none())).map(|a| &a.1);
            if let (Some(K::Un(_, z)), "copy_start") = (a.map(|a| &a.k), d.name) {
                a = if let K::Idx(_, i) = &z.k { Some(i) } else { None };
            }
            let set = level_of(set).unwrap_or(LANE);
            if a.is_some_and(|a| self.level(a) < set) {
                self.refuse(y.l, "barrier-divergent", format!("{}: {v} differs in the {}", d.name, LEVELS[set]));
            }
        }
    }
    fn go(&mut self, b: &[Arc<S>], l: Level) {
        b.iter().for_each(|s| self.statement(s, l));
    }
    /// Each way begins with the memory as it is now; afterwards all that one of them wrote is written.
    fn ways(&mut self, ways: &[(&[Arc<S>], Level)]) {
        let before = std::mem::take(&mut self.dirty);
        let mut after = BTreeSet::new();
        for (b, l) in ways {
            self.dirty = before.clone();
            self.go(b, *l);
            after.append(&mut self.dirty);
        }
        self.dirty = after;
    }
    fn statement(&mut self, y: &S, l: Level) {
        let l = self.here(l);
        match &y.k {
            Sk::If { c, a, e, when, .. } => {
                self.calls(c, l);
                let k = if *when { l } else { l.min(self.level(c)) };
                self.ways(&[(a, k), (e.as_deref().map_or(&[], |e| e), k)]);
            }
            Sk::Match { e, arms, .. } => {
                self.calls(e, l);
                let k = l.min(self.level(e));
                for p in arms.iter().flat_map(|a| &a.pats) {
                    if let Pat::Case(_, Some(parts)) = p {
                        parts.iter().flat_map(|p| names_of(&p.1)).for_each(|n| {
                            self.level.insert(n, k);
                        });
                    }
                }
                self.ways(&arms.iter().map(|a| (&a.b[..], k)).collect::<Vec<_>>());
            }
            Sk::Loop(x) => self.looped(x, l),
            Sk::Let { b, v, end, .. } => {
                v.iter().for_each(|v| self.calls(v, l));
                let k = v.as_ref().map_or(GRID, |v| self.level(v));
                for n in names_of(b) {
                    let changed = v.is_some() && self.wrote.contains(n);
                    self.level.insert(n, if changed { k.min(l) } else { k });
                }
                self.end(end, l.min(k));
            }
            Sk::Assign { p, v, end, .. } => {
                self.calls(v, l);
                self.calls(p, l);
                let n = root(p).unwrap_or("");
                if p.id().is_none() {
                    self.dirty.insert(n);
                }
                let k = self.level(v);
                if p.id().is_some() || self.level.contains_key(n) {
                    let old = self.level.get(n).copied().unwrap_or(GRID);
                    self.level.insert(n, old.min(k).min(l));
                }
                self.end(end, l.min(k));
            }
            Sk::Expr { e, end } => {
                self.calls(e, l);
                self.end(end, l.min(self.level(e)));
            }
            Sk::Return { v, end, .. } => {
                v.iter().for_each(|v| self.calls(v, l));
                let k = v.as_ref().map_or(l, |v| l.min(self.level(v)));
                self.end(end, k);
                self.left = self.left.min(l);
                if let (Some(want), Some(_)) = (self.result.filter(|w| k < *w), v) {
                    self.refuse(y.l, "barrier-divergent", format!("the result differs in the {}", LEVELS[want]));
                }
            }
            Sk::Jump { .. } => self.leave_loop(l),
            _ => {
                y.exprs().into_iter().for_each(|e| self.calls(e, l));
                y.bodies().into_iter().for_each(|b| self.go(b, l));
            }
        }
    }
    fn end(&mut self, e: &End, l: Level) {
        match e {
            End::None => {}
            End::Val(e) => self.calls(e, l),
            End::Block(_, b) | End::Arm(_, b) => self.go(b, l),
        }
    }
    fn looped(&mut self, x: &Loop, l: Level) {
        let head: Vec<&Ep> = x.c.iter().chain(&x.src).collect();
        self.loops.push(GRID);
        let before = self.dirty.clone();
        // Levels only fall, and there are few: the third time finds nothing new.
        for time in 0..3 {
            let k = head.iter().fold(l, |k, e| k.min(self.level(e)));
            let at = if time == 0 { l } else { k.min(self.loops[self.loops.len() - 1]) };
            head.iter().for_each(|e| self.calls(e, at));
            for n in x.v.iter().flat_map(names_of).chain(x.n) {
                let old = self.level.get(n).copied().unwrap_or(GRID);
                self.level.insert(n, old.min(k));
            }
            self.go(&x.b, k);
        }
        self.loops.pop();
        x.e.iter().for_each(|e| self.go(e, l));
        self.dirty.extend(before);
    }
}

/// Does the result differ from lane to lane, whatever the arguments are?
fn differs(g: &Decl) -> bool {
    let each = matches!(g.name, "rank_by" | "swap") || g.name.starts_with("fetch_") || g.owner == Some("subgroup_id");
    let rounded = g.has("error") || g.name.ends_with("_approx");
    each || rounded || (g.owner, g.name) == (Some("atomic"), "load")
}
