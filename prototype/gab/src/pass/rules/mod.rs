//! Refusals that follow from the shape of declarations and bodies; no clause is decided here.
pub mod body;
pub mod caps;
pub mod decl;
pub mod device;
pub mod duty;
pub mod flow;
pub mod hardware;
pub mod lanes;
pub mod limits;
pub mod timing;
pub mod ways;
pub mod written;

use super::{Func, Report};
use crate::base::name::Name;
use crate::sem::ty::{Di, Mi};
use crate::sem::Sem;
use std::collections::{BTreeMap, BTreeSet};

/// The programs, their functions, and which function reaches which by calls.
pub struct Cx<'a> {
    pub s: &'a mut Sem,
    pub r: Report,
    pub all: Vec<Func>,
    /// The functions this choice checks as their subject: after the standing choice,
    /// only those that reach a `when`; the rest stand in `all` for lookups.
    pub only: BTreeSet<Di>,
    pub programs: Vec<Mi>,
    pub calls: BTreeMap<Di, BTreeSet<Di>>,
    pub reach: BTreeMap<Di, BTreeSet<Di>>,
    pub ways: ways::Ways,
}

impl Cx<'_> {
    pub fn reaches(&self, a: Di, b: Di) -> bool {
        self.reach.get(&a).is_some_and(|r| r.contains(&b))
    }
    pub fn mine(&self, f: &Func) -> bool {
        self.only.contains(&f.i)
    }
    /// What a call of the function does: the stated uses and those of its body.
    pub fn uses(&mut self, i: Di) -> BTreeSet<Name> {
        let d = self.s.d(i);
        let mut r: BTreeSet<Name> = d.uses.iter().map(|u| u.0).collect();
        if d.body.is_some() {
            r.extend(self.s.effects(i).iter().map(|u| u.0));
        }
        r
    }
}

fn called(s: &Sem, f: &Func) -> BTreeSet<Di> {
    let mut all = BTreeSet::new();
    f.each_expr(&mut |e| all.extend(e.call().and(s.i(e).func)));
    all
}

fn closure(calls: &BTreeMap<Di, BTreeSet<Di>>, from: Di) -> BTreeSet<Di> {
    let (mut all, mut todo) = (BTreeSet::new(), vec![from]);
    while let Some(x) = todo.pop() {
        for y in calls.get(&x).into_iter().flatten() {
            if all.insert(*y) {
                todo.push(*y);
            }
        }
    }
    all
}

pub fn run(s: &mut Sem) -> Report {
    super::worlds_run(s, |s, w, first| run_world(s, w, first))
}

fn run_world(s: &mut Sem, w: &[(usize, bool)], first: bool) -> Report {
    let ids: Vec<Di> = super::functions(s).into_iter().filter(|i| s.active_in(*i, w)).collect();
    let only: BTreeSet<Di> = ids
        .iter()
        .copied()
        .filter(|i| first || s.configs_for(*i).iter().any(|c| !c.is_empty()))
        .collect();
    let all: Vec<Func> = ids.into_iter().map(|i| Func::of(s, i)).collect();
    let calls: BTreeMap<_, _> = all.iter().map(|f| (f.i, called(s, f))).collect();
    let ways = ways::Ways::of(s, &all);
    let reach = calls.keys().map(|i| (*i, closure(&ways.to, *i))).collect();
    let programs = super::programs(s);
    let mut x = Cx { s, r: Report::new("rules"), all, only, programs, calls, reach, ways };
    decl::check(&mut x);
    body::check(&mut x);
    lanes::check(&mut x);
    flow::check(&mut x);
    duty::check(&mut x);
    timing::check(&mut x);
    hardware::check(&mut x);
    let atomics = caps::check(&mut x);
    device::check(&mut x);
    limits::check(&mut x);
    x.r.summary = format!("{} functions, {atomics} operations on atomics", x.all.len());
    x.r
}
