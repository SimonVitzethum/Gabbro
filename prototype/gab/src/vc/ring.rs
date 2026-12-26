//! The rules of section 11.4 for the ring, for every number of places N. Counters of 2^w steps with N a power of two not above 2^w are
//! read as whole numbers, since N divides 2^w; a place depends on a counter only through its rest by N, so 0 <= h < N is enough, and all
//! others lie within a few N of it: a rest is then a choice between a few differences.
use super::{solve::*, term::*};
use crate::pass::Report;
use crate::sem::Refusal;

pub fn run() -> Report {
    let mut report = Report::new("ring");
    let v = |s: &str| cst(s, Sort::Int);
    let (n, p, h, z, one) = (v("N"), v("p"), v("h"), int(0), int(1));
    let up = |x: T| add(x, one);
    // the counters are h and the distances from it
    let rest = |x: T| {
        let mut r = x;
        for k in -4..4i64 {
            let y = sub(x, mul(int(k), n));
            r = ite(and(vec![le(z, y), lt(y, n)]), y, r);
        }
        r
    };
    let ring = |a: T, b: T, x: T| and(vec![le(z, x), lt(x, n), lt(rest(sub(x, a)), sub(b, a))]);
    let full = |a: T, b: T, x: T| ring(a, b, x);
    let empty = |a: T, b: T, x: T| ring(b, add(a, n), x);
    let inv = |a: T, b: T| and(vec![le(a, b), le(sub(b, a), n)]);
    let base = vec![le(one, n), le(z, h), lt(h, n)];
    let (mut ok, mut all) = (0, 0);
    let mut ask = |name: &str, hyp: Vec<T>, goal: T, good: bool| {
        let mut s = Solver::new(super::step::CLAUSE_STEPS, super::step::CLAUSE_SIZE);
        let mut pc = base.clone();
        pc.extend(hyp);
        let r = s.prove(&pc, goal);
        if good {
            all += 1;
            ok += (r == Ans::Proved) as i32;
        }
        let refused = |text: &str| Refusal { file: "ring", line: 0, name: "ring", text: format!("{name}: {text}"), site: 0 };
        match (r, good) {
            (Ans::Proved, true) | (Ans::Refuted, false) => {}
            (Ans::Proved, false) => report.refusals.push(refused("a wrong ring is accepted")),
            _ => report.refusals.push(refused("not proved")),
        }
    };
    let (t, h2, t2, k) = (v("t"), v("h2"), v("t2"), v("k"));
    let slot = and(vec![le(z, p), lt(p, n)]);
    ask(
        "definition: the places are those counted",
        vec![inv(h, t), le(z, k), lt(k, sub(t, h))],
        full(h, t, rest(add(h, k))),
        true,
    );
    ask("disjoint", vec![inv(h, t), slot], not(and(vec![full(h, t, p), empty(h, t, p)])), true);
    ask("together all places", vec![inv(h, t), slot], or(vec![full(h, t, p), empty(h, t, p)]), true);
    ask(
        "start: nothing is given with contents",
        vec![],
        and(vec![not(full(z, z, p)), imp(slot, empty(z, z, p))]),
        true,
    );
    let old = vec![inv(h2, t), le(h, h2), inv(h, t)];
    let with = |v: &Vec<T>, x: T| {
        let mut o = v.clone();
        o.push(x);
        o
    };
    let room = not(eq(sub(t, h), n));
    let push = with(&old, room);
    ask("push: the place is held", push.clone(), empty(h, t, rest(t)), true);
    ask("push: an old head gives fewer places", old.clone(), imp(empty(h, t, p), empty(h2, t, p)), true);
    ask(
        "push: the store gives exactly the written place",
        push.clone(),
        and(vec![imp(and(vec![full(h2, up(t), p), not(full(h2, t, p))]), eq(p, rest(t))), full(h2, up(t), rest(t))]),
        true,
    );
    ask("push: tail - head <= N again", push, inv(h2, up(t)), true);
    let oldt = vec![inv(h, t2), le(h, t), le(t, t2)];
    let pop = with(&oldt, not(eq(t, h)));
    ask("pop: the place is held", pop.clone(), full(h, t, rest(h)), true);
    ask("pop: an old tail gives fewer places", oldt, imp(full(h, t, p), full(h, t2, p)), true);
    ask(
        "pop: the store gives exactly the emptied place",
        pop.clone(),
        and(vec![imp(and(vec![empty(up(h), t2, p), not(empty(h, t2, p))]), eq(p, rest(h))), empty(up(h), t2, rest(h))]),
        true,
    );
    ask("pop: tail - head <= N again", pop, inv(up(h), t2), true);
    ask("push without the test", old, empty(h, t, rest(t)), false);
    report.summary = format!("{ok} of {all} statements about a ring of any length proved");
    report
}
