//! The checker of certificates against computed values. A step of a certificate states a clause. Steps are damaged, in
//! what they state and in how they prove it, and whatever the checker still lets pass has to be true: of a clause the
//! falsifier finds no values that break it, a conclusion from other clauses is decided exactly, a condition is compared.
use super::world::{Falsifier, World};
use super::Tally;
use crate::base::rng::Rng;
use crate::vc::cert::{Checker, Lit, Prem, Proof, Src, Step};
use crate::vc::{big::Big, term::*};
use std::collections::BTreeMap;
use crate::vc::fast::HashSet;
use std::rc::Rc;

pub struct Damaged {
    how: &'static str,
    clause: Vec<Lit>,
    step: Step,
}

fn kind(s: &Step) -> String {
    let text = format!("{s:?}");
    text.split(['(', ' ']).next().unwrap_or("").to_string()
}

/// One step of each kind in the certificate; of the kinds that every certificate has, only now and then.
fn some(p: &Proof, need: &[usize], rng: &mut Rng) -> Vec<usize> {
    let mut of_kind: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    need.iter().for_each(|i| of_kind.entry(kind(&p.steps[*i].1)).or_default().push(*i));
    let common = |k: &str| matches!(k, "Given" | "Follows" | "Gate" | "Choice" | "Sum");
    of_kind.into_iter().filter_map(|(k, v)| (!common(&k) || rng.x(0.3)).then(|| rng.of(&v))).collect()
}

/// Some steps of the certificate, as they are and damaged.
pub fn audit(p: &Proof, rng: &mut Rng, tally: &mut Tally) {
    let mut p = Proof { atoms: p.atoms.clone(), steps: p.steps.clone() };
    let need = p.needed().expect("a certificate");
    for i in some(&p, &need, rng) {
        let (clause, step) = p.steps[i].clone();
        let name = kind(&step);
        let mut all = vec![Damaged { how: "as it is", clause: clause.clone(), step: step.clone() }];
        all.extend(other_statements(&mut p, &clause, &step, rng));
        all.extend(other_proofs(i, &clause, &step, rng));
        for d in all {
            let row = tally.rows.entry((name.clone(), d.how)).or_default();
            row.tried += 1;
            let passed = Checker::alone(&p, i, &d.clause, &d.step).is_ok();
            let broken = broken(&p, i, &d, rng);
            row.passed += passed as usize;
            row.broken += broken.is_some() as usize;
            row.moved += (passed && d.clause != clause) as usize;
            if passed && d.how != "as it is" && row.shown.len() < 3 {
                row.shown.push(format!("{}   by {:?}", p.clause_text(&d.clause), d.step));
            }
            if let Some(why) = broken.filter(|_| passed) {
                let text = p.clause_text(&d.clause);
                tally.wrong.push(format!("{name}, {}: {text} passes and is false: {why}", d.how));
            }
        }
    }
}

/// The same step for another clause.
fn other_statements(p: &mut Proof, clause: &[Lit], step: &Step, rng: &mut Rng) -> Vec<Damaged> {
    if clause.is_empty() {
        return vec![];
    }
    let mut o = vec![];
    let at = rng.to(clause.len());
    let with = |l: Lit| {
        let mut c = clause.to_vec();
        c[at] = l;
        c
    };
    let mut less = clause.to_vec();
    less.remove(at);
    let mut say = |how, clause| o.push(Damaged { how, clause, step: step.clone() });
    say("a literal left out", less);
    say("a literal negated", with(clause[at] ^ 1));
    let (atom, holds) = (p.atoms[(clause[at] >> 1) as usize], clause[at] & 1 == 0);
    for (how, t) in other_sides(atom, holds) {
        p.atoms.push(t);
        say(how, with((p.atoms.len() as Lit - 1) * 2 + !holds as Lit));
    }
    if let Some((t, step)) = turned(atom, holds, at, step) {
        p.atoms.push(t);
        o.push(Damaged { how: "a part and its factors turned", clause: with((p.atoms.len() as Lit - 1) * 2 + 1), step });
    }
    o
}

/// The literal at a place says the opposite, and each factor of it has the other sign: the parts add up as before, only
/// the signs are wrong.
fn turned(atom: T, holds: bool, at: usize, step: &Step) -> Option<(T, Step)> {
    let n = node(atom);
    if n.op != Op::Le {
        return None;
    }
    let t = if holds { le(n.a[0], add(n.a[1], int(1))) } else { le(n.a[1], n.a[0]) };
    let mine = |s: &Src| matches!(s, Src::Lit(i) if *i == at);
    let step = match step {
        Step::Sum(v) => {
            let one = |(k, p): &(Big, Prem)| match p {
                Prem::Lit(i, _) if *i == at => (k.neg(), p.clone()),
                _ => (k.clone(), p.clone()),
            };
            Step::Sum(v.iter().map(one).collect())
        }
        Step::Products(v) => {
            let sign = |k: &Big, odd: bool| if odd { k.neg() } else { k.clone() };
            let one = |(k, a, b): &(Big, Src, Src)| (sign(k, mine(a) != mine(b)), a.clone(), b.clone());
            Step::Products(v.iter().map(one).collect())
        }
        _ => return None,
    };
    (node(t).op == Op::Le).then_some((t, step))
}

/// The comparison of a literal made stronger by one, and turned around.
fn other_sides(atom: T, holds: bool) -> Vec<(&'static str, T)> {
    let n = node(atom);
    if n.op != Op::Le && n.op != Op::Eq || sort(n.a[0]) != Sort::Int {
        return vec![];
    }
    let (a, b) = (n.a[0], n.a[1]);
    let by = int(if holds { -1 } else { 1 });
    let mut v = match n.op {
        Op::Le => vec![("a bound moved by one", le(a, add(b, by))), ("the sides exchanged", le(b, a))],
        _ => vec![("a bound moved by one", eq(a, add(b, by)))],
    };
    // the simplified term of another kind is no literal
    v.retain(|x| matches!(node(x.1).op, Op::Le | Op::Eq));
    v
}

/// Another way to the same clause.
fn other_proofs(at: usize, clause: &[Lit], step: &Step, rng: &mut Rng) -> Vec<Damaged> {
    let mut o = vec![];
    let mut say = |how, step| o.push(Damaged { how, clause: clause.to_vec(), step });
    match step {
        Step::Sum(v) if !v.is_empty() => {
            other_sums(v, rng).into_iter().for_each(|(how, v)| say(how, Step::Sum(v)));
        }
        Step::Split(i, a, b) => {
            other_sums(a, rng).into_iter().for_each(|(how, v)| say(how, Step::Split(*i, v, b.clone())));
            say("the halves exchanged", Step::Split(*i, b.clone(), a.clone()));
        }
        Step::Products(v) => {
            other_products(v, rng).into_iter().for_each(|(how, v)| say(how, Step::Products(v)));
        }
        Step::Follows(reasons) => {
            let i = rng.to(reasons.len().max(1));
            let mut less = reasons.clone();
            if i < less.len() {
                less.remove(i);
                say("a reason left out", Step::Follows(less));
                let mut other = reasons.clone();
                other[i] = rng.to(at) as u32;
                say("another reason", Step::Follows(other));
            }
        }
        Step::Bit(t, i, open) => say("another place", Step::Bit(*t, i + 1, *open)),
        Step::Differ(a, b, k) => say("another place", Step::Differ(*a, *b, k - 1)),
        Step::Digits(t, k) => say("another place", Step::Digits(*t, k - 1)),
        Step::DivDef(t, k) => say("another place", Step::DivDef(*t, (k + 1) % 3)),
        Step::DivBy(t, k) => say("another place", Step::DivBy(*t, add(*k, int(1)))),
        Step::Word(t, x, y) => say("another place", Step::Word(*t, add(*x, int(1)), *y)),
        _ => {}
    }
    o
}

fn one_more(k: &Big) -> Big {
    k.add(&Big::from(1))
}

type Sum = Vec<(Big, Prem)>;
fn other_sums(v: &Sum, rng: &mut Rng) -> Vec<(&'static str, Sum)> {
    let i = rng.to(v.len());
    let with = |part: (Big, Prem)| {
        let mut v = v.clone();
        v[i] = part;
        v
    };
    let (k, part) = v[i].clone();
    let turned = match &part {
        Prem::Lit(l, up) => Prem::Lit(*l, !up),
        Prem::Lo(t) => Prem::Hi(*t),
        Prem::Hi(t) => Prem::Lo(*t),
    };
    let mut less = v.clone();
    less.remove(i);
    vec![
        ("another factor", with((one_more(&k), part.clone()))),
        ("a factor below 0", with((k.neg(), part))),
        ("the other side of a part", with((k, turned))),
        ("a part left out", less),
    ]
}

type Products = Vec<(Big, Src, Src)>;
fn other_products(v: &Products, rng: &mut Rng) -> Vec<(&'static str, Products)> {
    let i = rng.to(v.len());
    let with = |part: (Big, Src, Src)| {
        let mut v = v.clone();
        v[i] = part;
        v
    };
    let (k, a, b) = v[i].clone();
    let mut less = v.clone();
    less.remove(i);
    vec![
        ("another factor", with((one_more(&k), a.clone(), b.clone()))),
        ("a factor below 0", with((k.neg(), a.clone(), b))),
        ("a part left out", less),
        ("a square", with((k, a.clone(), a))),
    ]
}

/// Values, or a choice of truths, under which the clause is false though what it rests on holds.
fn broken(p: &Proof, at: usize, d: &Damaged, rng: &mut Rng) -> Option<String> {
    match &d.step {
        Step::Given(t) => {
            let same = d.clause.len() == 1 && {
                let (atom, holds) = (p.atoms[(d.clause[0] >> 1) as usize], d.clause[0] & 1 == 0);
                *t == if holds { atom } else { not(atom) }
            };
            (!same).then(|| "it is another condition".into())
        }
        Step::Follows(reasons) => {
            let mut clauses: Vec<&[Lit]> = vec![];
            for r in reasons {
                if *r as usize >= at {
                    return Some("a later clause".into());
                }
                clauses.push(&p.steps[*r as usize].0);
            }
            let chosen = d.clause.iter().map(|l| l ^ 1).collect();
            let mut left = 100_000;
            meets(&clauses, chosen, &mut left).then(|| "the reasons hold without it".into())
        }
        Step::Witness(_, names) => no_witness(p, d, names, rng),
        Step::Instance(_, terms) => falsify(p, d, terms.clone(), rng),
        _ => falsify(p, d, vec![], rng),
    }
}

fn falsify(p: &Proof, d: &Damaged, places: Vec<T>, rng: &mut Rng) -> Option<String> {
    let sides: Vec<_> = d.clause.iter().map(|l| (p.atoms[(l >> 1) as usize], l & 1 == 0)).collect();
    Falsifier::new(&sides, places, rng).run(rng, super::STARTS)
}

/// A witness may be chosen: the clause is false where no choice of the names makes it true.
fn no_witness(p: &Proof, d: &Damaged, names: &[T], rng: &mut Rng) -> Option<String> {
    let holds = |w: &World| d.clause.iter().any(|l| w.holds(p.atoms[(l >> 1) as usize]) == (l & 1 == 0));
    (0..super::STARTS).find_map(|_| {
        let pool = Rc::new(super::world::borders(rng));
        let mut w = World::new(rng.next(), pool, Rc::default());
        w.left.set(100_000);
        (!choose(&mut w, names, &holds) && w.left.get() > 0).then(|| "no witness".to_string())
    })
}

fn choose(w: &mut World, names: &[T], holds: &impl Fn(&World) -> bool) -> bool {
    let Some((x, rest)) = names.split_first() else {
        return holds(w);
    };
    w.domain(sort(*x)).into_iter().any(|v| {
        w.put(*x, v);
        choose(w, rest, holds)
    })
}

/// Whether some choice of truths makes all clauses true together with the chosen literals; no after `left` literals.
fn meets(clauses: &[&[Lit]], mut chosen: HashSet<Lit>, left: &mut usize) -> bool {
    if chosen.iter().any(|l| chosen.contains(&(l ^ 1))) {
        return false;
    }
    loop {
        if *left == 0 {
            return false;
        }
        *left = left.saturating_sub(clauses.iter().map(|c| c.len()).sum::<usize>() + 1);
        let mut shortest: Option<Vec<Lit>> = None;
        for c in clauses {
            if c.iter().any(|l| chosen.contains(l)) {
                continue;
            }
            let left: Vec<Lit> = c.iter().copied().filter(|l| !chosen.contains(&(l ^ 1))).collect();
            if shortest.as_ref().is_none_or(|s| left.len() < s.len()) {
                shortest = Some(left);
            }
        }
        match shortest {
            None => return true,
            Some(s) if s.is_empty() => return false,
            Some(s) if s.len() == 1 => chosen.insert(s[0]),
            Some(s) => {
                let mut with = |l: Lit| {
                    let mut c = chosen.clone();
                    c.insert(l);
                    meets(clauses, c, left)
                };
                return with(s[0]) || with(s[0] ^ 1);
            }
        };
    }
}
