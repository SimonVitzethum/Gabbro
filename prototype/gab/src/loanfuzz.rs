//! Loan fuzz: small random programs over loan places in variables, record
//! fields and an array, with tickets that borrow or take them, failing
//! waits and runs, helpers that fail or not, `take_back`, `free`,
//! `hand_over`, `replace`/`take`, nested loops with `break`/`continue`,
//! and `defer else` frees. Each program is Gabbro text for `sem` and `bor`
//! and a node tree for the interpreter below, which tracks for every loan
//! place who may touch it: held, lent borrowed or by value to a ticket,
//! moving, in quarantine, or ended. The interpreter explores every
//! failure of a dispatch, wait, run, helper call and take_back, at every
//! loop pass; it shares no state logic with `bor`. A program the checker
//! accepts but the interpreter condemns is a finding, printed shrunk.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::bor;
use crate::sem;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;

pub(crate) const PREAMBLE: &str = r#"use compute.histogram.ComputeBoard;
declare board: platform[ComputeBoard];
type words = lent[[]u32, board.gpu, .read_write];
fn double(xs: &mut []u32) on grid(xs.len, group: 64) { xs[lane.index] *%= 2; }
record Two { a: words; b: words; arr: [4]optional[words]; }
fn help_run(q: &mut accelerator.queue[board.gpu], loan: &mut words) else Failed uses machine, wait event {
    double.run(q, xs: loan, until: time.seconds(1).from_now()) else fail Failed();
}
fn help_nomem(loan: &mut words) else OutOfMemory uses allocate {
    let p = pages.allocate(1)?;
    p.free();
}
fn help_tb(loan: words) else Failed uses machine {
    let back = loan.take_back() else fail Failed();
    back.free();
}
"#;

// Places: 0 l0, 1 l1, 2 two.a, 3 two.b, 4 arr[i] (any element), 5 arr[0],
// 6 arr[1], 7+ locals taken out of the array.
fn expr(place: usize) -> String {
    match place {
        0 => "l0".into(),
        1 => "l1".into(),
        2 => "two.a".into(),
        3 => "two.b".into(),
        4 => "two.arr[i]".into(),
        5 => "two.arr[0]".into(),
        6 => "two.arr[1]".into(),
        7 => "two.arr[2]".into(),
        8 => "two.arr[3]".into(),
        _ => format!("x{place}"),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LS {
    Held,
    TicketB,
    TicketV,
    Moving,
    Quarantine,
    Gone,
}

#[derive(Clone, Debug)]
enum Node {
    DispatchB { place: usize, ticket: usize },
    DispatchV { place: usize, ticket: usize },
    DispatchMoving { place: usize, ticket: usize },
    Wait { ticket: usize, place: usize, handler: Vec<Node>, by_value: bool },
    Use { place: usize },
    TakeBack { place: usize },
    Free { place: usize },
    HandOver { ticket: usize, place: usize },
    MovingWait { place: usize, handler: Vec<Node> },
    MovingFree { place: usize },
    RunB { place: usize, handler: Vec<Node> },
    // 0 help_run (&mut), 1 help_nomem (&mut), 2 help_tb (by value)
    CallHelper { kind: u8, place: usize, handler: Vec<Node> },
    DeferElseFree { place: usize },
    DeferElseWait { ticket: usize, place: usize, by_value: bool },
    MoveToArr { src: usize, dst: usize },
    Replace { dst: usize, src: usize, id: usize },
    TakeBlock { place: usize, local: usize, body: Vec<Node> },
    If { then: Vec<Node>, els: Vec<Node> },
    Loop { label: Option<String>, body: Vec<Node> },
    Jump { word: String, label: Option<String> },
    Fail,
}

#[derive(Clone)]
pub(crate) struct Prog {
    nodes: Vec<Node>,
}

// ---------------- generation (success path only) ----------------

#[derive(Clone)]
struct Gen {
    loan: BTreeMap<usize, LS>,
    ticket: BTreeMap<usize, (usize, bool)>,
    held: BTreeSet<usize>,
    next_t: usize,
    next_local: usize,
}

impl Gen {
    fn new() -> Gen {
        let mut loan = BTreeMap::new();
        for p in [0usize, 1, 2, 3] {
            loan.insert(p, LS::Held);
        }
        loan.insert(4, LS::Gone);
        loan.insert(5, LS::Gone);
        loan.insert(6, LS::Gone);
        loan.insert(7, LS::Gone);
        loan.insert(8, LS::Gone);
        Gen { loan, ticket: BTreeMap::new(), held: BTreeSet::new(), next_t: 0, next_local: 16 }
    }
    fn st(&self, p: usize) -> LS {
        self.loan.get(&p).copied().unwrap_or(LS::Gone)
    }
    fn set(&mut self, p: usize, s: LS) {
        self.loan.insert(p, s);
        if (5..=8).contains(&p) {
            let any_q = [5usize, 6, 7, 8].iter().any(|q| self.st(*q) == LS::Quarantine);
            let any_h = [5usize, 6, 7, 8].iter().any(|q| self.st(*q) == LS::Held);
            self.loan.insert(4, if any_q { LS::Quarantine } else if any_h { LS::Held } else { LS::Gone });
        }
        if p == 4 && s == LS::Quarantine {
            for q in [5usize, 6, 7, 8] {
                self.loan.insert(q, LS::Quarantine);
            }
        }
    }
    fn ticket(&mut self) -> usize {
        let t = self.next_t;
        self.next_t += 1;
        t % 32
    }
    fn held_places(&self) -> Vec<usize> {
        (0..4).filter(|p| self.st(*p) == LS::Held).collect()
    }
    fn tickets(&self) -> Vec<(usize, usize, bool)> {
        self.ticket.iter().map(|(t, (p, v))| (*t, *p, *v)).collect()
    }
}

fn quarantine_of(loan: &BTreeMap<usize, LS>, failed: usize) -> BTreeMap<usize, LS> {
    let mut m = loan.clone();
    m.insert(failed, LS::Quarantine);
    if failed == 4 {
        for q in [5usize, 6, 7, 8] {
            m.insert(q, LS::Quarantine);
        }
    }
    m
}

/// A handler for a failure: a few wrong or right uses, then the tickets
/// that are still out are waited, the record fields are freed, and the
/// program fails. The loans l0/l1 are freed by the top-level defer else.
fn gen_handler(rng: &mut Rng, loan0: &BTreeMap<usize, LS>, held0: &BTreeSet<usize>, tickets0: &[(usize, usize, bool)], moved0: &BTreeSet<usize>, next_t: &mut usize, next_local: &mut usize) -> Vec<Node> {
    let mut loan: BTreeMap<usize, LS> = loan0.clone();
    let mut held: BTreeSet<usize> = held0.clone();
    let mut tickets: Vec<(usize, usize, bool)> = tickets0.to_vec();
    let mut moved: BTreeSet<usize> = moved0.clone();
    let st = |loan: &BTreeMap<usize, LS>, p: usize| loan.get(&p).copied().unwrap_or(LS::Gone);
    let mut out: Vec<Node> = vec![];
    for _ in 0..rng.to(2) {
        let p = rng.to(4);
        let t = *next_t % 32;
        *next_t += 1;
        let present = matches!(st(&loan, p), LS::Held | LS::TicketB | LS::Quarantine);
        match rng.to(12) {
            0 if present => {
                out.push(Node::DispatchB { place: p, ticket: t });
                loan.insert(p, LS::TicketB);
                tickets.push((t, p, false));
                }
            1 if p < 2 && st(&loan, p) == LS::Held => {
                out.push(Node::DispatchV { place: p, ticket: t });
                loan.insert(p, LS::TicketV);
                tickets.push((t, p, true));
                moved.insert(p);
                }
            2 if present => out.push(Node::Use { place: p }),
            3 if p < 2 && present => {
                out.push(Node::TakeBack { place: p });
                loan.insert(p, LS::Gone);
            }
            4 if p < 2 && present => {
                out.push(Node::Free { place: p });
                loan.insert(p, LS::Gone);
            }
            5 if present => {
                out.push(Node::RunB { place: p, handler: vec![Node::Fail] });
            }
            6 if held.contains(&p) && st(&loan, p) == LS::Moving => {
                out.push(Node::MovingFree { place: p });
                loan.insert(p, LS::Gone);
                held.remove(&p);
            }
            7 if !tickets.is_empty() => {
                let (tt, ll, bv) = tickets[rng.to(tickets.len())];
                let mut hs = loan.clone();
                hs.insert(ll, LS::Quarantine);
                out.push(Node::Wait { ticket: tt, place: ll, handler: fail_tpl(&hs, &moved), by_value: bv });
                loan.insert(ll, if bv { LS::Gone } else { LS::Held });
                tickets.retain(|x| *x != (tt, ll, bv));
            }
            8 if present => {
                out.push(Node::CallHelper { kind: 0, place: p, handler: vec![Node::Fail] });
            }
            9 => {
                let dst = [4usize, 5, 6][rng.to(3)];
                let src = rng.to(2);
                let rid = *next_local;
                *next_local += 1;
                out.push(Node::Replace { dst, src, id: rid });
                let ss = st(&loan, src);
                loan.insert(src, LS::Gone);
                loan.insert(dst, ss);
                if dst == 4 {
                    loan.insert(5, ss);
                    loan.insert(6, ss);
                }
            }
            10 => {
                let place = [4usize, 5, 6][rng.to(3)];
                let local = *next_local;
                *next_local += 1;
                out.push(Node::TakeBlock { place, local, body: vec![Node::Use { place: local }, Node::Free { place: local }] });
                loan.insert(place, LS::Gone);
                loan.insert(local, LS::Gone);
                if place == 4 {
                    loan.insert(5, LS::Gone);
                    loan.insert(6, LS::Gone);
                }
            }
            _ if present => out.push(Node::Use { place: p }),
            _ => {}
        }
        let _ = next_local;
    }
    for (tt, ll, bv) in tickets.clone() {
        let mut hs = loan.clone();
        hs.insert(ll, LS::Quarantine);
        out.push(Node::Wait { ticket: tt, place: ll, handler: fail_tpl(&hs, &moved), by_value: bv });
        loan.insert(ll, if bv { LS::Gone } else { LS::Held });
    }
    for p in held.clone() {
        if st(&loan, p) == LS::Moving {
            out.push(Node::MovingFree { place: p });
            loan.insert(p, LS::Gone);
        }
    }
    // Fields of the borrowed record stay with the record; no free here.
    for p in [0usize, 1] {
        if st(&loan, p) == LS::Quarantine && !out.iter().any(|n| matches!(n, Node::Free { place } if *place == p)) {
            // left to the top-level defer else
        }
    }
    out.push(Node::Fail);
    out
}

fn fail_tpl(loan: &BTreeMap<usize, LS>, moved: &BTreeSet<usize>) -> Vec<Node> {
    let _ = moved;
    let mut out: Vec<Node> = vec![];
    for p in [0usize, 1, 2, 3] {
        match loan.get(&p).copied() {
            Some(LS::Quarantine) if p < 2 && !moved.contains(&p) => out.push(Node::Free { place: p }),
            Some(LS::Moving) => out.push(Node::MovingFree { place: p }),
            _ => {}
        }
    }
    out.push(Node::Fail);
    out
}

fn handler_for(rng: &mut Rng, g: &Gen, failed: usize, exclude_ticket: Option<usize>) -> Vec<Node> {
    let loan = quarantine_of(&g.loan, failed);
    let tickets: Vec<(usize, usize, bool)> = g.tickets().into_iter().filter(|x| Some(x.0) != exclude_ticket).collect();
    let moved: BTreeSet<usize> = g.loan.iter().filter(|(_, v)| **v == LS::TicketV).map(|(p, _)| *p).collect();
    let mut nt = g.next_t;
    let mut nl = g.next_local;
    gen_handler(rng, &loan, &g.held, &tickets, &moved, &mut nt, &mut nl)
}

fn gen_atomic(rng: &mut Rng, g: &mut Gen, budget: usize) -> Vec<Node> {
    let mut out: Vec<Node> = vec![];
    for _ in 0..budget {
        let held = g.held_places();
        if held.is_empty() {
            break;
        }
        let p = held[rng.to(held.len())];
        match rng.to(4) {
            0 if g.ticket.len() < 30 => {
                let t = g.ticket();
                out.push(Node::DispatchB { place: p, ticket: t });
                g.loan.insert(p, LS::TicketB);
                g.ticket.insert(t, (p, false));
                let h = handler_for(rng, g, p, Some(t));
                out.push(Node::Wait { ticket: t, place: p, handler: h, by_value: false });
                g.loan.insert(p, LS::Held);
                g.ticket.remove(&t);
            }
            1 => {
                let h = handler_for(rng, g, p, None);
                out.push(Node::RunB { place: p, handler: h });
            }
            2 => {
                let h = handler_for(rng, g, p, None);
                out.push(Node::CallHelper { kind: 0, place: p, handler: h });
            }
            _ => out.push(Node::Use { place: p }),
        }
    }
    out
}

fn gen_seq(rng: &mut Rng, g: &mut Gen, budget: usize, root: bool, depth: usize) -> Vec<Node> {
    let mut out: Vec<Node> = vec![];
    let mut left = budget;
    while left > 0 {
        left -= 1;
        let held = g.held_places();
        let owned_held: Vec<usize> = held.iter().copied().filter(|p| *p < 2).collect();
        let tickets = g.tickets();
        let roll = rng.to(100);
        if roll < 12 && !held.is_empty() && g.ticket.len() < 30 {
            let p = held[rng.to(held.len())];
            let t = g.ticket();
            out.push(Node::DispatchB { place: p, ticket: t });
            g.set(p, LS::TicketB);
            g.ticket.insert(t, (p, false));
        } else if roll < 20 && !owned_held.is_empty() && g.ticket.len() < 30 {
            let p = owned_held[rng.to(owned_held.len())];
            let t = g.ticket();
            out.push(Node::DispatchV { place: p, ticket: t });
            g.set(p, LS::TicketV);
            g.ticket.insert(t, (p, true));
        } else if roll < 28 && !tickets.is_empty() {
            let (t, p, bv) = tickets[rng.to(tickets.len())];
            let h = handler_for(rng, g, p, Some(t));
            out.push(Node::Wait { ticket: t, place: p, handler: h, by_value: bv });
            g.set(p, if bv { LS::Gone } else { LS::Held });
            g.ticket.remove(&t);
        } else if roll < 33 && tickets.iter().any(|x| x.2) && tickets.len() <= 1 {
            let cand: Vec<(usize, usize, bool)> = tickets.iter().copied().filter(|x| x.2).collect();
            let (t, p, _) = cand[rng.to(cand.len())];
            out.push(Node::HandOver { ticket: t, place: p });
            g.set(p, LS::Moving);
            g.ticket.remove(&t);
            g.held.insert(p);
        } else if roll < 38 && !g.held.is_empty() {
            let cand: Vec<usize> = g.held.iter().copied().filter(|p| g.st(*p) == LS::Moving).collect();
            if !cand.is_empty() {
                let p = cand[rng.to(cand.len())];
                if rng.to(2) == 0 {
                    let h = handler_for(rng, g, p, None);
                    out.push(Node::MovingWait { place: p, handler: h });
                    g.set(p, LS::Gone);
                    g.held.remove(&p);
                } else if rng.to(3) == 0 && g.ticket.len() < 30 {
                    let t = g.ticket();
                    out.push(Node::DispatchMoving { place: p, ticket: t });
                    g.set(p, LS::TicketV);
                    g.ticket.insert(t, (p, true));
                    g.held.remove(&p);
                } else {
                    out.push(Node::MovingFree { place: p });
                    g.set(p, LS::Gone);
                    g.held.remove(&p);
                }
            }
        } else if roll < 46 && !held.is_empty() {
            let p = held[rng.to(held.len())];
            let h = if g.st(4) == LS::Held && rng.to(4) == 0 {
                // A taken element whose wait fails without leaving, then a
                // take of a named element in the same handler.
                let u1 = g.next_local;
                g.next_local += 1;
                let u2 = g.next_local;
                g.next_local += 1;
                let t = g.ticket();
                vec![
                    Node::TakeBlock { place: 4, local: u1, body: vec![
                        Node::DispatchB { place: u1, ticket: t },
                        Node::Wait { ticket: t, place: u1, handler: vec![], by_value: false },
                        Node::Free { place: u1 },
                    ]},
                    Node::TakeBlock { place: 5, local: u2, body: vec![Node::Free { place: u2 }] },
                    Node::Fail,
                ]
            } else {
                handler_for(rng, g, p, None)
            };
            out.push(Node::RunB { place: p, handler: h });
        } else if roll < 54 && !held.is_empty() {
            let p = held[rng.to(held.len())];
            let kind = rng.to(3) as u8;
            if kind == 2 && p < 2 {
                let h = handler_for(rng, g, p, None);
                out.push(Node::CallHelper { kind, place: p, handler: h });
                g.set(p, LS::Gone);
            } else if kind == 2 {
                let h = handler_for(rng, g, p, None);
                out.push(Node::CallHelper { kind: 0, place: p, handler: h });
            } else {
                let h = handler_for(rng, g, p, None);
                out.push(Node::CallHelper { kind, place: p, handler: h });
            }
        } else if roll < 60 && !held.is_empty() {
            let p = held[rng.to(held.len())];
            out.push(Node::Use { place: p });
        } else if roll < 65 && !owned_held.is_empty() {
            let p = owned_held[rng.to(owned_held.len())];
            out.push(Node::TakeBack { place: p });
            g.set(p, LS::Gone);
        } else if roll < 70 && !owned_held.is_empty() {
            let p = owned_held[rng.to(owned_held.len())];
            out.push(Node::Free { place: p });
            g.set(p, LS::Gone);
        } else if roll < 76 && root {
            // move a loan into the array or replace an element
            let srcs: Vec<usize> = [0usize, 1].into_iter().filter(|p| g.st(*p) == LS::Held).collect();
            let dsts: Vec<usize> = [5usize, 6, 7, 8].into_iter().filter(|p| g.st(*p) == LS::Gone).collect();
            if !srcs.is_empty() && !dsts.is_empty() && rng.to(2) == 0 {
                let src = srcs[rng.to(srcs.len())];
                let dst = dsts[rng.to(dsts.len())];
                out.push(Node::MoveToArr { src, dst });
                g.set(src, LS::Gone);
                g.set(dst, LS::Held);
            } else if !srcs.is_empty() {
                let src = srcs[rng.to(srcs.len())];
                let dst = 5 + rng.to(4);
                let rid = g.next_local;
                g.next_local += 1;
                out.push(Node::Replace { dst, src, id: rid });
                g.set(src, LS::Gone);
                g.set(dst, LS::Held);
            }
        } else if roll < 88 && root && (g.st(4) == LS::Held || g.st(5) == LS::Held || g.st(6) == LS::Held || g.st(7) == LS::Held || g.st(8) == LS::Held || g.st(4) == LS::Quarantine) {
            let cands: Vec<usize> = [4usize, 5, 6, 7, 8].into_iter().filter(|p| g.st(*p) != LS::Gone).collect();
            let place = cands[rng.to(cands.len())];
            let local = g.next_local;
            g.next_local += 1;
            let mut body: Vec<Node> = vec![];
            let lp = local;
            let fallthrough = rng.to(2) == 0;
            match rng.to(3) {
                0 => {
                    let t = g.ticket();
                    body.push(Node::DispatchB { place: lp, ticket: t });
                    if fallthrough {
                        body.push(Node::Wait { ticket: t, place: lp, handler: vec![], by_value: false });
                    } else {
                        let h = handler_for_local(rng, g, lp, place);
                        body.push(Node::Wait { ticket: t, place: lp, handler: h, by_value: false });
                    }
                    body.push(Node::Free { place: lp });
                }
                1 => body.push(Node::Free { place: lp }),
                _ => body.push(Node::Use { place: lp }),
            }
            if !body.iter().any(|n| matches!(n, Node::Free { place } if *place == lp)) {
                body.push(Node::Free { place: lp });
            }
            out.push(Node::TakeBlock { place, local: lp, body });
            if fallthrough {
                g.set(4, LS::Quarantine);
            } else {
                g.set(place, LS::Gone);
            }
        } else if roll < 90 && root {
            let mut ga = g.clone();
            let then = gen_atomic(rng, &mut ga, 2);
            let mut gb = g.clone();
            let els = gen_atomic(rng, &mut gb, 2);
            out.push(Node::If { then, els });
        } else if root && !held.is_empty() && rng.to(3) == 0 {
            // A run that fails to `continue`: the next pass, and the way
            // out of the loop, meet the loan in quarantine.
            let p = held[rng.to(held.len())];
            if depth == 0 && rng.to(2) == 0 {
                let inner = Node::Loop {
                    label: None,
                    body: vec![
                        Node::RunB { place: p, handler: vec![Node::Jump { word: "break".into(), label: Some("outer".into()) }] },
                        Node::Use { place: p },
                    ],
                };
                out.push(Node::Loop { label: Some("outer".into()), body: vec![inner, Node::Use { place: p }] });
            } else {
                out.push(Node::Loop {
                    label: None,
                    body: vec![
                        Node::RunB { place: p, handler: vec![Node::Jump { word: "continue".into(), label: None }] },
                        Node::Use { place: p },
                    ],
                });
            }
        } else if root {
            let label = if depth == 0 && rng.to(3) == 0 { Some("outer".to_string()) } else { None };
            let mut ga = g.clone();
            let mut body = gen_atomic(rng, &mut ga, 2);
            if depth < 2 && rng.to(3) == 0 {
                let mut inner = ga.clone();
                let ib = gen_atomic(rng, &mut inner, 1);
                body.push(Node::Loop { label: None, body: ib });
            }
            if rng.to(3) == 0 {
                body.push(Node::Jump { word: "continue".into(), label: label.clone() });
            } else if rng.to(4) == 0 {
                body.push(Node::Jump { word: "break".into(), label: label.clone() });
            }
            out.push(Node::Loop { label, body });
        } else if !held.is_empty() {
            let p = held[rng.to(held.len())];
            out.push(Node::Use { place: p });
        }
    }
    out
}

fn handler_for_local(rng: &mut Rng, g: &Gen, local: usize, arr_place: usize) -> Vec<Node> {
    let mut loan = g.loan.clone();
    loan.insert(local, LS::Quarantine);
    if arr_place == 4 {
        for q in [5usize, 6, 7, 8] {
            loan.insert(q, LS::Quarantine);
        }
    } else {
        loan.insert(arr_place, LS::Quarantine);
    }
    let tickets: Vec<(usize, usize, bool)> = g.tickets().into_iter().collect();
    let moved: BTreeSet<usize> = g.loan.iter().filter(|(_, v)| **v == LS::TicketV).map(|(p, _)| *p).collect();
    let mut nt = g.next_t;
    let mut nl = g.next_local;
    gen_handler(rng, &loan, &g.held, &tickets, &moved, &mut nt, &mut nl)
}

fn gen_cleanup(rng: &mut Rng, g: &mut Gen) -> Vec<Node> {
    let mut out: Vec<Node> = vec![];
    for (t, p, bv) in g.tickets() {
        let h = handler_for(rng, g, p, Some(t));
        out.push(Node::Wait { ticket: t, place: p, handler: h, by_value: bv });
        g.set(p, if bv { LS::Gone } else { LS::Held });
        g.ticket.remove(&t);
    }
    for p in g.held.clone() {
        if g.st(p) == LS::Moving {
            out.push(Node::MovingFree { place: p });
            g.set(p, LS::Gone);
            g.held.remove(&p);
        }
    }
    for p in [0usize, 1, 5, 6, 7, 8] {
        if g.st(p) == LS::Held {
            match p {
                5 | 6 | 7 | 8 => {
                    let local = g.next_local;
                    g.next_local += 1;
                    out.push(Node::TakeBlock { place: p, local, body: vec![Node::Free { place: local }] });
                    g.set(p, LS::Gone);
                }
                _ => {
                    out.push(Node::Free { place: p });
                    g.set(p, LS::Gone);
                }
            }
        }
    }
    out
}

pub(crate) fn gen_program(seed: u64) -> Prog {
    let mut rng = Rng(seed);
    let mut g = Gen::new();
    let budget = 3 + rng.to(3);
    let mut nodes: Vec<Node> = vec![Node::DeferElseFree { place: 0 }, Node::DeferElseFree { place: 1 }];
    if rng.to(2) == 0 {
        nodes.push(Node::MoveToArr { src: 0, dst: 5 });
        g.set(0, LS::Gone);
        g.set(5, LS::Held);
    }
    if rng.to(2) == 0 {
        nodes.push(Node::MoveToArr { src: 1, dst: 6 });
        g.set(1, LS::Gone);
        g.set(6, LS::Held);
    }
    nodes.extend(gen_seq(&mut rng, &mut g, budget, true, 0));
    nodes.extend(gen_cleanup(&mut rng, &mut g));
    Prog { nodes }
}

// ---------------- rendering ----------------

fn render(nodes: &[Node], out: &mut Vec<String>, ind: usize) {
    let pad = "    ".repeat(ind);
    for n in nodes {
        match n {
            Node::DispatchB { place, ticket } => {
                if *place == 2 || *place == 3 {
                    out.push(format!("{pad}let t{ticket} = double.dispatch(q, xs: &mut {}) else {{ fail Failed(); }}", expr(*place)));
                } else {
                    out.push(format!("{pad}let t{ticket} = double.dispatch(q, xs: &mut {}) else {{ {}.free(); fail Failed(); }}", expr(*place), expr(*place)));
                }
            }
            Node::DispatchV { place, ticket } => {
                out.push(format!("{pad}let t{ticket} = double.dispatch(q, xs: {}) else {{ {}.free(); fail Failed(); }}", expr(*place), expr(*place)));
            }
            Node::DispatchMoving { place, ticket } => {
                out.push(format!("{pad}let t{ticket} = double.dispatch(q, xs: held{place}.xs) else {{ held{place}.xs.free(); fail Failed(); }}"));
            }
            Node::Wait { ticket, handler, by_value, .. } => {
                if *by_value {
                    out.push(format!("{pad}let done{ticket} = t{ticket}.wait(until: time.seconds(1).from_now()) else {{"));
                    render(handler, out, ind + 1);
                    out.push(format!("{pad}}}"));
                    out.push(format!("{pad}done{ticket}.xs.free();"));
                } else {
                    out.push(format!("{pad}let _ = t{ticket}.wait(until: time.seconds(1).from_now()) else {{"));
                    render(handler, out, ind + 1);
                    out.push(format!("{pad}}}"));
                }
            }
            Node::Use { place } => {
                out.push(format!("{pad}acc += {}.len as u64;", expr(*place)));
            }
            Node::TakeBack { place } => {
                out.push(format!("{pad}let back{place} = {}.take_back() else fail Failed();", expr(*place)));
                out.push(format!("{pad}back{place}.free();"));
            }
            Node::Free { place } => {
                out.push(format!("{pad}{}.free();", expr(*place)));
            }
            Node::HandOver { ticket, place } => {
                out.push(format!("{pad}let held{place} = t{ticket}.hand_over();"));
            }
            Node::MovingWait { place, handler } => {
                out.push(format!("{pad}let mback{place} = held{place}.xs.wait(until: time.seconds(1).from_now()) else {{"));
                render(handler, out, ind + 1);
                out.push(format!("{pad}}}"));
                out.push(format!("{pad}mback{place}.free();"));
            }
            Node::MovingFree { place } => {
                out.push(format!("{pad}held{place}.xs.free();"));
            }
            Node::RunB { place, handler } => {
                out.push(format!("{pad}double.run(q, xs: &mut {}, until: time.seconds(1).from_now()) else {{", expr(*place)));
                render(handler, out, ind + 1);
                out.push(format!("{pad}}}"));
            }
            Node::CallHelper { kind, place, handler } => {
                let call = match kind {
                    0 => format!("help_run(q, &mut {})", expr(*place)),
                    1 => format!("help_nomem(&mut {})", expr(*place)),
                    _ => format!("help_tb({})", expr(*place)),
                };
                out.push(format!("{pad}{call} else {{"));
                render(handler, out, ind + 1);
                out.push(format!("{pad}}}"));
            }
            Node::DeferElseFree { place } => {
                out.push(format!("{pad}defer else {}.free();", expr(*place)));
            }
            Node::DeferElseWait { ticket, by_value, .. } => {
                if *by_value {
                    out.push(format!("{pad}defer else {{ let done{ticket} = t{ticket}.wait(until: time.seconds(1).from_now()) else {{ }} done{ticket}.xs.free(); }}"));
                } else {
                    out.push(format!("{pad}defer else {{ let _ = t{ticket}.wait(until: time.seconds(1).from_now()) else {{ }} }}"));
                }
            }
            Node::MoveToArr { src, dst } => {
                out.push(format!("{pad}{} = .some({});", expr(*dst), expr(*src)));
            }
            Node::Replace { dst, src, id } => {
                out.push(format!("{pad}let old{id} = {}.replace(.some({}));", expr(*dst), expr(*src)));
                out.push(format!("{pad}if let .some(spent{id}) = old{id} {{ spent{id}.free(); }}"));
            }
            Node::TakeBlock { place, local, body } => {
                out.push(format!("{pad}if let .some(mut x{local}) = {}.take() {{", expr(*place)));
                render(body, out, ind + 1);
                out.push(format!("{pad}}}"));
            }
            Node::If { then, els } => {
                out.push(format!("{pad}if c {{"));
                render(then, out, ind + 1);
                out.push(format!("{pad}}} else {{"));
                render(els, out, ind + 1);
                out.push(format!("{pad}}}"));
            }
            Node::Loop { label, body } => {
                let head = match label {
                    Some(l) => format!("{pad}{l}: for _ in 0 ..< 2 {{"),
                    None => format!("{pad}for _ in 0 ..< 2 {{"),
                };
                out.push(head);
                render(body, out, ind + 1);
                out.push(format!("{pad}}}"));
            }
            Node::Jump { word, label } => {
                match label {
                    Some(l) => out.push(format!("{pad}{word} {l};")),
                    None => out.push(format!("{pad}{word};")),
                }
            }
            Node::Fail => {
                out.push(format!("{pad}fail Failed();"));
            }
        }
    }
}

pub(crate) fn render_fn(p: &Prog, idx: usize) -> String {
    let mut out = vec![
        format!("fn probe_{idx}(q: &mut accelerator.queue[board.gpu], mut l0: words, mut l1: words, two: &mut Two, i: u32 in 0 ..< 4, c: bool) -> u64 else Failed uses machine, wait event, allocate {{"),
        "    let mut acc: u64 = 0;".into(),
    ];
    render(&p.nodes, &mut out, 1);
    out.push("    return acc;".into());
    out.push("}".into());
    out.push(String::new());
    out.join("\n")
}

// ---------------- the interpreter ----------------

#[derive(Clone)]
struct State {
    loan: BTreeMap<usize, LS>,
    ticket: BTreeMap<usize, usize>,
    held: BTreeSet<usize>,
    defers: Vec<(usize, bool)>,
    defer_waits: Vec<(usize, usize, bool)>,
    from_abstract: BTreeSet<usize>,
}

impl State {
    fn new() -> State {
        let mut loan = BTreeMap::new();
        for p in [0usize, 1, 2, 3] {
            loan.insert(p, LS::Held);
        }
        for p in [4usize, 5, 6, 7, 8] {
            loan.insert(p, LS::Gone);
        }
        State { loan, ticket: BTreeMap::new(), held: BTreeSet::new(), defers: vec![], defer_waits: vec![], from_abstract: BTreeSet::new() }
    }
    fn st(&self, p: usize) -> LS {
        self.loan.get(&p).copied().unwrap_or(LS::Gone)
    }
    fn set(&mut self, p: usize, s: LS) {
        self.loan.insert(p, s);
        if (5..=8).contains(&p) {
            let any_q = [5usize, 6, 7, 8].iter().any(|q| self.st(*q) == LS::Quarantine);
            let any_h = [5usize, 6, 7, 8].iter().any(|q| self.st(*q) == LS::Held);
            self.loan.insert(4, if any_q { LS::Quarantine } else if any_h { LS::Held } else { LS::Gone });
        }
        if p == 4 && s == LS::Quarantine {
            for q in [5usize, 6, 7, 8] {
                self.loan.insert(q, LS::Quarantine);
            }
        }
    }
    fn key(&self) -> String {
        let mut s = String::new();
        for (p, v) in &self.loan {
            s.push_str(&format!("{p}:{:?};", v));
        }
        for (t, p) in &self.ticket {
            s.push_str(&format!("t{t}={p};"));
        }
        for h in &self.held {
            s.push_str(&format!("h{h};"));
        }
        for d in &self.defers {
            s.push_str(&format!("d{};", d.0));
        }
        for (t, p, b) in &self.defer_waits {
            s.push_str(&format!("w{t}={p}{};", *b as u8));
        }
        s
    }
}

fn dedup(states: &mut Vec<State>) {
    let mut seen: Vec<String> = vec![];
    states.retain(|s| {
        let k = s.key();
        if seen.contains(&k) { false } else { seen.push(k); true }
    });
    states.truncate(96);
}

fn bad(findings: &mut Vec<String>, msg: String) {
    if findings.len() < 8 {
        findings.push(msg);
    }
}

fn apply_defer_waits(st: &mut State) {
    for (t, p, bv) in st.defer_waits.clone().iter().rev() {
        if st.ticket.remove(t).is_some() {
            st.set(*p, if *bv { LS::Gone } else { LS::Held });
        }
    }
}

fn apply_defers(st: &mut State, failing: bool, findings: &mut Vec<String>) {
    if failing {
        apply_defer_waits(st);
    }
    let start = st.loan.clone();
    for (l, on_error) in st.defers.clone().iter().rev() {
        if *on_error && !failing {
            continue;
        }
        let (l, on_error) = (*l, *on_error);
        match st.st(l) {
            LS::Held | LS::Quarantine => {
                st.set(l, LS::Gone);
            }
            LS::TicketV | LS::Moving => {
                if !on_error {
                    bad(findings, format!("plain defer frees place {l} lent away"));
                }
            }
            LS::TicketB => {
                bad(findings, format!("defer frees place {l} lent to a ticket"));
            }
            LS::Gone => {
                let was = start.get(&l).copied().unwrap_or(LS::Gone);
                if !on_error || was == LS::Held || was == LS::Quarantine {
                    bad(findings, format!("defer ends place {l} twice"));
                }
            }
        }
    }
}

type Frames = Vec<(Option<String>, Vec<(State, bool)>)>;

fn exec(nodes: &[Node], states: &mut Vec<State>, fails: &mut Vec<State>, findings: &mut Vec<String>, frames: &mut Frames) {
    for n in nodes {
        if states.is_empty() {
            return;
        }
        match n {
            Node::Fail => {
                for st in states.iter_mut() {
                    apply_defers(st, true, findings);
                }
                fails.extend(states.iter().cloned());
                states.clear();
                return;
            }
            Node::Jump { word, label } => {
                let is_break = word == "break";
                let at = match label {
                    Some(want) => frames.iter().rposition(|(l, _)| l.as_ref() == Some(want)),
                    None => frames.len().checked_sub(1),
                };
                if let Some(at) = at {
                    let taken: Vec<State> = states.drain(..).collect();
                    for st in taken {
                        frames[at].1.push((st, is_break));
                    }
                }
                return;
            }
            Node::DeferElseFree { place } => {
                for st in states.iter_mut() {
                    st.defers.push((*place, true));
                }
            }
            Node::DeferElseWait { ticket, place, by_value } => {
                for st in states.iter_mut() {
                    st.defer_waits.push((*ticket, *place, *by_value));
                }
            }
            Node::DispatchB { place, ticket } => {
                let mut next: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("dispatch place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, LS::TicketB);
                    ok.ticket.insert(*ticket, *place);
                    next.push(ok);
                    let mut fail = st.clone();
                    if fail.st(*place) == LS::Held {
                        fail.set(*place, LS::Gone);
                    }
                    apply_defers(&mut fail, true, findings);
                    fails.push(fail);
                }
                *states = next;
            }
            Node::DispatchV { place, ticket } => {
                let mut next: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("dispatch place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, LS::TicketV);
                    ok.ticket.insert(*ticket, *place);
                    next.push(ok);
                    let mut fail = st.clone();
                    if fail.st(*place) == LS::Held {
                        fail.set(*place, LS::Gone);
                    }
                    apply_defers(&mut fail, true, findings);
                    fails.push(fail);
                }
                *states = next;
            }
            Node::DispatchMoving { place, ticket } => {
                let mut next: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Moving {
                        bad(findings, format!("dispatch moving place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, LS::TicketV);
                    ok.ticket.insert(*ticket, *place);
                    ok.held.remove(place);
                    next.push(ok);
                    let mut fail = st.clone();
                    if fail.st(*place) == LS::Moving {
                        fail.set(*place, LS::Gone);
                        fail.held.remove(place);
                    }
                    apply_defers(&mut fail, true, findings);
                    fails.push(fail);
                }
                *states = next;
            }
            Node::Wait { ticket, place, handler, by_value } => {
                let mut next: Vec<State> = vec![];
                let mut hstates: Vec<State> = vec![];
                for st in states.iter() {
                    if !st.ticket.contains_key(ticket) {
                        bad(findings, format!("wait on absent ticket t{ticket}"));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, if *by_value { LS::Gone } else { LS::Held });
                    ok.ticket.remove(ticket);
                    next.push(ok);
                    let mut fail = st.clone();
                    fail.set(*place, LS::Quarantine);
                    if *place == 4 || (*place >= 7 && fail.from_abstract.contains(place)) {
                        fail.set(4, LS::Quarantine);
                    }
                    fail.ticket.remove(ticket);
                    hstates.push(fail);
                }
                exec(handler, &mut hstates, fails, findings, frames);
                next.extend(hstates);
                *states = next;
            }
            Node::Use { place } => {
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("use place {place} while {:?}", st.st(*place)));
                    }
                }
            }
            Node::TakeBack { place } => {
                let mut next: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("take_back place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, LS::Gone);
                    next.push(ok);
                    let mut fail = st.clone();
                    fail.set(*place, LS::Quarantine);
                    apply_defers(&mut fail, true, findings);
                    fails.push(fail);
                }
                *states = next;
            }
            Node::Free { place } => {
                for st in states.iter_mut() {
                    match st.st(*place) {
                        LS::Held | LS::Quarantine => st.set(*place, LS::Gone),
                        s => bad(findings, format!("free place {place} while {s:?}")),
                    }
                }
            }
            Node::HandOver { ticket, place } => {
                for st in states.iter_mut() {
                    if !st.ticket.contains_key(ticket) || st.st(*place) != LS::TicketV {
                        bad(findings, format!("hand_over of place {place} not lent by value"));
                    }
                    st.set(*place, LS::Moving);
                    st.ticket.remove(ticket);
                    st.held.insert(*place);
                }
            }
            Node::MovingWait { place, handler } => {
                let mut next: Vec<State> = vec![];
                let mut hstates: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Moving {
                        bad(findings, format!("moving wait place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    ok.set(*place, LS::Gone);
                    ok.held.remove(place);
                    next.push(ok);
                    let mut fail = st.clone();
                    fail.set(*place, LS::Quarantine);
                    fail.held.remove(place);
                    hstates.push(fail);
                }
                exec(handler, &mut hstates, fails, findings, frames);
                next.extend(hstates);
                *states = next;
            }
            Node::MovingFree { place } => {
                for st in states.iter_mut() {
                    if st.st(*place) != LS::Moving {
                        bad(findings, format!("moving free place {place} while {:?}", st.st(*place)));
                    }
                    st.set(*place, LS::Gone);
                    st.held.remove(place);
                }
            }
            Node::RunB { place, handler } => {
                let mut hstates: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("run place {place} while {:?}", st.st(*place)));
                    }
                    let mut fail = st.clone();
                    fail.set(*place, LS::Quarantine);
                    if *place == 4 || (*place >= 7 && fail.from_abstract.contains(place)) {
                        fail.set(4, LS::Quarantine);
                    }
                    hstates.push(fail);
                }
                exec(handler, &mut hstates, fails, findings, frames);
                states.extend(hstates);
            }
            Node::CallHelper { kind, place, handler } => {
                let mut next: Vec<State> = vec![];
                let mut hstates: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) != LS::Held {
                        bad(findings, format!("helper place {place} while {:?}", st.st(*place)));
                    }
                    let mut ok = st.clone();
                    if *kind == 2 {
                        ok.set(*place, LS::Gone);
                    }
                    next.push(ok);
                    let mut fail = st.clone();
                    if *kind != 1 {
                        fail.set(*place, LS::Quarantine);
                    }
                    hstates.push(fail);
                }
                exec(handler, &mut hstates, fails, findings, frames);
                next.extend(hstates);
                *states = next;
            }
            Node::MoveToArr { src, dst } => {
                for st in states.iter_mut() {
                    if st.st(*src) != LS::Held {
                        bad(findings, format!("move place {src} while {:?}", st.st(*src)));
                    }
                    if st.st(*dst) != LS::Gone {
                        bad(findings, format!("move into occupied place {dst}"));
                    }
                    st.set(*src, LS::Gone);
                    st.set(*dst, LS::Held);
                }
            }
            Node::Replace { dst, src, .. } => {
                for st in states.iter_mut() {
                    match st.st(*dst) {
                        LS::Held | LS::Gone => {}
                        s => bad(findings, format!("replace place {dst} while {s:?}")),
                    }
                    if st.st(*src) != LS::Held {
                        bad(findings, format!("replace from place {src} while {:?}", st.st(*src)));
                    }
                    st.set(*src, LS::Gone);
                    st.set(*dst, LS::Held);
                }
            }
            Node::TakeBlock { place, local, body } => {
                let mut present: Vec<State> = vec![];
                let mut absent: Vec<State> = vec![];
                for st in states.iter() {
                    if st.st(*place) == LS::Quarantine {
                        bad(findings, format!("take place {place} while quarantined"));
                    }
                    if st.st(*place) == LS::Gone {
                        absent.push(st.clone());
                    } else {
                        let mut p = st.clone();
                        if *place == 4 {
                            p.from_abstract.insert(*local);
                        }
                        p.loan.insert(*local, p.st(*place));
                        p.set(*place, LS::Gone);
                        present.push(p);
                    }
                }
                exec(body, &mut present, fails, findings, frames);
                if *place == 4 {
                    for st in present.iter_mut() {
                        if st.st(*local) == LS::Quarantine {
                            st.set(4, LS::Quarantine);
                        }
                    }
                }
                *states = absent;
                states.extend(present);
            }
            Node::If { then, els } => {
                let mut a = states.clone();
                let mut b = states.clone();
                exec(then, &mut a, fails, findings, frames);
                exec(els, &mut b, fails, findings, frames);
                *states = a;
                states.extend(b);
            }
            Node::Loop { label, body } => {
                for _ in 0..2 {
                    frames.push((label.clone(), vec![]));
                    exec(body, states, fails, findings, frames);
                    let (_, jumps) = frames.pop().unwrap();
                    let mut conts: Vec<State> = vec![];
                    for (s, is_break) in jumps {
                        if is_break {
                            states.push(s);
                        } else {
                            conts.push(s);
                        }
                    }
                    if conts.is_empty() {
                        break;
                    }
                    states.extend(conts);
                }
            }
        }
        dedup(states);
    }
}

fn replay(p: &Prog) -> Vec<String> {
    let mut findings: Vec<String> = vec![];
    let mut states = vec![State::new()];
    let mut fails: Vec<State> = vec![];
    let mut frames: Frames = vec![];
    exec(&p.nodes, &mut states, &mut fails, &mut findings, &mut frames);
    for st in &mut states {
        apply_defers(st, false, &mut findings);
    }
    // A loan still outstanding when the program ends was never waited for,
    // taken back or freed: the memory it lent is never given back.
    for st in &states {
        for (place, s) in &st.loan {
            if matches!(s, LS::TicketB | LS::TicketV | LS::Moving | LS::Quarantine) {
                bad(&mut findings, format!("loan {place} still {s:?} at the end"));
            }
        }
    }
    findings
}

// ---------------- checking, in batches ----------------

pub(crate) fn accepted(d: &Doc, reader: &Arc<Reader>, progs: &[Prog]) -> (Vec<bool>, Vec<Option<String>>) {
    let mut text = PREAMBLE.to_string();
    let mut ranges = vec![];
    for (i, p) in progs.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&render_fn(p, i));
        ranges.push((start, text.matches('\n').count()));
    }
    let files = vec![("loanfuzz.gab".to_string(), text)];
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if file == "loanfuzz.gab" {
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    bad[i] = true;
                    if why[i].is_none() {
                        why[i] = Some(format!("{name}: {}", text));
                    }
                }
            }
        }
    };
    for r in s.refusals() {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    let rep = bor::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    (bad.iter().map(|b| !b).collect(), why)
}

fn shrink(d: &Doc, reader: &Arc<Reader>, p: &Prog) -> Prog {
    let mut cur = p.clone();
    loop {
        let mut cands: Vec<Prog> = vec![];
        for i in 0..cur.nodes.len() {
            let mut nodes = cur.nodes.clone();
            nodes.remove(i);
            let c = Prog { nodes };
            if !replay(&c).is_empty() {
                cands.push(c);
            }
        }
        if cands.is_empty() {
            return cur;
        }
        let (ok, _) = accepted(d, reader, &cands);
        match ok.iter().position(|x| *x) {
            Some(i) => cur = cands[i].clone(),
            None => return cur,
        }
    }
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let progs: Vec<Prog> = (0..count)
        .map(|i| gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
        .collect();
    let condemned: Vec<Vec<String>> = progs.iter().map(|p| replay(p)).collect();
    let jobs: Vec<Vec<Prog>> = progs.chunks(250).map(|c| c.to_vec()).collect();
    let verdicts = work::each_of(8, jobs, |job| accepted(d, reader, &job));
    let (ok, why): (Vec<bool>, Vec<Option<String>>) = (
        verdicts.iter().flat_map(|v| v.0.iter().copied()).collect(),
        verdicts.into_iter().flat_map(|v| v.1).collect(),
    );
    let accepted_n = ok.iter().filter(|x| **x).count();
    let findings: Vec<usize> = (0..count).filter(|i| ok[*i] && !condemned[*i].is_empty()).collect();
    let condemned_n = condemned.iter().filter(|c| !c.is_empty()).count();
    println!(
        "loan-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), interpreter condemns {condemned_n}, {} findings",
        100.0 * accepted_n as f64 / count.max(1) as f64,
        findings.len()
    );
    if let Ok(n) = std::env::var("LOANFUZZ_SHOW") {
        let n: usize = n.parse().unwrap_or(0);
        for (i, w) in why.iter().enumerate().filter(|(_, w)| w.is_some()).take(n) {
            println!("--- refused program {i}: {}", w.as_ref().unwrap());
            print!("{}", render_fn(&progs[i], i));
        }
    }
    for &i in findings.iter().take(8) {
        let small = shrink(d, reader, &progs[i]);
        println!("--- finding in program {i}: {}", condemned[i][0]);
        print!("{}", render_fn(&small, i));
    }
    findings.is_empty()
}
