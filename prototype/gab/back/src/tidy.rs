//! Building a graph anew: what nobody reaches or asks for is gone, parameters that are always the same value are that
//! value, chains of blocks are one block, and every node goes through `mk` once more.
use crate::gir::*;

pub type Lower = fn(&mut Gir, Op, T, [N; 3]) -> Option<N>;

fn find(s: &[N], mut n: N) -> N { while s[n as usize] != n { n = s[n as usize]; } n }

/// The edges that can be taken.
fn ways(g: &Gir, b: B) -> Vec<&Edge> {
    match &g.b[b].t {
        Term::Br(c, x, y) => match g.c(*c) { Some(0) => vec![y], Some(_) => vec![x], None => vec![x, y] },
        t => t.edges(),
    }
}

pub fn order(g: &Gir) -> Vec<B> {
    let (mut seen, mut out) = (vec![false; g.b.len()], vec![]);
    let mut st = vec![(0, 0)];
    seen[0] = true;
    while let Some((b, k)) = st.pop() {
        let w = ways(g, b);
        // The second way first, so that the first one stands behind its branch.
        if k < w.len() { st.push((b, k + 1)); let t = w[w.len() - 1 - k].to; if !seen[t] { seen[t] = true; st.push((t, 0)); } } else { out.push(b); }
    }
    out.reverse();
    out
}

pub fn tidy(g: &Gir, low: Option<Lower>) -> Gir {
    let rpo = order(g);
    let mut into: Vec<Vec<(B, Vec<N>)>> = vec![vec![]; g.b.len()];
    for &b in &rpo { for e in ways(g, b) { into[e.to].push((b, e.a.clone())); } }
    // Parameters with one value.
    let mut s: Vec<N> = (0..g.n.len() as N).collect();
    loop {
        let mut more = false;
        for &b in &rpo { for (k, &p) in g.b[b].p.iter().enumerate() {
            if s[p as usize] != p { continue; }
            let mut one = NO;
            let mut same = !into[b].is_empty();
            for (_, a) in &into[b] { let v = find(&s, a[k]); if v == p || v == one { continue; } if one == NO { one = v; } else { same = false; } }
            if same && one != NO { s[p as usize] = one; more = true; }
        } }
        if !more { break; }
    }
    // What is asked for.
    let mut live = vec![false; g.n.len()];
    let mut st: Vec<N> = vec![];
    for &b in &rpo { st.extend(g.b[b].i.iter().filter(|i| !g.op(**i).idle())); if let Term::Br(c, x, y) = &g.b[b].t { if g.c(*c).is_none() && (x.to != y.to || x.a != y.a) { st.push(*c); } } }
    while let Some(n) = st.pop() {
        let n = find(&s, n);
        if std::mem::replace(&mut live[n as usize], true) { continue; }
        if let Op::Param(k) = g.op(n) { for (_, a) in &into[g.n[n as usize].a[0] as usize] { st.push(a[k as usize]); } } else { st.extend(g.args_of(n)); }
    }
    let mut o = Gir::new(&g.name);
    (o.obj, o.reg, o.frame, o.args, o.group) = (g.obj.clone(), g.reg.clone(), g.frame, g.args, g.group);
    let mut m = vec![NO; g.n.len()];
    let mut at = vec![usize::MAX; g.b.len()];
    // A block with one way in that is the only way out of its predecessor continues it.
    let joins = |b: B| -> Option<B> { let [(p, _)] = &into[b][..] else { return None }; (*p != b && ways(g, *p).len() == 1).then_some(*p) };
    for &b in &rpo {
        if let Some(p) = joins(b) { at[b] = at[p]; continue; }
        at[b] = o.block();
        for &p in &g.b[b].p { if live[p as usize] && s[p as usize] == p { let q = o.param(at[b], g.ty(p)); o.rng[q as usize] = g.rng[p as usize]; m[p as usize] = q; } }
    }
    fn go(g: &Gir, o: &mut Gir, m: &mut [N], s: &[N], low: Option<Lower>, n: N) -> N {
        let n = find(s, n);
        if m[n as usize] != NO { return m[n as usize]; }
        let nd = g.n[n as usize];
        assert!(!nd.op.effect() && !matches!(nd.op, Op::Param(_)), "{}: {n} {:?} is asked for before it is there", g.name, nd.op);
        let mut a = nd.a;
        for x in a.iter_mut().filter(|x| **x != NO) { *x = go(g, o, m, s, low, *x); }
        let k = a.iter().filter(|x| **x != NO).count();
        let r = match low.and_then(|f| f(o, nd.op, nd.ty, a)) { Some(r) => r, None => o.mk(nd.op, nd.ty, &a[..k]) };
        // The same operation of the same operands has the same range.
        let q = o.n[r as usize];
        if q.op == nd.op && q.a[..k].iter().all(|x| a[..k].contains(x)) { o.tighten(r, g.rng[n as usize]); }
        m[n as usize] = r;
        r
    }
    for &b in &rpo {
        for &i in &g.b[b].i {
            if !live[i as usize] { continue; }
            let nd = g.n[i as usize];
            let a: Vec<N> = nd.a.iter().filter(|x| **x != NO).map(|x| go(g, &mut o, &mut m, &s, low, *x)).collect();
            let r = o.effect(at[b], nd.op, nd.ty, &a);
            o.rng[r as usize] = g.rng[i as usize];
            m[i as usize] = r;
        }
        let mut edge = |o: &mut Gir, e: &Edge| Edge { to: at[e.to], a: g.b[e.to].p.iter().zip(&e.a).filter(|(p, _)| live[**p as usize] && s[**p as usize] == **p).map(|(_, a)| go(g, o, &mut m, &s, low, *a)).collect() };
        let w = ways(g, b);
        let t = match w[..] {
            [] => Term::Ret,
            [e] => { if at[e.to] == at[b] && joins(e.to) == Some(b) { continue; } Term::Jump(edge(&mut o, e)) }
            [x, y, ..] => {
                let (x, y) = (edge(&mut o, x), edge(&mut o, y));
                if x.to == y.to && x.a == y.a { Term::Jump(x) } else {
                    let Term::Br(c, ..) = &g.b[b].t else { unreachable!() };
                    let c = go(g, &mut o, &mut m, &s, low, *c);
                    // `!c` turns the ways round.
                    if o.op(c) == Op::Xor && o.c(o.a(c, 1)) == Some(1) { Term::Br(o.a(c, 0), y, x) } else { Term::Br(c, x, y) }
                }
            }
        };
        o.b[at[b]].t = t;
    }
    o
}

/// Until nothing changes.
pub fn tidy_all(g: Gir) -> Gir {
    let mut g = tidy(&g, None);
    for _ in 0..8 {
        let was = (g.b.len(), g.n.len());
        g = tidy(&arms(g), None);
        if (g.b.len(), g.n.len()) == was { break; }
    }
    g
}

/// How much work hangs on `n` alone.
fn weight(g: &Gir, n: N, uses: &[u32], seen: &mut Vec<N>) -> u32 {
    if matches!(g.op(n), Op::Const(_) | Op::Param(_) | Op::Arg(_) | Op::Sym(_) | Op::Frame(_)) || g.op(n).effect() || uses[n as usize] > 1 || seen.contains(&n) { return 0; }
    seen.push(n);
    let own = match g.op(n) { Op::Div { .. } | Op::Rem { .. } | Op::Fdiv(_) | Op::Fsqrt(_) => 40, Op::Zext | Op::Trunc | Op::Bits | Op::Within(..) => 0, _ => 1 };
    own + g.args_of(n).map(|a| weight(g, a, uses, seen)).sum::<u32>()
}

/// Whether computing `n` where nobody asked for it could trap: a division that has no value for some operands.
fn traps(g: &Gir, n: N, seen: &mut Vec<N>) -> bool {
    if g.total[n as usize] || g.op(n).effect() || seen.contains(&n) { return false; }
    seen.push(n);
    matches!(g.op(n), Op::Div { .. } | Op::Rem { .. }) || g.args_of(n).any(|a| traps(g, a, seen))
}

/// Two ways that only compute become a choice.
fn arms(mut g: Gir) -> Gir {
    let mut uses = vec![0u32; g.n.len()];
    for n in 0..g.n.len() as N { for a in g.args_of(n) { uses[a as usize] += 1; } }
    for b in &g.b { if let Term::Br(c, ..) = &b.t { uses[*c as usize] += 1; } for e in b.t.edges() { for a in &e.a { uses[*a as usize] += 1; } } }
    let mut into = vec![0; g.b.len()];
    for b in order(&g) { for e in ways(&g, b) { into[e.to] += 1; } }
    for b in 0..g.b.len() {
        let Term::Br(c, x, y) = g.b[b].t.clone() else { continue };
        let over = |e: &Edge| -> Edge { if e.a.is_empty() && into[e.to] == 1 && g.b[e.to].i.is_empty() { if let Term::Jump(q) = &g.b[e.to].t { return q.clone(); } } e.clone() };
        let (p, q) = (over(&x), over(&y));
        let (p, q) = if p.to == q.to { (p, q) } else if p.to == y.to { (p, y.clone()) } else if q.to == x.to { (x.clone(), q) } else { continue };
        if p.to == b { continue; }
        let mut seen = vec![];
        let w: u32 = p.a.iter().zip(&q.a).filter(|(a, b)| a != b).map(|(a, b)| 1 + weight(&g, *a, &uses, &mut seen) + weight(&g, *b, &uses, &mut seen)).sum();
        let mut seen = vec![];
        if w > 9 || p.a.iter().zip(&q.a).filter(|(a, b)| a != b).any(|(a, b)| traps(&g, *a, &mut seen) || traps(&g, *b, &mut seen)) { continue; }
        let a = p.a.iter().zip(&q.a).map(|(a, b)| g.sel(c, *a, *b)).collect();
        g.b[b].t = Term::Jump(Edge { to: p.to, a });
        uses.resize(g.n.len(), 2);
    }
    g
}

/// An edge from a block with two ways out to one with several ways in gets a block of its own, where copies can stand.
pub fn split(g: &mut Gir) {
    let mut into = vec![0; g.b.len()];
    for b in &g.b { for e in b.t.edges() { into[e.to] += 1; } }
    for b in 0..g.b.len() {
        if !matches!(g.b[b].t, Term::Br(..)) { continue; }
        for k in 0..2 {
            let e = g.b[b].t.edges()[k].clone();
            if into[e.to] > 1 || !e.a.is_empty() { let n = g.block(); g.b[n].t = Term::Jump(e); *g.b[b].t.edges_mut()[k] = Edge { to: n, a: vec![] }; }
        }
    }
}

#[cfg(test)]
mod test {
    use super::*;
    /// `if p ^ q`: only `p ^ true` is `!p`.
    #[test]
    fn a_branch_on_two_that_differ() {
        let mut g = Gir::new("differ");
        let (b, x, y) = (g.block(), g.block(), g.block());
        let a = g.i64(64);
        let load = |g: &mut Gir| g.effect(b, Op::Load { sp: Sp::Global, r: 0 }, T::B, &[a]);
        let (p, q) = (load(&mut g), load(&mut g));
        for (b, v) in [(x, 1), (y, 2)] { let v = g.i32(v); g.effect(b, Op::Store { sp: Sp::Global, r: 0 }, T::None, &[a, v]); }
        let e = |to| Edge { to, a: vec![] };
        let c = g.mk(Op::Xor, T::B, &[p, q]);
        g.b[b].t = Term::Br(c, e(x), e(y));
        let o = tidy(&g, None);
        let Term::Br(c, ..) = &o.b[0].t else { panic!() };
        assert_eq!(o.op(*c), Op::Xor);
        let c = g.not(p);
        g.b[b].t = Term::Br(c, e(x), e(y));
        let o = tidy(&g, None);
        let Term::Br(c, ..) = &o.b[0].t else { panic!() };
        assert!(matches!(o.op(*c), Op::Load { .. }));
    }
}
