//! Where each node is computed: the skeleton of the graph, its dominators and loops, and a list of nodes for each block.
use crate::gir::*;

pub struct Cfg { pub rpo: Vec<B>, pub pos: Vec<usize>, pub pred: Vec<Vec<B>>, pub succ: Vec<Vec<B>>, pub idom: Vec<B>, pub depth: Vec<u32>, /** Next block that every way passes; none at the end. */ pub join: Vec<Option<B>>, /** The innermost loop: its head. */ pub head: Vec<Option<B>>, /** The loop around a loop, by its head. */ pub outer: Vec<Option<B>>, pub ldepth: Vec<u32> }

pub fn cfg(g: &Gir) -> Cfg {
    let n = g.b.len();
    let rpo = crate::tidy::order(g);
    let mut pos = vec![usize::MAX; n];
    for (k, b) in rpo.iter().enumerate() { pos[*b] = k; }
    let (mut pred, mut succ) = (vec![vec![]; n], vec![vec![]; n]);
    for &b in &rpo { for e in g.b[b].t.edges() { pred[e.to].push(b); succ[b].push(e.to); } }
    let mut idom = vec![usize::MAX; n];
    idom[0] = 0;
    let meet = |d: &[B], pos: &[usize], mut a: B, mut b: B| { while a != b { while pos[a] > pos[b] { a = d[a]; } while pos[b] > pos[a] { b = d[b]; } } a };
    loop {
        let mut more = false;
        for &b in &rpo[1..] { let mut d = usize::MAX; for &p in &pred[b] { if idom[p] != usize::MAX { d = if d == usize::MAX { p } else { meet(&idom, &pos, d, p) }; } } if idom[b] != d { idom[b] = d; more = true; } }
        if !more { break; }
    }
    let mut depth = vec![0; n];
    for &b in &rpo[1..] { depth[b] = depth[idom[b]] + 1; }
    // The same from behind, with one end after all ends; a loop without an exit has none.
    let end = n;
    let mut pd = vec![usize::MAX; n + 1];
    pd[end] = end;
    let back: Vec<B> = { let mut seen = vec![false; n]; let mut out = vec![]; fn go(b: B, pred: &[Vec<B>], seen: &mut [bool], out: &mut Vec<B>) { if std::mem::replace(&mut seen[b], true) { return; } for &p in &pred[b] { go(p, pred, seen, out); } out.push(b); } for &b in &rpo { if succ[b].is_empty() { go(b, &pred, &mut seen, &mut out); } } out.reverse(); out };
    let mut bp = vec![usize::MAX; n + 1];
    bp[end] = 0;
    for (k, b) in back.iter().enumerate() { bp[*b] = k + 1; }
    loop {
        let mut more = false;
        for &b in &back { let mut d = usize::MAX; let ends = succ[b].is_empty().then_some(end); for p in succ[b].iter().copied().chain(ends) { if pd[p] != usize::MAX { d = if d == usize::MAX { p } else { meet(&pd, &bp, d, p) }; } } if pd[b] != d { pd[b] = d; more = true; } }
        if !more { break; }
    }
    let join = (0..n).map(|b| Some(pd[b]).filter(|d| *d < n)).collect();
    // Loops: a head dominates the source of an edge back to it.
    let dom = |a: B, mut b: B| { while depth[b] > depth[a] { b = idom[b]; } a == b };
    let (mut head, mut outer, mut ldepth) = (vec![None; n], vec![None; n], vec![0; n]);
    for &h in rpo.iter().rev() {
        let mut st: Vec<B> = pred[h].iter().copied().filter(|p| dom(h, *p)).collect();
        if st.is_empty() { continue; }
        let mut body = vec![false; n];
        body[h] = true;
        while let Some(b) = st.pop() { if !std::mem::replace(&mut body[b], true) { st.extend(&pred[b]); } }
        for b in 0..n { if body[b] { ldepth[b] += 1; match head[b] { None => head[b] = Some(h), Some(mut i) => { while let Some(o) = outer[i] { if o == h { break; } i = o; } if i != h && outer[i].is_none() { outer[i] = Some(h); } } } } }
    }
    Cfg { rpo, pos, pred, succ, idom, depth, join, head, outer, ldepth }
}
impl Cfg {
    pub fn dom(&self, a: B, mut b: B) -> bool { while self.depth[b] > self.depth[a] { b = self.idom[b]; } a == b }
    fn lca(&self, mut a: B, mut b: B) -> B { while a != b { while self.depth[a] > self.depth[b] { a = self.idom[a]; } while self.depth[b] > self.depth[a] { b = self.idom[b]; } if a != b { a = self.idom[a]; b = self.idom[b]; } } a }
    /// Whether the loop with head `h` holds `b`.
    pub fn within(&self, h: B, b: B) -> bool { let mut i = self.head[b]; while let Some(x) = i { if x == h { return true; } i = self.outer[x]; } false }
}

/// For each block its nodes in an order in which operands come first. Numbers have no place.
pub fn place(g: &Gir, c: &Cfg) -> Vec<Vec<N>> {
    let n = g.n.len();
    let mut at = vec![usize::MAX; n];
    for &b in &c.rpo { for &p in &g.b[b].p { at[p as usize] = b; } for &i in &g.b[b].i { at[i as usize] = b; } }
    // The nodes that are asked for, users before operands.
    let mut users: Vec<Vec<N>> = vec![vec![]; n];
    let mut ends: Vec<Vec<B>> = vec![vec![]; n];
    let (mut seen, mut post) = (vec![false; n], vec![]);
    fn go(g: &Gir, n: N, seen: &mut [bool], users: &mut [Vec<N>], post: &mut Vec<N>) {
        if std::mem::replace(&mut seen[n as usize], true) { return; }
        for a in g.args_of(n) { users[a as usize].push(n); go(g, a, seen, users, post); }
        post.push(n);
    }
    for &b in &c.rpo {
        for &i in &g.b[b].i { go(g, i, &mut seen, &mut users, &mut post); }
        if let Term::Br(x, ..) = &g.b[b].t { ends[*x as usize].push(b); go(g, *x, &mut seen, &mut users, &mut post); }
        for e in g.b[b].t.edges() { for &a in &e.a { ends[a as usize].push(b); go(g, a, &mut seen, &mut users, &mut post); } }
    }
    let mut early = vec![0; n];
    for &x in &post { let b = &mut 0; for a in g.args_of(x) { let e = if at[a as usize] != usize::MAX { at[a as usize] } else { early[a as usize] }; if c.depth[e] > c.depth[*b] { *b = e; } } early[x as usize] = *b; }
    for &x in post.iter().rev() {
        if at[x as usize] != usize::MAX || matches!(g.op(x), Op::Const(_)) { continue; }
        let mut late = usize::MAX;
        for b in users[x as usize].iter().map(|u| at[*u as usize]).chain(ends[x as usize].iter().copied()) { late = if late == usize::MAX { b } else { c.lca(late, b) }; }
        let (mut b, mut best) = (late, late);
        while b != early[x as usize] { b = c.idom[b]; if c.ldepth[b] < c.ldepth[best] { best = b; } }
        at[x as usize] = best;
    }
    // In a block: each node in front of the first that needs it.
    let mut out = vec![vec![]; g.b.len()];
    let mut done = vec![false; n];
    fn put(g: &Gir, x: N, b: B, at: &[B], done: &mut [bool], out: &mut Vec<N>) {
        if at[x as usize] != b || done[x as usize] || matches!(g.op(x), Op::Param(_) | Op::Const(_)) { return; }
        done[x as usize] = true;
        for a in g.args_of(x) { put(g, a, b, at, done, out); }
        out.push(x);
    }
    let mut own: Vec<Vec<N>> = vec![vec![]; g.b.len()];
    for &x in &post { if at[x as usize] != usize::MAX && !g.op(x).effect() { own[at[x as usize]].push(x); } }
    for &b in &c.rpo {
        for &i in &g.b[b].i { put(g, i, b, &at, &mut done, &mut out[b]); }
        for &x in &own[b] { put(g, x, b, &at, &mut done, &mut out[b]); }
    }
    out
}

/// What differs between the lanes of a subgroup.
pub fn differs(g: &Gir, c: &Cfg) -> Vec<bool> {
    let mut d: Vec<bool> = (0..g.n.len() as N).map(|n| match g.op(n) {
        Op::Sreg(Sr::Tid(_) | Sr::Lane | Sr::LtMask) => true,
        Op::Load { sp: Sp::Private, .. } | Op::ALoad { .. } | Op::Atom { .. } | Op::Cas { .. } | Op::Same => true,
        Op::Load { r, .. } => !g.reg[r as usize].still,
        _ => false,
    }).collect();
    loop {
        let mut more = false;
        let mut left: Vec<B> = vec![];
        for n in 0..g.n.len() as N { if !d[n as usize] && g.op(n) != Op::Ballot && (if g.op(n) == Op::Shuffle { d[g.a(n, 1) as usize] } else { g.args_of(n).any(|a| d[a as usize]) }) { d[n as usize] = true; more = true; } }
        let mut set = |d: &mut Vec<bool>, b: B| for &p in &g.b[b].p { if !d[p as usize] { d[p as usize] = true; more = true; } };
        for &b in &c.rpo {
            let Term::Br(x, ..) = &g.b[b].t else { continue };
            if !d[*x as usize] { continue; }
            // Everything that is joined between the branch and its end, and the heads of the loops that lanes leave here.
            let mut st = c.succ[b].clone();
            let mut seen = vec![false; g.b.len()];
            while let Some(q) = st.pop() { if std::mem::replace(&mut seen[q], true) { continue; } if c.pred[q].len() > 1 { set(&mut d, q); } if Some(q) != c.join[b] { st.extend(&c.succ[q]); } }
            let mut h = c.head[b];
            while let Some(l) = h { if c.join[b].is_none_or(|j| !c.within(l, j)) { set(&mut d, l); left.push(l); } h = c.outer[l]; }
        }
        // What an effect gave in a pass is another value for a lane that left at another pass.
        for &b in &c.rpo { if left.iter().any(|&l| c.within(l, b)) { for &n in &g.b[b].i { if !d[n as usize] { d[n as usize] = true; more = true; } } } }
        for &b in &c.rpo { for e in g.b[b].t.edges() { for (p, a) in g.b[e.to].p.iter().zip(&e.a) { if d[*a as usize] && !d[*p as usize] { d[*p as usize] = true; more = true; } } } }
        if !more { return d; }
    }
}
