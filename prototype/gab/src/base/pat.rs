//! Patterns inside patterns and matches of several values, as matches of one value whose patterns are flat. The tree
//! repeats an arm that is reached in several ways; the text of the language says that its body stands once.
use super::ast::{made, stmt, Arm, Bind, Body, End, Ep, Match, Pat, Sk, S, K};
use super::name::{name, Name};
use super::tree::Np;
use std::sync::Arc;

#[derive(Clone)]
pub enum Deep {
    Bind(Bind),
    Case(Name, Option<Vec<(Option<Name>, Deep)>>),
    Val(Vec<Np>),
}

#[derive(Clone)]
pub struct Row {
    pub cells: Vec<Deep>,
    pub b: Body,
    pub l: usize,
    /// Its place in the text, to find rows that nothing reaches.
    pub nr: usize,
}

impl Deep {
    fn flat(&self) -> bool {
        match self {
            Deep::Case(_, Some(v)) => v.iter().all(|x| matches!(x.1, Deep::Bind(_))),
            Deep::Bind(b) => matches!(b, Bind::Skip),
            _ => true,
        }
    }
    fn pat(&self) -> Pat {
        match self {
            Deep::Bind(_) => Pat::Skip,
            Deep::Val(v) => Pat::Val(v.clone()),
            Deep::Case(n, v) => Pat::Case(*n, v.as_ref().map(|v| v.iter().map(|x| (x.0, x.1.binding())).collect())),
        }
    }
    fn binding(&self) -> Bind {
        if let Deep::Bind(b) = self { b.clone() } else { Bind::Skip }
    }
    /// What the match of this value must tell apart.
    fn key(&self) -> Option<(Name, String)> {
        match self {
            Deep::Bind(_) => None,
            Deep::Case(n, _) => Some((*n, String::new())),
            Deep::Val(v) => Some(("", v.iter().map(|x| x.text()).collect::<Vec<_>>().join(".."))),
        }
    }
}

/// `arms`: the rows of one arm each, and its body.
pub fn matched(l: usize, es: Vec<Ep>, arms: Vec<(Vec<Vec<Deep>>, Body, usize)>, form: Match) -> Arc<S> {
    let wide = arms.iter().flat_map(|a| &a.0).find(|r| r.len() != es.len()).is_some();
    if es.len() == 1 && arms.iter().flat_map(|a| &a.0).all(|r| r[0].flat()) || wide {
        let all = arms.into_iter().map(|(p, b, l)| {
            let pats = p.iter().map(|r| if r.len() != es.len() { Pat::Unfit } else if wide { Pat::Rest } else { r[0].pat() }).collect();
            Arm { pats, b, l }
        });
        return stmt(l, Sk::Match { e: es[0].clone(), arms: all.collect(), form });
    }
    let mut rows = vec![];
    for (p, b, l) in arms {
        for cells in p {
            rows.push(Row { cells, b: b.clone(), l, nr: rows.len() });
        }
    }
    let mut met = vec![false; rows.len()];
    let r = split(l, &es, rows.clone(), &mut met);
    let Some(unmet) = rows.iter().find(|r| !met[r.nr]) else { return r };
    let told = Arm { pats: vec![Pat::Unmet], b: vec![r], l: unmet.l };
    stmt(l, Sk::Match { e: es[0].clone(), arms: vec![told], form: Match::Plain })
}

fn named(l: usize, b: &Bind, from: &Ep, body: Body) -> Body {
    if matches!(b, Bind::Skip) {
        return body;
    }
    let first = stmt(l, Sk::Let { b: b.clone(), t: None, v: Some(from.clone()), end: End::None });
    [vec![first], body].concat()
}

fn split(l: usize, es: &[Ep], mut rows: Vec<Row>, met: &mut [bool]) -> Arc<S> {
    // The first value that some row looks at; without one the first row is taken.
    let Some(at) = (0..es.len()).find(|i| rows.iter().any(|r| r.cells[*i].key().is_some())) else {
        let r = rows.swap_remove(0);
        met[r.nr] = true;
        let mut b = r.b;
        for (c, e) in r.cells.iter().zip(es).rev() {
            b = named(r.l, &c.binding(), e, b);
        }
        return if b.len() == 1 { b[0].clone() } else { stmt(r.l, Sk::Block(b)) };
    };
    let mut keys: Vec<(Name, String)> = vec![];
    for k in rows.iter().filter_map(|r| r.cells[at].key()) {
        if !keys.contains(&k) {
            keys.push(k);
        }
    }
    let mut arms = vec![];
    for k in &keys {
        let fits: Vec<Row> = rows.iter().filter(|r| r.cells[at].key().is_none_or(|x| x == *k)).cloned().collect();
        arms.push(arm(l, es, at, &fits, met));
    }
    let rest: Vec<Row> = rows.iter().filter(|r| r.cells[at].key().is_none()).cloned().collect();
    if !rest.is_empty() {
        let l = rest[0].l;
        arms.push(Arm { pats: vec![Pat::Rest], b: vec![split(l, es, rest, met)], l });
    }
    stmt(l, Sk::Match { e: es[at].clone(), arms, form: Match::Plain })
}

/// One case of the value at `at`: its fields take the place of the value.
fn arm(l: usize, es: &[Ep], at: usize, rows: &[Row], met: &mut [bool]) -> Arm {
    let first = rows.iter().find_map(|r| r.cells[at].key().map(|_| r.cells[at].clone())).unwrap();
    let mut fields: Vec<Option<Name>> = vec![];
    // One part alone is the single field of a case, unless another row names several.
    let several = |r: &Row| matches!(&r.cells[at], Deep::Case(_, Some(v)) if v.len() > 1 || v.iter().any(|x| x.0.is_some()));
    let count = if rows.iter().any(several) { 2 } else { 1 };
    for r in rows {
        if let Deep::Case(_, Some(v)) = &r.cells[at] {
            for (n, d) in v {
                let n = field(n, d, count);
                if !fields.contains(&n) {
                    fields.push(n);
                }
            }
        }
    }
    // `_` for the fields that are not named stays at the end.
    fields.sort_by_key(|f| f.is_none());
    let part = |r: &Row, f: &Option<Name>| match &r.cells[at] {
        Deep::Case(_, Some(v)) => v.iter().find(|x| field(&x.0, &x.1, count) == *f).map(|x| x.1.clone()),
        _ => None,
    };
    // A field that some row binds has the name of this row from the start.
    let bound = |f: &Option<Name>| {
        rows.iter().find_map(|r| match part(r, f) {
            Some(Deep::Bind(b @ Bind::Name { .. })) => Some(b),
            _ => None,
        })
    };
    let depth = es[at].id;
    let made_up = |i: usize| Bind::Name { n: name(&format!("part_{depth}_{i}")), mutable: false, l };
    let binds: Vec<Bind> = fields.iter().enumerate().map(|(i, f)| match f {
        None if rows.iter().all(|r| matches!(part(r, f), None | Some(Deep::Bind(Bind::Skip)))) => Bind::Skip,
        _ => bound(f).unwrap_or_else(|| made_up(i)),
    }).collect();
    let called = |b: &Bind| if let Bind::Name { n, .. } = b { *n } else { "_" };
    let temps: Vec<Name> = binds.iter().map(called).collect();
    let mut values: Vec<Ep> = es.to_vec();
    values.splice(at..=at, temps.iter().map(|t| made(l, K::Id(t))));
    let inner: Vec<Row> = rows.iter().map(|r| {
        let mut cells = r.cells.clone();
        let own = fields.iter().zip(&temps).map(|(f, t)| match part(r, f) {
            Some(Deep::Bind(Bind::Name { n, .. })) if n == *t => Deep::Bind(Bind::Skip),
            x => x.unwrap_or(Deep::Bind(Bind::Skip)),
        });
        let own: Vec<Deep> = own.collect();
        cells.splice(at..=at, own);
        let mut b = r.b.clone();
        if let Deep::Bind(x) = &r.cells[at] {
            b = named(r.l, x, &es[at], b);
        }
        Row { cells, b, ..r.clone() }
    }).collect();
    let pat = match first {
        Deep::Case(n, None) => Pat::Case(n, None),
        Deep::Case(n, Some(_)) => {
            // With several rows `_` may stand for what another row names.
            let shown = |f: &Option<Name>| if count > 1 && rows.len() > 1 { f.or(Some("_")) } else { *f };
            Pat::Case(n, Some(fields.iter().map(shown).zip(binds.iter().cloned()).collect()))
        }
        other => other.pat(),
    };
    Arm { pats: vec![pat], b: vec![split(l, &values, inner, met)], l: rows[0].l }
}

/// The field that a part stands for: `a` in `.x(a, b)`; the single one of a case without names has none.
fn field(n: &Option<Name>, d: &Deep, count: usize) -> Option<Name> {
    match d {
        _ if n.is_some() => *n,
        Deep::Bind(Bind::Name { n, .. }) if count > 1 => Some(n),
        _ => None,
    }
}
