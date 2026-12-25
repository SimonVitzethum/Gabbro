//! `&mut?`: a function whose parameter and result have it stands for two, `f` with `&` and `f_mut` with `&mut`.
use crate::base::gram::Tok;
use crate::base::name::name;
use crate::base::tree::{Node, Np, X};
use std::sync::Arc;

fn is_open(x: &Node) -> bool {
    matches!(x.n, "type" | "unary") && x.c.len() > 3 && x.c[1].is(&["mut"]) && x.c[2].is(&["?"])
}

/// The line of the first `&mut?` below, if there is one.
fn found(x: &Node) -> Option<usize> {
    if is_open(x) {
        return x.c[0].tok().map(|t| t.l);
    }
    x.c.iter().filter_map(X::node).find_map(|c| found(c))
}

fn with(x: &Np, c: Vec<X>) -> Np {
    Arc::new(Node { n: x.n, c, l: x.l, mutable: x.mutable, steps: x.steps })
}

/// The same part for one of the two kinds.
fn of_kind(x: &Np, writes: bool) -> Np {
    let mut c: Vec<X> = x.c.iter().map(|c| c.node().map_or_else(|| c.clone(), |n| X::N(of_kind(n, writes)))).collect();
    if is_open(x) {
        c.remove(2);
        if !writes {
            c.remove(1);
        }
        if x.n == "unary" {
            let X::N(of) = c.pop().unwrap() else { unreachable!() };
            let (of, gives) = path(&of, writes);
            // What a call gives is a borrow of the kind already.
            if gives {
                return of;
            }
            c.push(X::N(of));
        }
    }
    with(x, c)
}

/// The calls on the way to a place are those of its kind. Does it end with one?
fn path(x: &Np, writes: bool) -> (Np, bool) {
    if x.n != "postfix" {
        // `*p`, or a node that holds the postfix alone
        let k = x.c.len() - 1;
        let Some(of) = x.c[k].node().filter(|_| x.n == "unary") else { return (x.clone(), false) };
        let (of, gives) = path(of, writes);
        let mut c = x.c.clone();
        c[k] = X::N(of);
        return (with(x, c), gives && k == 0);
    }
    let mut c = x.c.clone();
    let calls: Vec<usize> = (1..c.len()).filter(|k| c[*k].is(&["("])).collect();
    for k in calls.iter().filter(|_| writes) {
        let mut i = k - 1;
        if c[i].is(&["]"]) && i > 3 && c[i - 3].is(&["::"]) {
            i -= 4;
        }
        c[i] = renamed(&c[i]);
    }
    let last = c.last().is_some_and(|z| z.is(&[")", "?"]));
    (with(x, c), last && !calls.is_empty())
}

fn renamed(x: &X) -> X {
    match x {
        X::T(t) if t.t == "IDENT" => X::T(Tok { t: t.t, s: name(&format!("{}_mut", t.s)), l: t.l }),
        X::N(n) if n.c.len() == 1 => X::N(with(n, vec![renamed(&n.c[0])])),
        _ => x.clone(),
    }
}

/// The two functions of a declaration, or the line of an `&mut?` that has no other end.
fn two(x: &Np) -> Result<[Np; 2], usize> {
    let signature = x.the("signature");
    let given = signature.one("params").and_then(|p| found(p));
    let result = signature.one("result").and_then(|r| found(r));
    if given.is_none() || result.is_none() {
        return Err(found(x).unwrap());
    }
    let k = x.c.iter().position(|c| c.is_node("signature") || c.is_node("generic_params")).unwrap() - 1;
    let mut second = of_kind(x, true).c.clone();
    second[k] = renamed(&second[k]);
    Ok([of_kind(x, false), with(x, second)])
}

fn below(x: &Np, bad: &mut Vec<usize>) -> Vec<Np> {
    let Some(line) = found(x) else { return vec![x.clone()] };
    if x.one("signature").is_some() && x.has("fn") && x.n != "type_item" {
        return match two(x) {
            Ok(both) => both.to_vec(),
            Err(l) => {
                bad.push(l);
                vec![of_kind(x, false)]
            }
        };
    }
    let of = |c: &X, bad: &mut Vec<usize>| c.node().map_or_else(|| vec![c.clone()], |n| below(n, bad).into_iter().map(X::N).collect());
    match x.n {
        "file" | "when_item" | "implement_item" | "interface_item" => {
            vec![with(x, x.c.iter().flat_map(|c| of(c, bad)).collect())]
        }
        "item" | "declaration" | "implement_part" => {
            let k = x.c.iter().position(|c| c.node().is_some_and(|n| found(n).is_some())).unwrap();
            let one = |y: X| {
                let mut c = x.c.clone();
                c[k] = y;
                with(x, c)
            };
            of(&x.c[k], bad).into_iter().map(one).collect()
        }
        _ => {
            bad.push(line);
            vec![of_kind(x, false)]
        }
    }
}

/// The text of a module with both functions of each `&mut?`, and the lines where it is misplaced.
pub fn expanded(tree: &Np) -> (Np, Vec<usize>) {
    let mut bad = vec![];
    let all = below(tree, &mut bad);
    (all[0].clone(), bad)
}
