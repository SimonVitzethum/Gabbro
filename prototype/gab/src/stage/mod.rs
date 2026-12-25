//! The first stage of the language, M0.0a of section 24.1: a small checker, its translation to core text, and both
//! meanings, compared on the examples of the text and on random programs.
mod check;
pub mod examples;
mod facts;
mod gen;
mod random;
mod run;
mod show;
pub mod syntax;

use crate::base::doc::{read, Doc, DOCUMENT};
use check::{Set, D};
use gen::Rng;
use run::*;
use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

const HELP: &str = "gab stage: check | fuzz SEED N | sab [-v] | read [-t] files | texts SEED N [full] | code < texts";

/// One command of the stage; `reader` serves the comparison with the full language.
pub fn run(d: &Doc, reader: &Arc<crate::base::tree::Reader>, a: &[String]) -> bool {
    let number = |i: usize, or: u64| a.get(i).map_or(or, |x| x.parse().expect("a number"));
    let has = |x: &str| a.iter().any(|y| y == x);
    match a.first().map(String::as_str) {
        Some("check") => examples::check(),
        Some("fuzz") => random::fuzz(d, reader, number(1, 0), number(2, 250) as usize),
        Some("sab") => random::sabotage(has("-v")),
        Some("read") => {
            files(a[1..].iter().filter(|x| !x.starts_with('-')), has("-t"));
            true
        }
        Some("texts") => {
            random::texts(number(1, 1), number(2, 1), has("full"));
            true
        }
        Some("code") => {
            show::texts();
            true
        }
        _ => {
            println!("{HELP}");
            false
        }
    }
}

fn files<'a>(names: impl Iterator<Item = &'a String>, core: bool) {
    let z = set(&read(DOCUMENT), "");
    for f in names {
        let (refusal, text) = verdict(&read(f), &z);
        println!("{f} {}", if refusal.is_empty() { "accepted" } else { &refusal });
        if core && refusal.is_empty() {
            println!("{text}");
        }
    }
}

fn words(t: &str) -> Vec<&str> {
    t.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).collect()
}
fn fences<'a>(s: &'a str, tag: &str) -> Vec<&'a str> {
    let mut v = vec![];
    let mut r = s;
    let k = format!("```{tag}\n");
    while let Some(i) = r.find(&k) {
        r = &r[i + k.len()..];
        let e = r.find("```").unwrap_or(r.len());
        v.push(&r[..e]);
        r = &r[e..];
    }
    v
}
fn set(s: &str, sab: &'static str) -> Set {
    let a = &s[s.find("<!-- core names -->").expect("names")..];
    let b = a.split("```").nth(1).expect("block");
    let mut own: HashSet<String> = words(&b[b.find('\n').unwrap_or(0)..]).into_iter().map(String::from).collect();
    for c in ['i', 'u'] {
        for n in 1..129 {
            own.insert(format!("{c}{n}"));
        }
    }
    own.insert("memory".into());
    Set { sab, own: Arc::new(own) }
}
fn verdict(t: &str, z: &Set) -> (String, String) {
    match check::check(t, z) {
        Ok((c, _)) => (String::new(), c),
        Err(e) => (e.0.into(), e.1),
    }
}
/// both meanings of an accepted text under one behaviour of the outside; true if it was cut off
fn both(
    f: &syntax::File,
    c: &Core,
    dl: &BTreeMap<syntax::S, D>,
    e: &Env,
    seen: &mut Seen,
    fuel: u64,
) -> Result<bool, String> {
    let x = match source(f, e, seen, fuel) {
        Ok(x) => x,
        Err(End::Fuel) => return Ok(true),
        Err(End::Fault(w)) => return Err(format!("source {e:?} {w}")),
        Err(End::Stop) => vec![],
    };
    match core(c, f, dl, e, 1_000_000) {
        Ok(y) if x == y => Ok(false),
        Ok(y) => Err(format!("different {e:?} {x:?} {y:?}")),
        Err(End::Fault(w)) => Err(format!("core {e:?} {w}")),
        Err(_) => Err(format!("core {e:?} no end")),
    }
}
fn ready(t: &str, z: &Set) -> Result<(syntax::File, Core, BTreeMap<syntax::S, D>), String> {
    let (c, dl) = check::check(t, z).map_err(|e| format!("refused {} {}", e.0, e.1))?;
    let f = syntax::read(t).map_err(|e| e.1)?;
    let k = load(&c).map_err(|e| if let End::Fault(w) = e { w } else { String::new() })?;
    Ok((f, k, dl))
}
fn compare(t: &str, z: &Set, g: &mut Rng) -> Result<(), String> {
    let (f, c, dl) = ready(t, z)?;
    for k in 0..60 {
        let mut a = vec![0, 1, 2, 7, 8, 9, 63, 64];
        if !t.contains("while") {
            a.extend([u64::MAX, g.next()]);
        }
        let e = Env {
            answer: g.of(&a),
            refuse: if k % 3 == 0 { Some(1 + g.to(3)) } else { None },
            late: if k % 7 == 0 { None } else { Some(k % 11) },
        };
        both(&f, &c, &dl, &e, &mut Seen::new(), 1_000_000)?;
    }
    Ok(())
}
fn judge(t: &str, z: &Set, g: &mut Rng, seen: &mut Seen) -> Result<(), String> {
    let (f, c, dl) = ready(t, z)?;
    for a in [0, 1, 2, 8, 9, 63, u64::MAX, g.next()] {
        for e in [
            Env { answer: a, refuse: None, late: Some(0) },
            Env { answer: a, refuse: Some(2 + g.to(3)), late: g.of(&[Some(1), Some(5), None]) },
        ] {
            if both(&f, &c, &dl, &e, seen, 20000)? {
                *seen.entry(("cut off", "")).or_default() += 1;
            }
        }
    }
    Ok(())
}
