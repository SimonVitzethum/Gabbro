//! Variables that hold a writing borrow and get another one: random functions, the borrow passes, and an interpreter
//! that ends a borrow when its place is reached past it.
use crate::base::{doc::Doc, rng::Rng, tree::Reader};
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const EACH: usize = 60;
const RUNS: usize = 300;
const HEAD: &str = "\npub record Pair { left: u32; right: u32; }\nfn toss(t: &mut u32) -> bool { *t = *t *% 5 +% 1; return *t & 4 == 0; }\n";

/// A place: the element, and its field or the whole.
type Place = (usize, Option<bool>);

#[derive(Clone, Debug)]
enum S {
    /// `v = &mut p;`, from the root or from the block's element borrow
    Link(usize, Place),
    Through(usize, usize, bool),
    /// `v = if toss(t) { &mut p } else { &mut q }`
    Choice(usize, Place, Place),
    Use(usize),
    Copy(usize, usize),
    Write(Place),
    Element(usize, usize, Vec<S>),
    If(Vec<S>, Option<Vec<S>>),
    Loop(Vec<S>),
    Out(&'static str),
    Defer(usize),
}

struct Gen {
    r: Rng,
    names: usize,
}

impl Gen {
    fn place(&mut self) -> Place {
        (self.r.to(2), Some(self.r.x(0.5)))
    }
    fn block(&mut self, depth: usize, looped: bool, elements: &[usize]) -> Vec<S> {
        let mut all = vec![];
        for _ in 0..1 + self.r.to(4) {
            let v = self.r.to(2);
            all.push(match self.r.to(15) {
                0..=2 => S::Link(v, self.place()),
                3 | 4 if !elements.is_empty() => S::Through(v, self.r.of(elements), self.r.x(0.5)),
                3 | 4 => S::Choice(v, self.place(), self.place()),
                5..=7 => S::Use(v),
                8 => S::Write(self.place()),
                9 if depth > 0 => {
                    let (n, i) = (self.names, self.r.to(2));
                    self.names += 1;
                    let inner = [elements, &[n]].concat();
                    S::Element(n, i, self.block(depth - 1, looped, &inner))
                }
                10 | 11 if depth > 0 => {
                    let other = self.r.x(0.5).then(|| self.block(depth - 1, looped, elements));
                    S::If(self.block(depth - 1, looped, elements), other)
                }
                12 if depth > 0 => S::Loop(self.block(depth - 1, true, elements)),
                13 if looped => S::Out(self.r.of(&["break", "continue"])),
                13 => S::Defer(v),
                14 if self.r.x(0.3) => S::Out("return"),
                _ => S::Use(v),
            });
            if matches!(all.last(), Some(S::Out(_))) {
                // Nothing may stand behind a jump.
                let last = all.pop().unwrap();
                all.push(S::If(vec![last], None));
            }
        }
        all
    }
}

fn place(p: Place) -> String {
    format!("cells[{}].{}", p.0, if p.1 == Some(true) { "left" } else { "right" })
}

fn text(b: &[S]) -> String {
    let one = |s: &S| match s {
        S::Link(v, p) => format!("v{v} = &mut {};", place(*p)),
        S::Through(v, n, f) => format!("v{v} = &mut n{n}.{};", if *f { "left" } else { "right" }),
        S::Choice(v, p, q) => format!("v{v} = if toss(t) {{ &mut {} }} else {{ &mut {} }}", place(*p), place(*q)),
        S::Use(v) => format!("*v{v} +%= 1;"),
        S::Copy(a, b) => format!("v{a} = v{b};"),
        S::Write(p) => format!("{} = 7;", place(*p)),
        S::Element(n, i, b) => format!("{{ let n{n} = &mut cells[{i}]; {} }}", text(b)),
        S::If(a, None) => format!("if toss(t) {{ {} }}", text(a)),
        S::If(a, Some(b)) => format!("if toss(t) {{ {} }} else {{ {} }}", text(a), text(b)),
        S::Loop(b) => format!("for _ in 0 ..< 3 {{ {} }}", text(b)),
        S::Out(w) => format!("{w};"),
        S::Defer(v) => format!("defer {{ *v{v} = 3; }}"),
    };
    b.iter().map(one).collect::<Vec<_>>().join(" ")
}

#[derive(Clone)]
struct Tag {
    at: Place,
    from: Option<usize>,
    alive: bool,
}

struct Run {
    r: Rng,
    tags: Vec<Tag>,
    v: [usize; 2],
    n: BTreeMap<usize, usize>,
}

fn meet(a: Place, b: Place) -> bool {
    a.0 == b.0 && (a.1.is_none() || b.1.is_none() || a.1 == b.1)
}

/// A dead borrow was used, or the way on.
type Way = Result<&'static str, ()>;

impl Run {
    /// Reaches a place, through a borrow or not: what else borrows it ends.
    fn reach(&mut self, at: Place, by: Option<usize>) -> Result<(), ()> {
        let mut kept = BTreeSet::new();
        // The borrow it came from may be over: another field was reached past that one.
        if by.is_some_and(|i| !self.tags[i].alive) {
            return Err(());
        }
        let mut t = by;
        while let Some(i) = t {
            kept.insert(i);
            t = self.tags[i].from;
        }
        for (i, t) in self.tags.iter_mut().enumerate() {
            t.alive &= kept.contains(&i) || !meet(t.at, at);
        }
        Ok(())
    }
    fn lend(&mut self, at: Place, from: Option<usize>) -> Result<usize, ()> {
        self.reach(at, from)?;
        self.tags.push(Tag { at, from, alive: true });
        Ok(self.tags.len() - 1)
    }
    fn block(&mut self, b: &[S]) -> Way {
        let mut defers = vec![];
        let mut way = "";
        for s in b {
            way = match s {
                S::Defer(v) => {
                    defers.push(*v);
                    ""
                }
                s => self.stmt(s)?,
            };
            if !way.is_empty() {
                break;
            }
        }
        for v in defers.into_iter().rev() {
            self.reach(self.tags[self.v[v]].at, Some(self.v[v]))?;
        }
        Ok(way)
    }
    fn stmt(&mut self, s: &S) -> Way {
        match s {
            S::Link(v, p) => self.v[*v] = self.lend(*p, None)?,
            S::Through(v, n, f) => {
                let n = self.n[n];
                self.v[*v] = self.lend((self.tags[n].at.0, Some(*f)), Some(n))?;
            }
            S::Choice(v, p, q) => {
                let p = if self.r.x(0.5) { *p } else { *q };
                self.v[*v] = self.lend(p, None)?;
            }
            S::Use(v) => self.reach(self.tags[self.v[*v]].at, Some(self.v[*v]))?,
            S::Copy(a, b) => self.v[*a] = self.v[*b],
            S::Write(p) => self.reach(*p, None)?,
            S::Element(n, i, b) => {
                let t = self.lend((*i, None), None)?;
                self.n.insert(*n, t);
                return self.block(b);
            }
            S::If(a, b) => {
                if self.r.x(0.5) {
                    return self.block(a);
                } else if let Some(b) = b {
                    return self.block(b);
                }
            }
            S::Loop(b) => {
                for _ in 0..3 {
                    match self.block(b)? {
                        "return" => return Ok("return"),
                        "break" => break,
                        _ => {}
                    }
                }
            }
            S::Out(w) => return Ok(w),
            S::Defer(_) => unreachable!(),
        }
        Ok("")
    }
}

/// Does some run use a borrow that has ended?
fn wrong(b: &[S], seed: u64) -> bool {
    (0..RUNS).any(|k| {
        // The two variables start with parameters of their own.
        let tags = (0..2).map(|i| Tag { at: (10 + i, None), from: None, alive: true }).collect();
        let mut r = Run { r: Rng(seed ^ (k as u64) << 20), tags, v: [0, 1], n: BTreeMap::new() };
        r.block(b).is_err()
    })
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, files: usize) -> bool {
    let (mut accepted, mut rightly, mut strict, mut unread, mut bad, mut relinks) = (0, 0, 0, 0, 0, 0);
    for f in 0..files {
        let mut g = Gen { r: Rng(seed.wrapping_mul(1_000_003) + f as u64), names: 0 };
        let made: Vec<Vec<S>> = (0..EACH).map(|_| g.block(3, false, &[])).collect();
        let line = |k: usize, b: &[S]| {
            format!("pub fn f{k}(cells: &mut [2]Pair, a: &mut u32, b: &mut u32, t: &mut u32) {{ let mut v0 = a; let mut v1 = b; {} }}", text(b))
        };
        let lines: Vec<String> = made.iter().enumerate().map(|(k, b)| line(k, b)).collect();
        let files: Vec<File> = vec![(format!("link{f}.gab"), lines.join("\n") + HEAD)];
        let q = Request { files, passes: ["sem", "bor"].map(String::from).to_vec(), vc: Flags { files_only: true, ..Flags::default() } };
        let mut named: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
        for r in &check::run(d, reader, &q) {
            for x in r.refusals.iter().filter(|x| x.file.starts_with("link")) {
                named.entry(x.line).or_default().insert(x.name.to_string());
            }
        }
        for (k, b) in made.iter().enumerate() {
            let ends = wrong(b, seed + k as u64);
            match named.get(&(k + 1)) {
                None if ends => {
                    bad += 1;
                    if bad < 4 {
                        println!("ACCEPTED {}", lines[k]);
                    }
                }
                None => {
                    accepted += 1;
                    relinks += usize::from(lines[k].matches("= &mut cells").count() > 1);
                }
                Some(_) if ends => rightly += 1,
                Some(x) if x.contains("borrow-conflict") => strict += 1,
                Some(x) => {
                    unread += 1;
                    if unread < 4 {
                        println!("{x:?} {}", lines[k]);
                    }
                }
            }
        }
    }
    println!("{} functions: {accepted} accepted, no run uses an ended borrow, {relinks} of them with two borrows or more; {rightly} refused, and one does; {bad} accepted and wrong; {strict} refused though none does; {unread} refused for something else", files * EACH);
    // A run whose functions are all refused for something else has tested nothing.
    bad == 0 && accepted > unread
}
