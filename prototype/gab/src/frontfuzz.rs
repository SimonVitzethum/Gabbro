//! Random functions over an array without contents against what `vc` says of its written front. Each is run for all small
//! inputs with a mark per element: one that is accepted reads no element without a value, leaves no bound, and leaves
//! behind the front that its header names. One that is refused although every run keeps to the front is counted.
use crate::base::{doc::Doc, rng::Rng, tree::Reader, work};
use crate::check::{self, File, Request};
use crate::vc::Flags;
use std::collections::BTreeMap;
use std::sync::Arc;

const LEN: i64 = 6;
/// A place: `n`, `m`, the variable of the loop at this depth or nothing, and a number added to it.
#[derive(Clone, Copy)]
struct At(Of, i64);
#[derive(Clone, Copy, PartialEq)]
enum Of {
    Zero,
    N,
    M,
    Var(usize),
    Count,
}
#[derive(Clone)]
enum Cond {
    P,
    Less(At, At),
}
#[derive(Clone)]
enum S {
    Put(At),
    Fill(At, At),
    Read(At),
    Part(At, At),
    Whole,
    Copy(At, At),
    If(Cond, Vec<S>, Vec<S>),
    For(usize, At, At, Vec<S>),
    /// `count` goes up by a number, and starts again.
    Up(i64),
    Reset(At),
    Give(At),
    Some,
    Break,
    Return,
}
struct F {
    out: Option<At>,
    body: Vec<S>,
}

struct Gen {
    r: Rng,
    vars: usize,
}
impl Gen {
    fn at(&mut self, open: usize) -> At {
        let mut of = vec![Of::Zero, Of::Zero, Of::N, Of::M, Of::Count];
        (0..open).for_each(|v| of.extend([Of::Var(v), Of::Var(v)]));
        let of = self.r.of(&of);
        At(of, if of == Of::Zero { self.r.to(LEN as usize + 1) as i64 } else { [0, 0, 0, 1][self.r.to(4)] })
    }
    fn cond(&mut self, open: usize) -> Cond {
        if self.r.x(0.4) { Cond::P } else { Cond::Less(self.at(open), self.at(open)) }
    }
    fn block(&mut self, n: usize, deep: usize, open: usize) -> Vec<S> {
        (0..=self.r.to(n)).map(|_| self.one(deep, open)).collect()
    }
    fn one(&mut self, deep: usize, open: usize) -> S {
        match self.r.to(if deep > 0 { 21 } else { 15 }) {
            0..=3 => S::Put(self.at(open)),
            4 => S::Fill(self.at(open), self.at(open)),
            5 | 6 => S::Read(self.at(open)),
            7 => S::Part(self.at(open), self.at(open)),
            8 => S::Whole,
            9 => S::Copy(self.at(open), self.at(open)),
            10 | 11 => S::Up([1, 1, 2][self.r.to(3)]),
            12 => S::Reset(self.at(open)),
            13 => S::Give(self.at(open)),
            14 => S::Some,
            15 | 16 => {
                let mut a = self.block(2, deep - 1, open);
                if self.r.x(0.3) {
                    a.push(if open > 0 && self.r.x(0.6) { S::Break } else { S::Return });
                }
                S::If(self.cond(open), a, if self.r.x(0.5) { self.block(2, deep - 1, open) } else { vec![] })
            }
            _ => {
                self.vars += 1;
                let (lo, hi) = (self.at(open), self.at(open));
                let lo = if self.r.x(0.7) { At(Of::Zero, 0) } else { lo };
                let mut b = self.block(2, deep - 1, open + 1);
                let mine = if self.r.x(0.6) { Of::Var(open) } else { Of::Count };
                b.push(S::Put(At(mine, 0)));
                if mine == Of::Count {
                    b.push(S::Up(1));
                }
                S::For(open, lo, hi, b)
            }
        }
    }
}

struct Run {
    p: bool,
    n: i64,
    m: i64,
    some: i64,
    vars: [i64; 4],
    count: i64,
    has: [bool; LEN as usize],
    front: i64,
    /// Something was read, lent or left behind that the front does not hold.
    behind: bool,
}
enum End {
    On,
    Break,
    Return,
    Bad(&'static str),
}
impl Run {
    fn at(&self, a: At) -> i64 {
        a.1 + match a.0 {
            Of::Zero => 0,
            Of::N => self.n,
            Of::M => self.m,
            Of::Var(v) => self.vars[v],
            Of::Count => self.count,
        }
    }
    fn put(&mut self, a: i64, b: i64) {
        (a..b).for_each(|i| self.has[i as usize] = true);
        if a <= self.front && self.front < b {
            self.front = b;
        }
    }
    fn read(&mut self, a: i64, b: i64) -> End {
        self.behind |= b > self.front && a < b;
        if (a..b).all(|i| self.has[i as usize]) { End::On } else { End::Bad("an element without a value is read") }
    }
    fn block(&mut self, b: &[S]) -> End {
        for s in b {
            match self.s(s) {
                End::On => {}
                e => return e,
            }
        }
        End::On
    }
    fn s(&mut self, s: &S) -> End {
        let part = |a: i64, b: i64| (0..=LEN).contains(&a) && a <= b && b <= LEN;
        match s {
            S::Put(a) => {
                let a = self.at(*a);
                if !(0..LEN).contains(&a) {
                    return End::Bad("a place beyond the array");
                }
                self.put(a, a + 1);
            }
            S::Read(a) => {
                let a = self.at(*a);
                return if (0..LEN).contains(&a) { self.read(a, a + 1) } else { End::Bad("a place beyond the array") };
            }
            S::Fill(a, b) | S::Part(a, b) | S::Copy(a, b) => {
                let (a, b) = (self.at(*a), self.at(*b));
                if !part(a, b) {
                    return End::Bad("a part beyond the array");
                }
                match s {
                    S::Part(..) => return self.read(a, b),
                    _ => self.put(a, b),
                }
            }
            S::Whole => return self.read(0, LEN),
            S::If(c, a, b) => {
                let c = match c {
                    Cond::P => self.p,
                    Cond::Less(a, b) => self.at(*a) < self.at(*b),
                };
                return self.block(if c { a } else { b });
            }
            S::For(v, lo, hi, b) => {
                for i in self.at(*lo)..self.at(*hi) {
                    self.vars[*v] = i;
                    match self.block(b) {
                        End::On => {}
                        End::Break => break,
                        e => return e,
                    }
                }
            }
            S::Up(n) => self.count += n,
            S::Reset(a) => self.count = self.at(*a),
            S::Give(_) | S::Some => {
                let n = if let S::Give(a) = s { self.at(*a) } else { self.some };
                if n > LEN {
                    return End::Bad("a call without its condition");
                }
                (0..LEN).for_each(|i| self.has[i as usize] = i < n);
                self.front = n;
                if let S::Some = s {
                    self.count = n;
                }
            }
            S::Break => return End::Break,
            S::Return => return End::Return,
        }
        End::On
    }
}

/// Moves one place of the function by one.
fn nudge(b: &mut [S], left: &mut usize, by: i64) {
    for s in b {
        let mut places: Vec<&mut At> = vec![];
        match s {
            S::Put(a) | S::Read(a) | S::Give(a) | S::Reset(a) => places.push(a),
            S::Fill(a, c) | S::Part(a, c) | S::Copy(a, c) | S::If(Cond::Less(a, c), ..) | S::For(_, a, c, _) => {
                places.extend([a, c]);
            }
            _ => {}
        }
        for a in places {
            if *left == 1 {
                a.1 = (a.1 + by).max(0);
            }
            *left = left.saturating_sub(1);
        }
        match s {
            S::If(_, a, c) => {
                nudge(a, left, by);
                nudge(c, left, by);
            }
            S::For(.., a) => nudge(a, left, by),
            _ => {}
        }
    }
}

/// What a run finds wrong, and whether one leaves the front.
fn judge(f: &F) -> (Option<String>, bool) {
    let mut behind = false;
    for k in 0..2 * 7 * 7 * 3 {
        let (p, n, m, some) = (k % 2 == 1, k / 2 % 7, k / 14 % 7, [0, 3, LEN][(k / 98) as usize]);
        let mut r = Run { p, n, m, some, vars: [0; 4], count: 0, has: [false; 6], front: 0, behind: false };
        let end = r.block(&f.body);
        let mut bad = if let End::Bad(t) = end { Some(t) } else { None };
        if let (None, Some(a)) = (bad, f.out) {
            // The header speaks of the numbers that the function was given.
            if r.front != r.at(a) {
                bad = Some("the front is not what the header says");
            }
        }
        behind |= r.behind;
        if let Some(t) = bad {
            return (Some(format!("{t}: p = {p}, n = {n}, m = {m}, some = {some}")), true);
        }
    }
    (None, behind)
}

fn text(f: &F, name: usize) -> String {
    fn at(a: &At) -> String {
        let of = match a.0 {
            Of::Zero => return a.1.to_string(),
            Of::N => "n".to_string(),
            Of::M => "m".to_string(),
            Of::Count => "count".to_string(),
            Of::Var(v) => format!("i{v}"),
        };
        if a.1 == 0 { of } else { format!("{of} + {}", a.1) }
    }
    fn block(b: &[S], o: &mut String) {
        for s in b {
            match s {
                S::Put(a) => *o += &format!("b[{}] = 1; ", at(a)),
                S::Fill(a, c) => *o += &format!("b[{} ..< {}].fill(1); ", at(a), at(c)),
                S::Read(a) => *o += &format!("t ^= b[{}]; ", at(a)),
                S::Part(a, c) => *o += &format!("t ^= take(&b[{} ..< {}]); ", at(a), at(c)),
                S::Copy(a, c) => *o += &format!("b[{} ..< {}].copy_from(&full[{0} ..< {1}]); ", at(a), at(c)),
                S::Whole => *o += "t ^= take(WHOLE); ",
                S::If(c, a, e) => {
                    let c = match c {
                        Cond::P => "p".to_string(),
                        Cond::Less(x, y) if x.0 == Of::Zero && y.0 == Of::Zero => {
                            format!("{} as usize < {}", at(x), at(y))
                        }
                        Cond::Less(x, y) => format!("{} < {}", at(x), at(y)),
                    };
                    *o += &format!("if {c} {{ ");
                    block(a, o);
                    *o += "} ";
                    if !e.is_empty() {
                        *o += "else { ";
                        block(e, o);
                        *o += "} ";
                    }
                }
                S::For(v, lo, hi, a) => {
                    *o += &format!("for i{v} in {} ..< {} {{ ", at(lo), at(hi));
                    block(a, o);
                    *o += "} ";
                }
                S::Up(n) => *o += &format!("count += {n}; "),
                S::Reset(a) => *o += &format!("count = {}; ", at(a)),
                S::Give(a) => *o += &format!("give(GIVEN, {}); ", at(a)),
                S::Some => *o += "count = some(GIVEN); ",
                S::Break => *o += "break; ",
                S::Return => *o += "return; ",
            }
        }
    }
    let mut o = format!("pub fn f{name}(p: bool, n: usize, m: usize, full: &[{LEN}]u8");
    let head = "{ let mut t: u8 = 0; let mut count: usize = 0; ";
    let given = match &f.out {
        Some(a) => {
            o += &format!(", b: &out [{LEN}]u8) requires n <= {LEN} && m <= {LEN} ensures written(b) == {} {head}", at(a));
            "b"
        }
        None => {
            o += &format!(") requires n <= {LEN} && m <= {LEN} {head}let mut b: [{LEN}]u8 = uninit; ");
            "&out b"
        }
    };
    block(&f.body, &mut o);
    (o + "}").replace("GIVEN", given).replace("WHOLE", if given == "b" { "&*b" } else { "&b" })
}

const HELPERS: &str = "\nfn take(x: &[]u8) -> u8 { if x.len > 0 { return x[0]; } return 0; }
pub fn give(x: &out []u8, n: usize) requires n <= x.len ensures written(x) == n { x[0 ..< n].fill(3); }
pub fn some(x: &out []u8) -> usize ensures written(x) == result && result <= x.len { return 0; }
";
const EACH: usize = 40;
const PART: usize = 250;

/// In parts: what the checker keeps of a run grows with its files, 13 MB for each.
pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, files: usize, first: usize) -> bool {
    let mut good = true;
    for from in (0..files).step_by(PART) {
        good &= part(d, reader, seed, PART.min(files - from), first + from);
    }
    good
}

fn gen_one(seed: u64, i: usize) -> Vec<F> {
    let mut all = vec![];
    let mut k = 0;
    while all.len() < EACH {
        let r = Rng(seed.wrapping_mul(1 << 40).wrapping_add((i as u64) << 20 | k).wrapping_mul(0x2545_F491_4F6C_DD1D));
        k += 1;
        let mut g = Gen { r, vars: 0 };
        let out = g.r.x(0.4).then(|| [At(Of::N, 0), At(Of::M, 0), At(Of::Zero, LEN), At(Of::Zero, 3)][g.r.to(4)]);
        let mut body = g.block(4, 2, 0);
        if out.is_none() {
            body.push(S::Read(g.at(0)));
        }
        let mut f = F { out, body };
        // Most functions are right, or were before one of their places moved.
        if judge(&f).0.is_none() || g.r.x(0.002) {
            if g.r.x(0.4) {
                let mut left = g.r.to(6);
                nudge(&mut f.body, &mut left, if g.r.x(0.5) { 1 } else { -1 });
            }
            all.push(f);
        }
    }
    all
}

/// The generated files as text, with each function's `&out` shape, for the compiled
/// comparison in emit::fuzz (`gab run-front-fuzz`).
pub fn gen_texts(seed: u64, first: usize, files: usize) -> Vec<(String, Vec<bool>)> {
    let made: Vec<Vec<F>> = work::each((first..first + files).collect(), |i| gen_one(seed, i));
    made.iter()
        .map(|all| {
            let lines: Vec<String> = all.iter().enumerate().map(|(k, f)| text(f, k)).collect();
            (lines.join("\n") + HELPERS, all.iter().map(|f| f.out.is_some()).collect())
        })
        .collect()
}

fn part(d: &Doc, reader: &Arc<Reader>, seed: u64, files: usize, first: usize) -> bool {
    let made: Vec<Vec<F>> = work::each((first..first + files).collect(), |i| gen_one(seed, i));
    let q: Vec<File> = made.iter().enumerate().map(|(i, all)| {
        let lines: Vec<String> = all.iter().enumerate().map(|(k, f)| text(f, k)).collect();
        (format!("front{}.gab", first + i), lines.join("\n") + HELPERS)
    }).collect();
    let vc = Flags { files_only: true, ..Flags::default() };
    let q = Request { files: q, passes: ["sem", "rules", "vc"].map(String::from).to_vec(), vc };
    let reports = check::run(d, reader, &q);
    let mut said: BTreeMap<(&str, usize), Vec<(&str, bool)>> = BTreeMap::new();
    for r in &reports {
        for x in &r.refusals {
            if x.line > EACH && x.file.starts_with("front") {
                println!("THE FILE {}:{} {} {}", x.file, x.line, x.name, x.text);
                return false;
            }
            said.entry((x.file, x.line)).or_default().push((x.name, r.pass == "sem"));
        }
    }
    let (mut accepted, mut wrong, mut unread, mut rightly, mut strict) = (0, 0, 0, 0, BTreeMap::<&str, usize>::new());
    let show: usize = std::env::var("SHOW").ok().and_then(|n| n.parse().ok()).unwrap_or(0);
    let mut shown = 0;
    for ((name, text), all) in q.files.iter().zip(&made) {
        for (k, f) in all.iter().enumerate() {
            let line = text.lines().nth(k).unwrap_or("");
            let here = said.get(&(name.as_str(), k + 1));
            let (bad, behind) = judge(f);
            match (here, bad) {
                (None, Some(why)) => {
                    wrong += 1;
                    if wrong <= 5 {
                        println!("ACCEPTED {name}:{}: {why}\n{line}", k + 1);
                    }
                }
                (None, None) => accepted += 1,
                (Some(x), _) if x.iter().any(|x| x.1) => {
                    unread += 1;
                    if unread <= 2 {
                        println!("not read {name}:{} {}: {line}", k + 1, x[0].0);
                    }
                }
                (Some(_), Some(_)) => rightly += 1,
                (Some(_), None) if behind => rightly += 1,
                (Some(x), None) => {
                    *strict.entry(x[0].0).or_default() += 1;
                    shown += 1;
                    if shown <= show {
                        println!("strict {name}:{} {}: {line}", k + 1, x[0].0);
                    }
                }
            }
        }
    }
    let strict: Vec<String> = strict.iter().map(|(n, k)| format!("{n} {k}")).collect();
    println!(
        "{} functions: {accepted} accepted and right, {rightly} refused with a run that shows why, {wrong} accepted and wrong, \
         {unread} not read; refused though every run is right: {}",
        files * EACH,
        strict.join(", ")
    );
    if accepted * 5 < files * EACH {
        println!("front-fuzz: fewer than a fifth accepted and right, the test says little");
    }
    wrong == 0 && unread * 10 < files * EACH && accepted * 5 >= files * EACH
}
