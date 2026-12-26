//! Tests of what the search and the checker of certificates share and of the checker itself, by computed values.
mod steps;
mod terms;
mod world;

use super::cert::Proof;
use crate::base::rng::Rng;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;

/// How often the search for values that break a clause starts anew.
const STARTS: usize = 12;

#[derive(Default)]
struct Row {
    tried: usize,
    /// The checker lets it pass.
    passed: usize,
    /// Of these, those that state another clause than before.
    moved: usize,
    /// Values were found that break it.
    broken: usize,
    /// Some that pass.
    shown: Vec<String>,
}

#[derive(Default)]
pub struct Tally {
    rows: BTreeMap<(String, &'static str), Row>,
    wrong: Vec<String>,
}

/// Not 0 while certificates are looked at: the seed, to which each adds its own text.
static SEED: AtomicU64 = AtomicU64::new(0);
static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

/// Whether certificates are being looked at: the store of answers must then stay off,
/// because it would stand in for proofs nobody here has seen.
pub fn active() -> bool {
    SEED.load(Relaxed) != 0
}

/// Called with each certificate before it is checked.
pub fn certificate(p: &Proof) {
    let seed = SEED.load(Relaxed);
    if seed == 0 {
        return;
    }
    let mut mine = Tally::default();
    let mut h = std::hash::DefaultHasher::new();
    p.steps.iter().for_each(|s| s.0.hash(&mut h));
    let mut rng = Rng(seed ^ h.finish());
    steps::audit(p, &mut rng, &mut mine);
    let mut all = TALLY.lock().expect("the tally");
    let all = all.get_or_insert_with(Tally::default);
    all.wrong.extend(mine.wrong);
    for (k, r) in mine.rows {
        let e = all.rows.entry(k).or_default();
        (e.tried, e.passed) = (e.tried + r.tried, e.passed + r.passed);
        (e.moved, e.broken) = (e.moved + r.moved, e.broken + r.broken);
        e.shown.extend(r.shown);
        e.shown.truncate(3);
    }
}

fn show(t: &Tally) -> bool {
    println!("{:10} {:30} {:>7} {:>7} {:>9} {:>7}", "step", "change", "tried", "passed", "of others", "broken");
    for ((kind, how), r) in &t.rows {
        println!("{kind:10} {how:30} {:>7} {:>7} {:>9} {:>7}", r.tried, r.passed, r.moved, r.broken);
        r.shown.iter().filter(|_| std::env::var("SHOW").is_ok()).for_each(|s| println!("        {s}"));
    }
    t.wrong.iter().take(40).for_each(|w| println!("WRONG {w}"));
    let sum = |f: fn(&Row) -> usize| t.rows.values().map(f).sum::<usize>();
    let (tried, passed) = (sum(|r| r.tried), sum(|r| r.passed));
    println!("certificates: {tried} steps, {passed} pass, {} of them false", t.wrong.len());
    t.wrong.is_empty()
}

/// The terms and words first, then the certificates of whatever `questions` asks.
pub fn run(seed: u64, questions: impl FnOnce()) -> bool {
    let terms = terms::run(seed);
    SEED.store(seed | 1, Relaxed);
    questions();
    SEED.store(0, Relaxed);
    let t = TALLY.lock().expect("the tally").take().unwrap_or_default();
    show(&t) && terms
}
