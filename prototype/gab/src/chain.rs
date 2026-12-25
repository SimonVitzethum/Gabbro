//! Chains of lock holders under fixed priorities (section 16.5): every small schedule of four threads and three locks.
//! While a thread waits, one of a lower priority runs only if the chain of holders leads to it.

use crate::base::work;

const THREADS: usize = 4;
const LOCKS: usize = 3;

struct Case {
    base: [u8; THREADS],
    /// The locks a thread takes, in the order of their numbers, one inside the other.
    takes: [u8; THREADS],
    arrives: [u32; THREADS],
}

struct Run {
    level: [u8; THREADS],
    owner: [Option<usize>; LOCKS],
    waits: [Option<usize>; THREADS],
    /// Places in the script: takes, one step of work, releases.
    at: [usize; THREADS],
    turn: [u32; THREADS],
}

impl Run {
    /// Gives the level of `t` to the holder of `lock`; `whole` also to those behind it.
    fn inherit(&mut self, t: usize, lock: usize, whole: bool) {
        let mut next = self.owner[lock];
        while let Some(h) = next {
            self.level[h] = self.level[h].max(self.level[t]);
            next = if whole { self.waits[h].and_then(|l| self.owner[l]) } else { None };
        }
    }
    fn release(&mut self, c: &Case, t: usize, lock: usize) {
        let waiting = |r: &Run, l: usize| (0..THREADS).filter(|x| r.waits[*x] == Some(l)).collect::<Vec<_>>();
        let next = waiting(self, lock).into_iter().max_by_key(|x| (self.level[*x], std::cmp::Reverse(self.turn[*x])));
        self.owner[lock] = next;
        if let Some(n) = next {
            self.waits[n] = None;
        }
        let kept = (0..LOCKS).filter(|l| self.owner[*l] == Some(t)).flat_map(|l| waiting(self, l));
        self.level[t] = kept.map(|x| self.level[x]).max().unwrap_or(0).max(c.base[t]);
    }
    /// Does a chain of holders lead from `t` to `to`?
    fn reaches(&self, mut t: usize, to: usize) -> bool {
        while let Some(h) = self.waits[t].and_then(|l| self.owner[l]) {
            if h == to {
                return true;
            }
            t = h;
        }
        false
    }
}

/// Runs the case; false if a thread waits for one that no chain leads to and that is below it.
fn holds(c: &Case, whole: bool) -> bool {
    let list = |t: usize| (0..LOCKS).filter(|l| c.takes[t] >> l & 1 == 1).collect::<Vec<_>>();
    let mut r = Run { level: c.base, owner: [None; LOCKS], waits: [None; THREADS], at: [0; THREADS], turn: c.arrives };
    for now in 0.. {
        let done = |r: &Run, t: usize| r.at[t] > 2 * list(t).len();
        if (0..THREADS).all(|t| done(&r, t)) {
            return true;
        }
        let here = |r: &Run, t: usize| c.arrives[t] <= now && !done(r, t);
        let ready = (0..THREADS).filter(|t| here(&r, *t) && r.waits[*t].is_none());
        let Some(t) = ready.max_by_key(|t| (r.level[*t], std::cmp::Reverse(r.turn[*t]))) else {
            assert!((0..THREADS).any(|t| c.arrives[t] > now), "all wait");
            continue;
        };
        let above = |h: usize| r.waits[h].is_some() && c.base[h] > c.base[t] && !r.reaches(h, t);
        // Who is on a chain itself may run for a third one of at least the same level.
        let for_other = |h: usize| (0..THREADS).any(|x| c.base[x] >= c.base[h] && r.reaches(x, t));
        if (0..THREADS).any(|h| above(h) && !for_other(h)) {
            return false;
        }
        let (own, n) = (list(t), r.at[t]);
        if n < own.len() {
            if r.owner[own[n]].is_some() {
                r.waits[t] = Some(own[n]);
                r.inherit(t, own[n], whole);
            } else {
                r.owner[own[n]] = Some(t);
            }
        } else if n > own.len() {
            r.release(c, t, own[2 * own.len() - n]);
        }
        r.at[t] += 1;
    }
    unreachable!()
}

pub fn run() -> bool {
    let digits = |mut n: u32, base: u32| std::array::from_fn::<u32, THREADS, _>(|_| (n % base, n /= base).0);
    // the threads in the order of their priorities, since their numbers mean nothing
    let bases = (0..256).map(|p| digits(p, 4).map(|x| x as u8 + 1)).filter(|b| b.is_sorted());
    let each = |base: [u8; THREADS]| {
        let mut n = [0u64; 3];
        for (l, a) in (0..4096).flat_map(|l| (0..256).map(move |a| (l, a))) {
            let c = Case { base, takes: digits(l, 8).map(|x| x as u8), arrives: digits(a, 4).map(|x| 2 * x) };
            let broken = [true, false].map(|whole| u64::from(!holds(&c, whole)));
            n = [n[0] + 1, n[1] + broken[0], n[2] + broken[1]];
        }
        n
    };
    let n = work::each(bases.collect(), each).into_iter().fold([0; 3], |a, b| [a[0] + b[0], a[1] + b[1], a[2] + b[2]]);
    println!("chains of holders: {} schedules; {} broken with the whole chain, {} with the first alone", n[0], n[1], n[2]);
    n[1] == 0 && n[2] > 0
}
