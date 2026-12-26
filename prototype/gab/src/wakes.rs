//! The wake-ups of `lock_when` (section 11.2): every order of steps of a few contexts. Nobody sleeps while its condition
//! holds and nobody is on the way to tell it, also when some give up at any moment.

use crate::base::work;
use std::collections::HashSet;

const CONTEXTS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum At {
    /// Before the lock, for the first time or woken.
    Before,
    Inside,
    /// Asleep in the list; `seen` is false from the next change on.
    Asleep { seen: bool, woken: bool },
    /// Its time is over: it takes the lock once more to leave the list.
    GivesUp { seen: bool },
    Done,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    Stated,
    /// Who gives up wakes nobody.
    Silent,
    /// Who looked in vain wakes nobody.
    Alone,
}

/// What a context does: wait for a value, then set one. A value of 3 stands for "whatever it is" and "leave it".
#[derive(Clone, Copy)]
struct Task {
    waits_for: u8,
    sets: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct State {
    value: u8,
    held: Option<usize>,
    at: [At; CONTEXTS],
}

/// The last step under the lock: the first in the list that has not seen the newest change is woken, if it is not yet.
fn wake_first(s: &mut State) {
    for a in &mut s.at {
        match a {
            At::Asleep { seen: false, woken } => {
                *woken = true;
                return;
            }
            At::Asleep { .. } | At::Before | At::Inside | At::GivesUp { .. } | At::Done => {}
        }
    }
}

fn next(s: &State, i: usize, t: Task, way: Way) -> Vec<State> {
    let mut all = vec![];
    let mut n = *s;
    match s.at[i] {
        At::Before if s.held.is_none() => {
            n.held = Some(i);
            n.at[i] = At::Inside;
            all.push(n);
        }
        At::Inside => {
            n.held = None;
            if t.waits_for == 3 || s.value == t.waits_for {
                n.at[i] = At::Done;
                if t.sets != 3 {
                    n.value = t.sets;
                    for a in &mut n.at {
                        if let At::Asleep { seen, .. } | At::GivesUp { seen } = a { *seen = false; }
                    }
                }
                wake_first(&mut n);
            } else {
                n.at[i] = At::Asleep { seen: true, woken: false };
                if way != Way::Alone { wake_first(&mut n); }
            }
            all.push(n);
        }
        At::Asleep { seen, woken } => {
            if woken {
                n.at[i] = At::Before;
                all.push(n);
            }
            n.at[i] = At::GivesUp { seen };
            all.push(n);
        }
        At::GivesUp { .. } if s.held.is_none() => {
            n.at[i] = At::Done;
            if way != Way::Silent { wake_first(&mut n); }
            all.push(n);
        }
        At::Before | At::GivesUp { .. } | At::Done => {}
    }
    all
}

/// States, and those in which somebody sleeps although its condition holds and nobody will come.
fn walk(tasks: &[Task; CONTEXTS], way: Way) -> (u64, u64) {
    let first = State { value: 0, held: None, at: [At::Before; CONTEXTS] };
    let (mut seen, mut open, mut lost) = (HashSet::from([first]), vec![first], 0);
    while let Some(s) = open.pop() {
        let quiet = s.at.iter().all(|a| matches!(a, At::Done | At::Asleep { woken: false, .. }));
        let waits = |i: usize| matches!(s.at[i], At::Asleep { .. }) && s.value == tasks[i].waits_for;
        lost += u64::from(quiet && (0..CONTEXTS).any(waits));
        for (i, t) in tasks.iter().enumerate() {
            for n in next(&s, i, *t, way) {
                if seen.insert(n) { open.push(n); }
            }
        }
    }
    (seen.len() as u64, lost)
}

pub fn run() -> bool {
    let kinds: Vec<Task> = (0..16).map(|k| Task { waits_for: k / 4, sets: k % 4 }).collect();
    let cases: Vec<usize> = (0..kinds.len().pow(CONTEXTS as u32)).collect();
    let all = work::each(cases, |c| {
        let tasks = std::array::from_fn(|i| kinds[c / 16usize.pow(i as u32) % 16]);
        let (n, lost) = walk(&tasks, Way::Stated);
        [n, lost, walk(&tasks, Way::Silent).1, walk(&tasks, Way::Alone).1]
    });
    let sum = |i: usize| all.iter().map(|x| x[i]).sum::<u64>();
    println!("wake-ups of lock_when: {} programs, {} states, {} with a lost wake-up; {} if who gives up is silent, {} if who \
        looks in vain is", all.len(), sum(0), sum(1), sum(2), sum(3));
    sum(1) == 0 && sum(2) > 0 && sum(3) > 0
}
