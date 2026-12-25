//! Work in parallel: every job once, the results in the order of the jobs.
use std::sync::Mutex;

pub const THREADS: usize = 14;
/// The passes descend into deep trees.
const STACK: usize = 256 << 20;

pub fn each<J: Send, R: Send>(jobs: Vec<J>, f: impl Fn(J) -> R + Sync) -> Vec<R> {
    each_of(THREADS, jobs, f)
}
/// The same with at most so many at a time, for jobs that need much memory.
pub fn each_of<J: Send, R: Send>(threads: usize, jobs: Vec<J>, f: impl Fn(J) -> R + Sync) -> Vec<R> {
    let n = jobs.len();
    let jobs = Mutex::new(jobs.into_iter().enumerate());
    let done = Mutex::new(Vec::with_capacity(n));
    let work = || loop {
        let next = jobs.lock().expect("the jobs").next();
        let Some((i, job)) = next else { return };
        let r = f(job);
        done.lock().expect("the results").push((i, r));
    };
    std::thread::scope(|scope| {
        for _ in 0..threads.min(n) {
            std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work).expect("a thread");
        }
    });
    let mut done = done.into_inner().expect("the results");
    done.sort_by_key(|r| r.0);
    done.into_iter().map(|r| r.1).collect()
}
