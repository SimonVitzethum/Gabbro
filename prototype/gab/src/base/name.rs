//! Names are kept once for the whole run: comparing two is cheap, and they can stand in patterns.
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

pub type Name = &'static str;

pub fn name(s: &str) -> Name {
    static ALL: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut all = ALL.get_or_init(Default::default).lock().unwrap();
    if let Some(n) = all.get(s) {
        return n;
    }
    let n: Name = Box::leak(s.to_string().into_boxed_str());
    all.insert(n);
    n
}
