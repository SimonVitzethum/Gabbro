//! Checker mutation by site: with the `mutate` cargo feature, one refusal place can be
//! switched off by `GAB_MUTE=<id>` (or `set_mute` in-process). The normal binary ignores
//! the variable: `is_muted` is false without the feature. Site ids come from the generated
//! table in `mutate_sites.rs` (see `mutate_gen.py` beside this folder's Cargo.toml).
use std::sync::{Mutex, OnceLock};
use std::sync::atomic::{AtomicU32, Ordering};

pub struct Site {
    pub id: u32,
    pub file: &'static str,
    pub line: u32,
    pub code: &'static str,
    pub area: &'static str,
}

include!("mutate_sites.rs");

static CUR: AtomicU32 = AtomicU32::new(0); // stored id+1, 0 = none
static ENV_INIT: OnceLock<()> = OnceLock::new();
static FIRED: Mutex<Vec<u32>> = Mutex::new(Vec::new());

fn init_env() {
    ENV_INIT.get_or_init(|| {
        if let Ok(v) = std::env::var("GAB_MUTE") {
            if let Ok(n) = v.parse::<u32>() {
                CUR.store(n + 1, Ordering::Relaxed);
            }
        }
    });
}

/// Switch one site off (0 switches none back on). In-process use by `mutate-check`.
pub fn set_mute(id: u32) {
    init_env();
    CUR.store(id + 1, Ordering::Relaxed);
}

pub fn is_muted(id: u32) -> bool {
    #[cfg(feature = "mutate")]
    {
        if id == 0 {
            return false;
        }
        init_env();
        CUR.load(Ordering::Relaxed).saturating_sub(1) == id
    }
    #[cfg(not(feature = "mutate"))]
    {
        let _ = id;
        false
    }
}

/// The id of the refusal place at a checker source location, 0 when unlisted.
pub fn site_at(file: &str, line: u32) -> u32 {
    let lo = SITES.partition_point(|s| (s.file, s.line) < (file, line));
    match SITES.get(lo) {
        Some(s) if s.file == file && s.line == line => {
            note_fired(s.id);
            s.id
        }
        _ => 0,
    }
}

/// The id of a vc refusal place by its code (several codes share one push line).
pub fn site_for_vc(code: &str) -> u32 {
    let mut found = 0;
    for s in SITES.iter() {
        if s.area == "vc" && s.code == code {
            found = s.id;
        }
    }
    if found != 0 {
        note_fired(found);
    }
    found
}

fn note_fired(id: u32) {
    #[cfg(feature = "mutate")]
    if let Ok(mut v) = FIRED.lock() {
        if !v.contains(&id) {
            v.push(id);
        }
    }
    #[cfg(not(feature = "mutate"))]
    let _ = id;
}

/// Sites fired since the last clear (feature `mutate` only; empty otherwise).
pub fn take_fired() -> Vec<u32> {
    #[cfg(feature = "mutate")]
    {
        if let Ok(mut v) = FIRED.lock() {
            return std::mem::take(&mut *v);
        }
    }
    vec![]
}
