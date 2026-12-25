//! `QLOG=prof`: samples where the program is, each millisecond of computing, for `prof.sh` and `who.sh` (x86-64, glibc).
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
const MAX: usize = 1 << 20;
static N: AtomicUsize = AtomicUsize::new(0);
static AT: [AtomicUsize; MAX] = [const { AtomicUsize::new(0) }; MAX];
extern "C" {
    fn setitimer(which: i32, new: *const [i64; 4], old: *mut [i64; 4]) -> i32;
    fn dladdr(a: usize, i: *mut [usize; 4]) -> i32;
    fn sigaction(sig: i32, act: *const [usize; 19], old: *mut [usize; 19]) -> i32;
}
extern "C" fn hit(_: i32, _: usize, ctx: *const u8) {
    let rip = unsafe { *(ctx.add(168) as *const usize) };
    let i = N.fetch_add(1, Relaxed);
    if i < MAX {
        AT[i].store(rip, Relaxed);
    }
}
pub fn start() {
    let mut a = [0usize; 19];
    a[0] = hit as usize;
    a[17] = 0x1000_0004; // glibc: flags behind a mask of 128 bytes
    let t = [0i64, 1000, 0, 1000];
    unsafe {
        sigaction(27, &a, std::ptr::null_mut());
        setitimer(2, &t, std::ptr::null_mut());
    }
}
pub fn show() {
    unsafe { setitimer(2, &[0; 4], std::ptr::null_mut()) };
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    let exe = std::env::current_exe().unwrap();
    let base = maps.lines().find(|l| l.ends_with(exe.to_str().unwrap())).unwrap();
    let base = usize::from_str_radix(base.split('-').next().unwrap(), 16).unwrap();
    let mut names = std::collections::BTreeMap::new();
    for a in AT.iter().take(N.load(Relaxed)) {
        let a = a.load(Relaxed);
        if a.wrapping_sub(base) >> 32 != 0 {
            let mut d = [0usize; 4];
            unsafe { dladdr(a, &mut d) };
            let n = if d[2] == 0 { "?".into() } else { unsafe { std::ffi::CStr::from_ptr(d[2] as _) }.to_string_lossy().to_string() };
            *names.entry(n).or_insert(0) += 1;
        }
    }
    eprintln!("outside {names:?}");
    let out: String = (0..N.load(Relaxed).min(MAX)).map(|i| format!("{:#x}\n", AT[i].load(Relaxed).wrapping_sub(base))).collect();
    std::fs::write("../prof.txt", out).unwrap();
}
