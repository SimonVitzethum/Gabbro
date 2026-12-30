//! Test of the image: the code of a finished image in an image of our own. `rewrap in out kernel args(off:size,…) exits(hex,…)`
use back::nv::image::*;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let d = std::fs::read(&a[1]).unwrap();
    let u = |k: usize, n: usize| d[k..k + n].iter().rev().fold(0u64, |s, b| s << 8 | *b as u64) as usize;
    let (t, n, x) = (u(40, 8), u(60, 2), u(62, 2));
    let s = |k: usize| (u(t + 64 * k, 4), u(t + 64 * k + 24, 8), u(t + 64 * k + 32, 8));
    let ks = a[3..].chunks(3).map(|c| {
        let k = (0..n).find(|k| { let q = s(x).1 + s(*k).0; d[q..].starts_with(format!(".text.{}\0", c[0]).as_bytes()) }).unwrap();
        let args: Vec<(u32, u32)> = c[1].split(',').map(|p| { let (a, b) = p.split_once(':').unwrap(); (a.parse().unwrap(), b.parse().unwrap()) }).collect();
        let l = args.last().unwrap();
        Kernel { name: c[0].clone(), code: d[s(k).1..s(k).1 + s(k).2].to_vec(), regs: 24, frame: 0, size: l.0 + l.1, args, exits: c[2].split(',').map(|e| u32::from_str_radix(e, 16).unwrap()).collect(), meets: false, shared: 0 }
    }).collect::<Vec<_>>();
    std::fs::write(&a[2], image(&ks, &[])).unwrap();
}
