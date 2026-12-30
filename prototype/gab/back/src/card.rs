//! Starts one kernel of an image on the card, over the interface of the driver.
use std::ffi::{c_char, c_int, c_void, CString};
extern "C" { fn dlopen(f: *const c_char, flag: c_int) -> *mut c_void; fn dlsym(h: *mut c_void, n: *const c_char) -> *mut c_void; }
type P = *mut c_void;

/// The image with the longest wait after each instruction, and each of them waits for all signals. What it computes
/// may not differ: where it does, a wait is missing.
pub fn slow(mut d: Vec<u8>) -> Vec<u8> {
    let w = |d: &[u8], a: usize, n: usize| { let mut x = [0; 8]; x[..n].copy_from_slice(&d[a..a + n]); u64::from_le_bytes(x) as usize };
    let (heads, n) = (w(&d, 40, 8), w(&d, 60, 2));
    let names = w(&d, heads + 64 * w(&d, 62, 2) + 24, 8);
    for k in 0..n {
        let h = heads + 64 * k;
        let name = names + w(&d, h, 4);
        if !d[name..].starts_with(b".text") { continue; }
        let (from, size) = (w(&d, h + 24, 8), w(&d, h + 32, 8));
        for i in (from..from + size).step_by(16) { let x = w(&d, i + 8, 8) as u64 & !(1 << 45) | 15 << 41 | 63 << 52; d[i + 8..i + 16].copy_from_slice(&x.to_le_bytes()); }
    }
    d
}

/// The bytes of the buffers after the kernel `name` ran with them, and with `values` behind their addresses.
pub fn launch(mut image: Vec<u8>, name: &str, buffers: &[Vec<u8>], values: &[u8], groups: u32, group: [u32; 3]) -> Result<Vec<Vec<u8>>, String> {
    let c = |s: &str| CString::new(s).unwrap();
    unsafe {
        let h = dlopen(c("libcuda.so.1").as_ptr(), 1);
        if h.is_null() { return Err("no card here".into()); }
        macro_rules! cu { ($n:literal($($t:ty),*) $($a:expr),*) => {{
            let p = dlsym(h, c($n).as_ptr());
            if p.is_null() { return Err(format!("no {}", $n)); }
            let f: unsafe extern "C" fn($($t),*) -> c_int = std::mem::transmute(p);
            match f($($a),*) { 0 => {} e => return Err(format!("{}: error {e}", $n)) }
        }} }
        let (mut dev, mut ctx, mut module, mut fun): (c_int, P, P, P) = (0, std::ptr::null_mut(), std::ptr::null_mut(), std::ptr::null_mut());
        cu!("cuInit"(u32) 0);
        cu!("cuDeviceGet"(*mut c_int, c_int) &mut dev, 0);
        cu!("cuDevicePrimaryCtxRetain"(*mut P, c_int) &mut ctx, dev);
        cu!("cuCtxSetCurrent"(P) ctx);
        image.push(0);
        cu!("cuModuleLoadData"(*mut P, *const u8) &mut module, image.as_ptr());
        cu!("cuModuleGetFunction"(*mut P, P, *const c_char) &mut fun, module, c(name).as_ptr());
        let mut args: Vec<u8> = vec![];
        let mut at = vec![];
        for b in buffers {
            let mut p = 0u64;
            cu!("cuMemAlloc_v2"(*mut u64, usize) &mut p, b.len());
            cu!("cuMemcpyHtoD_v2"(u64, *const u8, usize) p, b.as_ptr(), b.len());
            args.extend(p.to_le_bytes());
            at.push(p);
        }
        args.extend(values);
        let mut size = args.len();
        // CU_LAUNCH_PARAM_BUFFER_POINTER, CU_LAUNCH_PARAM_BUFFER_SIZE, the end.
        let mut extra: [P; 5] = [1 as P, args.as_mut_ptr() as P, 2 as P, &mut size as *mut usize as P, std::ptr::null_mut()];
        cu!("cuLaunchKernel"(P, u32, u32, u32, u32, u32, u32, u32, P, *mut P, *mut P) fun, groups, 1, 1, group[0], group[1], group[2], 0, std::ptr::null_mut(), std::ptr::null_mut(), extra.as_mut_ptr());
        cu!("cuCtxSynchronize"() );
        let mut out = vec![];
        for (b, p) in buffers.iter().zip(at) { let mut o = vec![0u8; b.len()]; cu!("cuMemcpyDtoH_v2"(*mut u8, u64, usize) o.as_mut_ptr(), p, b.len()); out.push(o); }
        Ok(out)
    }
}
