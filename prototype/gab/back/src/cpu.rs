//! Runs the bytes that selfc writes for x86-64, one lane after another, each group behind the one before.
use crate::gir::Gir;
use std::arch::asm;

extern "C" {
    fn mmap(at: *mut u8, n: usize, may: i32, how: i32, file: i32, off: i64) -> *mut u8;
    fn mprotect(at: *mut u8, n: usize, may: i32) -> i32;
}
const PAGE: usize = 4096;

/// Memory with `b` in it that ends where nothing is mapped, so that a step beyond it stops the program.
struct Guarded { at: *mut u8, n: usize }
impl Guarded {
    fn new(b: &[u8], may: i32) -> Guarded {
        let n = b.len().next_multiple_of(PAGE).max(PAGE);
        unsafe {
            let p = mmap(std::ptr::null_mut(), n + PAGE, 3, 0x22, -1, 0);
            assert!(p as isize != -1, "no memory");
            let at = p.add(if may & 4 != 0 { 0 } else { n - b.len().next_multiple_of(64) });
            std::ptr::copy_nonoverlapping(b.as_ptr(), at, b.len());
            assert!(mprotect(p.add(n), PAGE, 0) == 0 && mprotect(p, n, may) == 0);
            Guarded { at, n: b.len() }
        }
    }
    fn bytes(&self) -> Vec<u8> { unsafe { std::slice::from_raw_parts(self.at, self.n) }.to_vec() }
}

/// What a lane is told of itself, as the code reads it.
#[repr(C)]
struct Lane { place: [u32; 3], group: [u32; 3], groups: [u32; 3], in_subgroup: u32, subgroup: u32, lower: u32, objects: *const u64 }

/// Calls `code` and looks whether it leaves what a function has to leave.
fn call(code: *const u8, args: *const u8, lane: *const Lane) -> Result<(), String> {
    const S: [u64; 3] = [0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_aaaa_bbbb_cccc];
    let (mut r12, mut r13, mut r14, mut r15, other): (u64, u64, u64, u64, u64) = (S[0], S[1], S[2], code as u64, 0);
    let (mut o, mut mode) = (other, 0u32);
    unsafe {
        asm!("push rbx", "push rbp", "mov rbx, r12", "mov rbp, r13", "call r15", "xor rbx, r12", "xor rbp, r13", "or rbx, rbp", "mov rax, rbx", "pop rbp", "pop rbx",
            in("rdi") args, in("rsi") lane, inout("r12") r12, inout("r13") r13, inout("r14") r14, inout("r15") r15, lateout("rax") o, clobber_abi("sysv64"));
        asm!("stmxcsr [{}]", in(reg) &mut mode);
    }
    if (o, r12, r13, r14, r15) != (0, S[0], S[1], S[2], code as u64) { return Err("a register of the caller is lost".into()); }
    if mode & !0x3f != 0x1f80 { return Err(format!("the rounding stays {mode:#x}")); }
    Ok(())
}

pub fn launch(code: &[u8], g: &Gir, buffers: Vec<Vec<u8>>, values: &[u8], groups: u32) -> Result<Vec<Vec<u8>>, String> {
    let code = Guarded::new(code, 5);
    let b: Vec<Guarded> = buffers.iter().map(|b| Guarded::new(b, 3)).collect();
    let mut args: Vec<u8> = b.iter().flat_map(|b| (b.at as u64).to_le_bytes()).collect();
    args.extend(values);
    let args = Guarded::new(&args, 1);
    let [x, y, z] = g.group;
    for group in 0..groups {
        let o: Vec<Guarded> = g.obj.iter().map(|o| Guarded::new(&vec![0; o.size as usize], 3)).collect();
        let mut objects = [0u64; 8];
        for (k, o) in o.iter().enumerate() { objects[k] = o.at as u64; }
        for k in 0..x * y * z {
            let l = Lane { place: [k % x, k / x % y, k / x / y], group: [group, 0, 0], groups: [groups, 1, 1], in_subgroup: k % 32, subgroup: k / 32, lower: (1 << (k % 32)) - 1, objects: objects.as_ptr() };
            call(code.at, args.at, &l)?;
        }
    }
    Ok(b.iter().map(Guarded::bytes).collect())
}
