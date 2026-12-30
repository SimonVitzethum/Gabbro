//! The image of a card: an ELF file with one section of code, of constants and of facts for each kernel.
use crate::gir::{Obj, Sp};
use std::collections::HashMap;

pub struct Kernel {
    pub name: String,
    pub code: Vec<u8>,
    /// Registers the code uses, bytes of its frame.
    pub regs: u32, pub frame: u32,
    /// Offset and size of each argument, and of all.
    pub args: Vec<(u32, u32)>, pub size: u32,
    /// Bytes from the start of the code where a lane ends.
    pub exits: Vec<u32>,
    /// Whether the lanes of a group meet.
    pub meets: bool,
    /// Memory of a group, in bytes.
    pub shared: u32,
}

const ARGS: u32 = 0x380;

#[derive(Default)]
struct Names { b: Vec<u8>, at: HashMap<String, u32> }
impl Names {
    fn put(&mut self, n: &str) -> u32 {
        if self.b.is_empty() { self.b.push(0); }
        if n.is_empty() { return 0; }
        *self.at.entry(n.into()).or_insert_with(|| { let k = self.b.len() as u32; self.b.extend(n.as_bytes()); self.b.push(0); k })
    }
}
struct Sec { name: String, ty: u32, flags: u64, body: Vec<u8>, size: u64, link: u32, info: u32, align: u64, each: u64 }
struct Sym { name: String, info: u8, other: u8, sec: u16, at: u64, size: u64 }

fn w(o: &mut Vec<u8>, v: &[u32]) { for x in v { o.extend(x.to_le_bytes()); } }
/// A fact with a body of its own, and one with two bytes.
fn long(o: &mut Vec<u8>, k: u8, v: &[u32]) { o.extend([4, k]); o.extend(((v.len() * 4) as u16).to_le_bytes()); w(o, v); }
fn short(o: &mut Vec<u8>, f: u8, k: u8, v: u16) { o.extend([f, k]); o.extend(v.to_le_bytes()); }

/// The offset of each static object of the memory of the device, and the place of its address in constant bank 4.
pub fn places(objs: &[Obj]) -> Vec<u32> { let mut k = 0; objs.iter().map(|o| if o.sp == Sp::Global { k += 8; k - 8 } else { 0 }).collect() }

pub fn image(ks: &[Kernel], objs: &[Obj]) -> Vec<u8> {
    let globals: Vec<&Obj> = objs.iter().filter(|o| o.sp == Sp::Global).collect();
    let n = ks.len() as u32;
    // Sections in the order of the file: names, symbols, note, facts, code, memory, constants.
    let (sym_at, facts_at) = (3u32, 8u32);
    // The parts that not every image has take no place when they are empty.
    let has = !globals.is_empty() as u32;
    let groups: Vec<u32> = (0..n).filter(|k| ks[*k as usize].shared > 0).collect();
    let c4_at = facts_at + n + 1 + has;
    let text_at = c4_at + has;
    let data_at = text_at + n;
    let c0_at = data_at + has + groups.len() as u32;
    let mut syms = vec![Sym { name: String::new(), info: 0, other: 0, sec: 0, at: 0, size: 0 }];
    for k in 0..n { syms.push(Sym { name: format!(".text.{}", ks[k as usize].name), info: 3, other: 0, sec: (text_at + k) as u16, at: 0, size: 0 }); }
    for k in 0..n { syms.push(Sym { name: format!(".nv.constant0.{}", ks[k as usize].name), info: 3, other: 0, sec: (c0_at + k) as u16, at: 0, size: 0 }); }
    let local = syms.len() as u32;
    let first = local;
    for (k, x) in ks.iter().enumerate() { syms.push(Sym { name: x.name.clone(), info: 0x12, other: 0x10, sec: (text_at + k as u32) as u16, at: 0, size: x.code.len() as u64 }); }
    let first_obj = syms.len() as u32;
    let mut data = vec![];
    for o in &globals {
        data.resize((data.len() as u32).next_multiple_of(o.align.max(8)) as usize, 0);
        syms.push(Sym { name: o.name.clone(), info: 0x11, other: 0, sec: data_at as u16, at: data.len() as u64, size: o.size as u64 });
        let end = data.len() + o.size as usize;
        data.extend(&o.init);
        data.resize(end, 0);
    }
    let mut s = vec![];
    let sec = |name: &str, ty: u32, flags: u64, body: Vec<u8>, link: u32, info: u32, align: u64, each: u64| Sec { name: name.into(), ty, flags, size: body.len() as u64, body, link, info, align, each };
    let (info, i) = (0x7000_0000u32, 0x40u64);
    s.push(sec("", 0, 0, vec![], 0, 0, 0, 0));
    s.push(sec(".shstrtab", 3, 0, vec![], 0, 0, 1, 0));
    s.push(sec(".strtab", 3, 0, vec![], 0, 0, 1, 0));
    let mut names = Names::default();
    let mut b = vec![];
    for y in &syms { w(&mut b, &[names.put(&y.name)]); b.extend([y.info, y.other]); b.extend(y.sec.to_le_bytes()); b.extend(y.at.to_le_bytes()); b.extend(y.size.to_le_bytes()); }
    s.push(sec(".symtab", 2, 0, b, 2, local, 8, 24));
    s[2].size = names.b.len() as u64; s[2].body = names.b;
    // Who made the image. The driver reads it without asking whether it is there.
    let mut text = Names::default();
    text.put("");
    let at: Vec<u32> = ["gab", "Gabbro, release 1.0, V1.0.0", "Build gabbro", "-arch sm_120 "].iter().map(|x| { if text.b.is_empty() { text.b.push(0); } text.put(x) }).collect();
    text.b.resize(text.b.len().next_multiple_of(4), 0);
    let mut b = vec![];
    w(&mut b, &[12, 24 + text.b.len() as u32, 2000]); b.extend(b"NVIDIA Corp\0"); w(&mut b, &[2, 0, at[0], at[1], at[2], at[3]]); b.extend(&text.b);
    s.push(sec(".note.nv.tkinfo", 7, 0x100_0000, b, 0, 0, 4, 0));
    let mut b = vec![];
    w(&mut b, &[12, 8, 1000]); b.extend(b"NVIDIA Corp\0"); b.extend([2, 0, 0x5a, 0]); w(&mut b, &[0x87]);
    s.push(sec(".note.nv.cuinfo", 7, 0x100_0040, b, sym_at + 1, facts_at, 4, 0));
    let mut b = vec![];
    for (k, x) in ks.iter().enumerate() { let y = first + k as u32; long(&mut b, 0x2f, &[y, x.regs]); long(&mut b, 0x11, &[y, x.frame]); long(&mut b, 0x12, &[y, x.frame]); }
    s.push(sec(".nv.info", info, 0, b, sym_at, 0, 4, 0));
    let b = vec![2, 9, 0, 0, 2, 0xc, 0, 0, 2, 2, 2, 0, 3, 0xd, 1, 1, 3, 7, 1, 1, 2, 3, 0, 0, 4, 0xb, 8, 0, 0x50, 0, 0, 0, 0, 0, 0, 0, 3, 0xe, 0x40, 4];
    s.push(sec(".nv.compat", 0x7000_0086, 0, b, 0, 0, 4, 0));
    for (k, x) in ks.iter().enumerate() {
        let mut b = vec![];
        long(&mut b, 0x66, &[3]);
        long(&mut b, 0x37, &[0x87]);
        for (j, (at, size)) in x.args.iter().enumerate().rev() { long(&mut b, 0x17, &[0, j as u32 | at << 16, size << 18 | 0x1f000]); }
        short(&mut b, 3, 0x50, 0);
        short(&mut b, 3, 0x1b, 0xff);
        if x.meets { short(&mut b, 2, 0x4c, 1); }
        short(&mut b, 3, 0x5f, 0x101);
        short(&mut b, 2, 0x4a, 0);
        long(&mut b, 0x1c, &x.exits);
        short(&mut b, 3, 0x19, x.size as u16);
        long(&mut b, 0x0a, &[n + 1 + k as u32, 0x80 | 3 << 8 | x.size << 16 | 0x300]);
        let l = b.len(); b[l - 4..].copy_from_slice(&(ARGS | x.size << 16).to_le_bytes());
        long(&mut b, 0x36, &[0x20]);
        short(&mut b, 3, 0x6b, 1);
        short(&mut b, 2, 0x6d, 0);
        s.push(sec(&format!(".nv.info.{}", x.name), info, i, b, sym_at, text_at + k as u32, 4, 0));
    }
    let mut b = vec![];
    w(&mut b, &[0, !0, 0, !1, 0, !2, 0, !3]);
    s.push(sec(".nv.callgraph", 0x7000_0001, 0, b, sym_at, 0, 4, 8));
    if has == 1 {
        let mut b = vec![];
        for k in 0..globals.len() { b.extend((8 * k as u64).to_le_bytes()); b.extend((((first_obj as u64 + k as u64) << 32) | 2).to_le_bytes()); b.extend(0u64.to_le_bytes()); }
        s.push(sec(".rela.nv.constant4", 4, i, b, sym_at, c4_at, 8, 24));
        s.push(sec(".nv.constant4", 1, 2, vec![0; 8 * globals.len()], 0, 0, 8, 0));
    }
    for (k, x) in ks.iter().enumerate() { s.push(sec(&format!(".text.{}", x.name), 1, 6, x.code.clone(), sym_at, first + k as u32, 128, 0)); }
    if has == 1 { s.push(sec(".nv.global.init", 1, 3, data, 0, 0, 8, 0)); }
    for k in groups { let x = &ks[k as usize]; let mut c = sec(&format!(".nv.shared.{}", x.name), 8, 3 | i, vec![], 0, text_at + k, 16, 0); c.size = x.shared as u64; s.push(c); }
    for (k, x) in ks.iter().enumerate() { s.push(sec(&format!(".nv.constant0.{}", x.name), 1, 2 | i, vec![0; (ARGS + x.size) as usize], 0, text_at + k as u32, 4, 0)); }
    debug_assert_eq!(s.len() as u32, c0_at + n);
    let mut names = Names::default();
    let at: Vec<u32> = s.iter().map(|x| names.put(&x.name)).collect();
    s[1].size = names.b.len() as u64; s[1].body = names.b;
    // The file.
    let mut o = vec![0u8; 64];
    let mut off = vec![];
    for x in &s { o.resize(o.len().next_multiple_of(x.align.max(1) as usize), 0); off.push(o.len() as u64); o.extend(&x.body); }
    o.resize(o.len().next_multiple_of(8), 0);
    let table = o.len() as u64;
    for (k, x) in s.iter().enumerate() { w(&mut o, &[at[k], x.ty]); for v in [x.flags, 0, off[k], x.size] { o.extend(v.to_le_bytes()); } w(&mut o, &[x.link, x.info]); for v in [x.align, x.each] { o.extend(v.to_le_bytes()); } }
    let mut h = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0x41, 8, 0, 0, 0, 0, 0, 0, 0, 2, 0, 190, 0];
    w(&mut h, &[1]);
    for v in [0u64, 0, table] { h.extend(v.to_le_bytes()); }
    w(&mut h, &[0x600_7802]);
    for v in [64u16, 56, 0, 64, s.len() as u16, 1] { h.extend(v.to_le_bytes()); }
    o[..64].copy_from_slice(&h);
    o
}
