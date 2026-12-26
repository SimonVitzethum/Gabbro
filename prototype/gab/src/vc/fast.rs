//! Tables of terms: a hash that multiplies instead of the one against chosen keys. No result depends on their order.
use std::hash::{BuildHasherDefault, Hasher};
#[derive(Default)]
pub struct Fast(u64);
impl Fast {
    fn put(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}
impl Hasher for Fast {
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            self.put(u64::from_le_bytes(w));
        }
    }
    fn write_u8(&mut self, x: u8) {
        self.put(x as u64)
    }
    fn write_u32(&mut self, x: u32) {
        self.put(x as u64)
    }
    fn write_u64(&mut self, x: u64) {
        self.put(x)
    }
    fn write_usize(&mut self, x: usize) {
        self.put(x as u64)
    }
    fn finish(&self) -> u64 {
        // the table looks at the low and at the highest bits
        self.0.rotate_left(26)
    }
}
pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Fast>>;
pub type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Fast>>;
