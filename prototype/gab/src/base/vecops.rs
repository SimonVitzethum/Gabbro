//! Vector lanes over i64 slices, and SHA-256 by the SHA-NI instructions where the CPU has them.
//!
//! Every function here is safe and has the same answer on every path: the scalar one is the definition,
//! the AVX2 one computes wrapping lane results bit for bit as the scalar. `GAB_SCALAR=1` in the
//! environment forces the scalar path. Feature tests run once. All `unsafe` is in this module.
use std::sync::OnceLock;

fn forced_scalar() -> bool {
    static V: OnceLock<bool> = OnceLock::new();
    *V.get_or_init(|| std::env::var("GAB_SCALAR").is_ok_and(|v| v == "1"))
}
fn has_avx2() -> bool {
    static V: OnceLock<bool> = OnceLock::new();
    *V.get_or_init(|| {
        if forced_scalar() {
            return false;
        }
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::is_x86_feature_detected!("avx2")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    })
}
fn has_sha() -> bool {
    static V: OnceLock<bool> = OnceLock::new();
    *V.get_or_init(|| {
        if forced_scalar() {
            return false;
        }
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("ssse3")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    })
}
/// Whether the AVX2 path is in use (for tests and reports).
pub fn avx2() -> bool {
    has_avx2()
}
/// Whether the SHA-NI path is in use.
pub fn sha_ni() -> bool {
    has_sha()
}

/// dst[i] = k * src[i], wrapping. The slices have the same length.
pub fn scale_i64(dst: &mut [i64], src: &[i64], k: i64) {
    assert_eq!(dst.len(), src.len());
    if k == 1 {
        dst.copy_from_slice(src);
        return;
    }
    if k == 0 {
        dst.fill(0);
        return;
    }
    if k == -1 {
        neg_i64(dst, src);
        return;
    }
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        let n = dst.len() / 4 * 4;
        // SAFETY: AVX2 was detected; n is a multiple of four within both slices.
        unsafe { scale4(&mut dst[..n], &src[..n], k) };
        for i in n..dst.len() {
            dst[i] = src[i].wrapping_mul(k);
        }
        return;
    }
    for i in 0..dst.len() {
        dst[i] = src[i].wrapping_mul(k);
    }
}

/// dst[i] = -src[i], wrapping (so i64::MIN stays itself).
pub fn neg_i64(dst: &mut [i64], src: &[i64]) {
    assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        let n = dst.len() / 4 * 4;
        // SAFETY: AVX2 was detected; n is a multiple of four within both slices.
        unsafe { neg4(&mut dst[..n], &src[..n]) };
        for i in n..dst.len() {
            dst[i] = src[i].wrapping_neg();
        }
        return;
    }
    for i in 0..dst.len() {
        dst[i] = src[i].wrapping_neg();
    }
}

/// dst[i] = a[i] * b[i], wrapping.
pub fn mul_i64(dst: &mut [i64], a: &[i64], b: &[i64]) {
    assert_eq!(dst.len(), a.len());
    assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        let n = dst.len() / 4 * 4;
        // SAFETY: AVX2 was detected; n is a multiple of four within all slices.
        unsafe { mul4(&mut dst[..n], &a[..n], &b[..n]) };
        for i in n..dst.len() {
            dst[i] = a[i].wrapping_mul(b[i]);
        }
        return;
    }
    for i in 0..dst.len() {
        dst[i] = a[i].wrapping_mul(b[i]);
    }
}

/// dst[i] = a[i] + b[i], wrapping.
pub fn add_i64(dst: &mut [i64], a: &[i64], b: &[i64]) {
    assert_eq!(dst.len(), a.len());
    assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        let n = dst.len() / 4 * 4;
        // SAFETY: AVX2 was detected; n is a multiple of four within all slices.
        unsafe { add4(&mut dst[..n], &a[..n], &b[..n]) };
        for i in n..dst.len() {
            dst[i] = a[i].wrapping_add(b[i]);
        }
        return;
    }
    for i in 0..dst.len() {
        dst[i] = a[i].wrapping_add(b[i]);
    }
}

/// dst[i] = a[i] - b[i], wrapping.
pub fn sub_i64(dst: &mut [i64], a: &[i64], b: &[i64]) {
    assert_eq!(dst.len(), a.len());
    assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        let n = dst.len() / 4 * 4;
        // SAFETY: AVX2 was detected; n is a multiple of four within all slices.
        unsafe { sub4(&mut dst[..n], &a[..n], &b[..n]) };
        for i in n..dst.len() {
            dst[i] = a[i].wrapping_sub(b[i]);
        }
        return;
    }
    for i in 0..dst.len() {
        dst[i] = a[i].wrapping_sub(b[i]);
    }
}

/// One block of SHA-256 with the SHA-NI instructions; the caller has asked `sha_ni()`.
pub fn sha256_block(h: &mut [u32; 8], block: &[u8]) {
    debug_assert_eq!(block.len(), 64);
    #[cfg(target_arch = "x86_64")]
    if has_sha() {
        // SAFETY: SHA-NI and SSSE3 were detected; the block has 64 bytes.
        unsafe { sha_block(h, block.as_ptr()) };
        return;
    }
    crate::base::sha::step_scalar(h, block);
}

#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

/// Wrapping i64 multiplication of four lanes. With x = xlo + xhi*2^32 (xlo unsigned, xhi signed) and
/// the same for y, x*y is `xlo*ylo + (xlo*yhi + xhi*ylo) << 32` modulo 2^64, and the shifted part
/// depends only on the low 32 bits of the middle sum, which `mullo_epi32` gives.
/// SAFETY: AVX2 present; each of dst (len n), a and b has at least n elements, n a multiple of four.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn mul4(dst: &mut [i64], a: &[i64], b: &[i64]) {
    let mut i = 0;
    while i < a.len() {
        unsafe {
            let x = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let y = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            // high 32-bit halves moved into the even lanes
            let xh = _mm256_shuffle_epi32::<0xB1>(x);
            let yh = _mm256_shuffle_epi32::<0xB1>(y);
            let mid = _mm256_add_epi32(_mm256_mullo_epi32(x, yh), _mm256_mullo_epi32(xh, y));
            let hi = _mm256_slli_epi64::<32>(_mm256_and_si256(mid, _mm256_set1_epi64x(0xffff_ffff)));
            let r = _mm256_add_epi64(_mm256_mul_epu32(x, y), hi);
            _mm256_storeu_si256(dst.as_mut_ptr().add(i) as *mut __m256i, r);
        }
        i += 4;
    }
}

/// Four lanes times a scalar: as `mul4` with the scalar broadcast.
/// SAFETY: as `mul4`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn scale4(dst: &mut [i64], src: &[i64], k: i64) {
    let y = src;
    let _ = y;
    let mut i = 0;
    while i < src.len() {
        unsafe {
            let x = _mm256_loadu_si256(src.as_ptr().add(i) as *const __m256i);
            let y = _mm256_set1_epi64x(k);
            let xh = _mm256_shuffle_epi32::<0xB1>(x);
            let yh = _mm256_shuffle_epi32::<0xB1>(y);
            let mid = _mm256_add_epi32(_mm256_mullo_epi32(x, yh), _mm256_mullo_epi32(xh, y));
            let hi = _mm256_slli_epi64::<32>(_mm256_and_si256(mid, _mm256_set1_epi64x(0xffff_ffff)));
            let r = _mm256_add_epi64(_mm256_mul_epu32(x, y), hi);
            _mm256_storeu_si256(dst.as_mut_ptr().add(i) as *mut __m256i, r);
        }
        i += 4;
    }
}

/// SAFETY: as `mul4`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn neg4(dst: &mut [i64], src: &[i64]) {
    let mut i = 0;
    while i < src.len() {
        unsafe {
            let x = _mm256_loadu_si256(src.as_ptr().add(i) as *const __m256i);
            let r = _mm256_sub_epi64(_mm256_setzero_si256(), x);
            _mm256_storeu_si256(dst.as_mut_ptr().add(i) as *mut __m256i, r);
        }
        i += 4;
    }
}

/// SAFETY: as `mul4`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn add4(dst: &mut [i64], a: &[i64], b: &[i64]) {
    let mut i = 0;
    while i < a.len() {
        unsafe {
            let x = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let y = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(dst.as_mut_ptr().add(i) as *mut __m256i, _mm256_add_epi64(x, y));
        }
        i += 4;
    }
}

/// SAFETY: as `mul4`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn sub4(dst: &mut [i64], a: &[i64], b: &[i64]) {
    let mut i = 0;
    while i < a.len() {
        unsafe {
            let x = _mm256_loadu_si256(a.as_ptr().add(i) as *const __m256i);
            let y = _mm256_loadu_si256(b.as_ptr().add(i) as *const __m256i);
            _mm256_storeu_si256(dst.as_mut_ptr().add(i) as *mut __m256i, _mm256_sub_epi64(x, y));
        }
        i += 4;
    }
}

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xD807AA98,
    0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174, 0xE49B69C1, 0xEFBE4786,
    0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA, 0x983E5152, 0xA831C66D, 0xB00327C8,
    0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967, 0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13,
    0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85, 0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819,
    0xD6990624, 0xF40E3585, 0x106AA070, 0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A,
    0x5B9CCA4F, 0x682E6FF3, 0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7,
    0xC67178F2,
];

/// One SHA-256 block by SHA-NI. The two state registers hold, by memory lane order, [H,G,D,C] and
/// [F,E,B,A]; each `rnds2` call turns a pair of rounds and the registers trade places afterwards,
/// since after two rounds [H,G,D,C] of the new state is the old [F,E,B,A] word for word.
/// SAFETY: SHA-NI and SSSE3 present; `p` points at 64 bytes.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3,sse4.1")]
unsafe fn sha_block(h: &mut [u32; 8], p: *const u8) {
    unsafe {
        // SAFETY: the caller checked the features and the 64 bytes.
        let swap = _mm_set_epi8(12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3);
        let load = |i: usize| _mm_shuffle_epi8(_mm_loadu_si128(p.add(i * 16) as *const __m128i), swap);
        let mut v = [load(0), load(1), load(2), load(3)];
        let mut s1 = _mm_set_epi32(h[2] as i32, h[3] as i32, h[6] as i32, h[7] as i32);
        let mut s2 = _mm_set_epi32(h[0] as i32, h[1] as i32, h[4] as i32, h[5] as i32);
        for j in 0..16 {
            let wk = _mm_add_epi32(v[j % 4], _mm_loadu_si128(K256.as_ptr().add(j * 4) as *const __m128i));
            let r = _mm_sha256rnds2_epu32(s1, s2, wk);
            s1 = s2;
            s2 = r;
            let r = _mm_sha256rnds2_epu32(s1, s2, _mm_shuffle_epi32::<0x0E>(wk));
            s1 = s2;
            s2 = r;
            if j < 12 {
                let (a, b, c, d) = (v[j % 4], v[(j + 1) % 4], v[(j + 2) % 4], v[(j + 3) % 4]);
                let t = _mm_add_epi32(_mm_sha256msg1_epu32(a, b), _mm_alignr_epi8::<4>(d, c));
                v[j % 4] = _mm_sha256msg2_epu32(t, d);
            }
        }
        let (mut o1, mut o2) = ([0u32; 4], [0u32; 4]);
        _mm_storeu_si128(o1.as_mut_ptr() as *mut __m128i, s1);
        _mm_storeu_si128(o2.as_mut_ptr() as *mut __m128i, s2);
        // s1 lanes [H,G,D,C], s2 lanes [F,E,B,A]
        h[0] = h[0].wrapping_add(o2[3]);
        h[1] = h[1].wrapping_add(o2[2]);
        h[2] = h[2].wrapping_add(o1[3]);
        h[3] = h[3].wrapping_add(o1[2]);
        h[4] = h[4].wrapping_add(o2[1]);
        h[5] = h[5].wrapping_add(o2[0]);
        h[6] = h[6].wrapping_add(o1[1]);
        h[7] = h[7].wrapping_add(o1[0]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check(op: fn(&mut [i64], &[i64], &[i64]), f: fn(i64, i64) -> i64) {
        let edge = [0i64, 1, -1, 2, -2, i64::MIN, i64::MAX, 1 << 32, -(1 << 32), 0x1234_5678_9abc_def0u64 as i64, -3, 7];
        for &x in &edge {
            for &y in &edge {
                let (a, b) = ([x, y, x, y, x, y, x, y], [y, x, y, x, y, x, y, x]);
                let mut d = [0i64; 8];
                op(&mut d, &a, &b);
                for i in 0..8 {
                    assert_eq!(d[i], f(a[i], b[i]), "x={x} y={y} i={i}");
                }
            }
        }
    }
    #[test]
    fn lanes() {
        check(mul_i64, |x, y| x.wrapping_mul(y));
        check(add_i64, |x, y| x.wrapping_add(y));
        check(sub_i64, |x, y| x.wrapping_sub(y));
        let a: Vec<i64> = (0..13).map(|i| (i as i64 - 6) * 1_000_000_007).collect();
        let mut d = vec![0i64; 13];
        for k in [0i64, 1, -1, -3, i64::MIN, i64::MAX, 1 << 40] {
            scale_i64(&mut d, &a, k);
            for i in 0..13 {
                assert_eq!(d[i], a[i].wrapping_mul(k), "k={k}");
            }
        }
        neg_i64(&mut d, &a);
        for i in 0..13 {
            assert_eq!(d[i], a[i].wrapping_neg());
        }
    }
    /// The SHA-NI block against the scalar step, on random states and blocks. On a machine without
    /// SHA-NI both sides run the scalar step, so the test holds there too.
    #[test]
    fn sha_block_matches() {
        let mut rng = crate::base::rng::Rng(99);
        for _ in 0..20_000 {
            let mut h1 = [0u32; 8];
            let mut block = [0u8; 64];
            for x in h1.iter_mut() {
                *x = rng.next() as u32;
            }
            for x in block.iter_mut() {
                *x = rng.next() as u8;
            }
            let mut h2 = h1;
            sha256_block(&mut h1, &block);
            crate::base::sha::step_scalar(&mut h2, &block);
            assert_eq!(h1, h2, "block {block:?}");
        }
    }
    /// Every lane operation against the scalar definition on edge values, long enough to cover tails.
    #[test]
    fn lanes_edges() {
        let mut rng = crate::base::rng::Rng(7);
        let edge = [0i64, 1, -1, i64::MIN, i64::MAX, 1 << 62, -(1 << 62)];
        for _ in 0..2_000 {
            let n = rng.to(40);
            let pick = |r: &mut crate::base::rng::Rng| {
                if r.to(3) == 0 { edge[r.to(edge.len())] } else { r.next() as i64 }
            };
            let (a, b): (Vec<i64>, Vec<i64>) = ((0..n).map(|_| pick(&mut rng)).collect(), (0..n).map(|_| pick(&mut rng)).collect());
            let (mut d1, mut d2) = (vec![0i64; n], vec![0i64; n]);
            mul_i64(&mut d1, &a, &b);
            for i in 0..n {
                d2[i] = a[i].wrapping_mul(b[i]);
            }
            assert_eq!(d1, d2);
            let k = pick(&mut rng);
            scale_i64(&mut d1, &a, k);
            for i in 0..n {
                d2[i] = a[i].wrapping_mul(k);
            }
            assert_eq!(d1, d2, "k={k}");
            neg_i64(&mut d1, &a);
            for i in 0..n {
                d2[i] = a[i].wrapping_neg();
            }
            assert_eq!(d1, d2);
            add_i64(&mut d1, &a, &b);
            for i in 0..n {
                d2[i] = a[i].wrapping_add(b[i]);
            }
            assert_eq!(d1, d2);
            sub_i64(&mut d1, &a, &b);
            for i in 0..n {
                d2[i] = a[i].wrapping_sub(b[i]);
            }
            assert_eq!(d1, d2);
        }
    }
}
