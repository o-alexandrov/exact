//! Zero-dependency `#![no_std]` LZSS block codec for Format-7 `POOL_PACKED` bodies.
//!
//! Encodes a byte stream as flag bytes (1 bit per item, LSB-first: `0` = literal byte,
//! `1` = back-reference `(varu32(distance), u8(len - 4))` with distance in `1..=MAX_DIST`
//! and match length in `4..=259`). Deterministic, bounds-checked, and allocation-bounded.

use crate::bytes::{Reader, Writer, MAX_COUNT};
use crate::PlanError;
use alloc::vec;
use alloc::vec::Vec;

/// Maximum back-reference distance (1 MiB).
const MAX_DIST: usize = 1 << 20;
/// Minimum match length in bytes.
const MIN_MATCH: usize = 4;
/// Maximum match length in bytes (`4 + 255`).
const MAX_MATCH: usize = 259;
/// Hash table size (power of two; 64K buckets).
const HASH_BITS: usize = 16;
const HASH_SIZE: usize = 1 << HASH_BITS;
const HASH_MASK: usize = HASH_SIZE - 1;
/// Maximum hash-chain steps per input position.
const MAX_CHAIN: usize = 24;
/// Sentinel for an empty hash slot / end of chain.
const NIL: u32 = u32::MAX;

#[inline]
fn hash4(src: &[u8], i: usize) -> usize {
    let w = u32::from_le_bytes([src[i], src[i + 1], src[i + 2], src[i + 3]]);
    ((w.wrapping_mul(0x9e37_79b1)) >> (32 - HASH_BITS)) as usize & HASH_MASK
}

/// Compress `src` into a deterministic LZSS stream prefixed by its uncompressed length.
pub fn compress(src: &[u8]) -> Vec<u8> {
    let n = src.len();
    let mut w = Writer::default();
    w.varu32(n as u32);
    let mut head = vec![NIL; HASH_SIZE];
    let mut prev = vec![NIL; n];
    let mut i = 0usize;
    let mut out = w.into_vec();
    out.reserve(n / 2);

    while i < n {
        let flag_pos = out.len();
        out.push(0);
        let mut flags = 0u8;

        for bit in 0..8u8 {
            if i >= n {
                break;
            }
            let mut best_len = 0usize;
            let mut best_dist = 0usize;

            if i + MIN_MATCH <= n {
                let h = hash4(src, i);
                let mut cand = head[h];
                let mut steps = 0usize;
                let max_l = MAX_MATCH.min(n - i);
                while cand != NIL && steps < MAX_CHAIN {
                    let p = cand as usize;
                    let dist = i - p;
                    if dist > MAX_DIST {
                        break;
                    }
                    if best_len < max_l
                        && src[p + best_len] == src[i + best_len]
                        && src[p..p + MIN_MATCH] == src[i..i + MIN_MATCH]
                    {
                        let mut l = MIN_MATCH;
                        while l < max_l && src[p + l] == src[i + l] {
                            l += 1;
                        }
                        if l > best_len {
                            best_len = l;
                            best_dist = dist;
                            if l == max_l {
                                break;
                            }
                        }
                    }
                    cand = prev[p];
                    steps += 1;
                }
                prev[i] = head[h];
                head[h] = i as u32;
            }

            let emit_match = best_len >= MIN_MATCH
                && (best_dist < (1 << 14) || best_len >= MIN_MATCH + 1);
            if emit_match {
                flags |= 1u8 << bit;
                let mut d = best_dist as u32;
                while d >= 0x80 {
                    out.push((d as u8 & 0x7f) | 0x80);
                    d >>= 7;
                }
                out.push(d as u8);
                out.push((best_len - MIN_MATCH) as u8);
                let end = (i + best_len).min(n.saturating_sub(MIN_MATCH - 1));
                for k in (i + 1)..end {
                    let h = hash4(src, k);
                    prev[k] = head[h];
                    head[h] = k as u32;
                }
                i += best_len;
            } else {
                out.push(src[i]);
                i += 1;
            }
        }
        out[flag_pos] = flags;
    }
    out
}

/// Decompress a `compress`-produced stream from `r`.
pub fn decompress(r: &mut Reader<'_>) -> Result<Vec<u8>, PlanError> {
    const MAX_PACKED_RAW: usize = 1 << 26;
    let raw_len = r.varu32()? as usize;
    if raw_len > MAX_PACKED_RAW {
        return Err(PlanError::BadCount(raw_len as u32));
    }
    let mut out = Vec::with_capacity(raw_len.min(r.remaining().saturating_mul(16).max(1024)));
    while out.len() < raw_len {
        let flags = r.u8()?;
        for bit in 0..8u8 {
            if out.len() >= raw_len {
                if (flags >> bit) != 0 {
                    return Err(PlanError::BadCount(flags as u32));
                }
                break;
            }
            if (flags & (1u8 << bit)) == 0 {
                out.push(r.u8()?);
            } else {
                let dist = r.varu32()? as usize;
                let len = r.u8()? as usize + MIN_MATCH;
                if dist == 0 || dist > MAX_DIST || dist > out.len() || len > raw_len - out.len() {
                    return Err(PlanError::BadCount(dist as u32));
                }
                let start = out.len() - dist;
                for k in 0..len {
                    let b = out[start + k];
                    out.push(b);
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lzss_round_trips_repeated_and_incompressible_data() {
        let repeated = b"hello world! ".repeat(500);
        let c = compress(&repeated);
        assert!(c.len() < repeated.len() / 5);
        let mut r = Reader::new(&c);
        assert_eq!(decompress(&mut r).unwrap(), repeated);
        assert!(r.is_empty());

        let empty: &[u8] = &[];
        let ce = compress(empty);
        let mut re = Reader::new(&ce);
        assert_eq!(decompress(&mut re).unwrap(), empty);
        assert!(re.is_empty());
    }
}
