//! The byte output of `rand_core` 0.9.5's `BlockRng`, which `rand_chacha` 0.9 uses for
//! ChaCha20Rng. `fill_bytes` and `fill_via_chunks` are copied from `rand_core` (`src/block.rs` and
//! `src/impls.rs`). The block function is a trait, so the example does not depend on ChaCha20.
//! `fill_via_chunks` is rewritten with an index loop; its comment gives the reason.

/// A block generator: each call of `generate` fills `results` with the next block of words.
/// In `rand_core` the buffer type is an associated type. In `rand_chacha` 0.9 it has 64 words,
/// four ChaCha20 blocks.
pub trait BlockRngCore {
    fn generate(&mut self, results: &mut [u32; 64]);
}

/// Fill `dest` with the words of `src`, in little-endian order, and return the number of words
/// consumed and the number of bytes filled. A word that fills only part of `dest` is consumed
/// whole.
///
/// `rand_core` writes this function with iterators (`chunks_exact_mut`, `by_ref`, `zip`,
/// `for_each`) and is generic over the word type. The pinned Aeneas has no model of
/// `chunks_exact_mut`, `by_ref` and `for_each`, so this copy uses an index loop on `u32` words. It returns the same pair and writes the same bytes: the number of
/// full chunks is the minimum of `dest.len() / 4` and `src.len()`, and a next word exists exactly
/// when `src` has more words than that.
pub fn fill_via_chunks(src: &[u32], dest: &mut [u8]) -> (usize, usize) {
    let size = 4;
    let num_chunks = if dest.len() / size < src.len() { dest.len() / size } else { src.len() };
    let mut i = 0;
    while i < num_chunks {
        let bytes = src[i].to_le_bytes();
        dest[i * size..i * size + size].copy_from_slice(&bytes);
        i += 1;
    }

    let byte_len = num_chunks * size;
    if num_chunks < src.len() {
        // We have consumed all full chunks of dest, but not src.
        let n = dest.len() - byte_len;
        if n > 0 {
            let bytes = src[num_chunks].to_le_bytes();
            dest[byte_len..].copy_from_slice(&bytes[..n]);
            return (num_chunks + 1, byte_len + n);
        }
    }
    (num_chunks, byte_len)
}

/// A buffer of generated words and the index of the next unread word.
pub struct BlockRng<R: BlockRngCore> {
    results: [u32; 64],
    index: usize,
    /// The core part of the generator.
    pub core: R,
}

impl<R: BlockRngCore> BlockRng<R> {
    /// Generate a new set of results and set the index to `index`.
    pub fn generate_and_set(&mut self, index: usize) {
        assert!(index < self.results.len());
        self.core.generate(&mut self.results);
        self.index = index;
    }

    pub fn fill_bytes(&mut self, dest: &mut [u8]) {
        let mut read_len = 0;
        while read_len < dest.len() {
            if self.index >= self.results.len() {
                self.generate_and_set(0);
            }
            let (consumed_u32, filled_u8) =
                fill_via_chunks(&self.results[self.index..], &mut dest[read_len..]);

            self.index += consumed_u32;
            read_len += filled_u8;
        }
    }
}
