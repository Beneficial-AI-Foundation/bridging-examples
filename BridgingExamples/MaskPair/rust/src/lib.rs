//! Two masked bytes from one generator: the second input depends on the first output.

use rand::RngCore;

/// Mask a byte with a pad that `rng` fills. Returns the pad and the masked byte.
pub fn mask<R: RngCore>(rng: &mut R, value: u8) -> (u8, u8) {
    let mut pad = [0u8; 1];
    rng.fill_bytes(&mut pad);
    (pad[0], value ^ pad[0])
}

/// Mask two bytes by two calls of `mask` on `rng`. The second input is `v2` combined by XOR with
/// the first masked byte, so it depends on the output of the first call. Returns the pad and the
/// masked byte of each call.
pub fn mask_pair<R: RngCore>(rng: &mut R, v1: u8, v2: u8) -> ((u8, u8), (u8, u8)) {
    let first = mask(rng, v1);
    let second = mask(rng, v2 ^ first.1);
    (first, second)
}
