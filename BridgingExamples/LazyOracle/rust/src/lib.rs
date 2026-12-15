//! A finite lazy oracle: each answer is drawn on the first query of its key.

use rand::RngCore;

/// The oracle's answer for each key, `None` until that key is first queried.
pub struct LazyOracle {
    pub false_value: Option<u8>,
    pub true_value: Option<u8>,
}

impl LazyOracle {
    /// An oracle with no answers yet.
    pub fn new() -> Self {
        Self {
            false_value: None,
            true_value: None,
        }
    }

    /// Return the answer for `key`. On the first query of a key, draw a byte and store it.
    pub fn query<R: RngCore>(&mut self, key: bool, rng: &mut R) -> u8 {
        let cached = if key {
            self.true_value
        } else {
            self.false_value
        };
        match cached {
            Some(value) => value,
            None => {
                let mut value = [0u8; 1];
                rng.fill_bytes(&mut value);
                if key {
                    self.true_value = Some(value[0]);
                } else {
                    self.false_value = Some(value[0]);
                }
                value[0]
            }
        }
    }
}
