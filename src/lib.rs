//! `verified-modarith`: a tiny, layered-verification library of modular
//! arithmetic as used in homomorphic encryption (HE).
//!
//! HE schemes such as BGV/BFV (and the ones built on Microsoft SEAL) do almost
//! all their work in the ring `Z_q` — integers modulo a modulus `q` — so the
//! inner loop is dominated by modular add, subtract and (especially) multiply.
//! Barrett reduction is the standard trick for turning a modular multiply into
//! a widening multiply plus shifts and one subtraction, avoiding hardware
//! division. This crate implements those operations and verifies them in three
//! layers: property tests, Kani bounded proofs, and Lean proofs via Aeneas.
//!
//! # Conventions
//! Every value is a [`u64`]. A modulus `q` is *valid* iff
//! [`Q_MIN`]` <= q <= `[`Q_MAX`] (that is `2 <= q < 2^31`). A residue `a` is
//! *valid for `q`* iff `a < q`. See `DESIGN.md` for why this exact bound makes
//! every intermediate fit the chosen integer widths and makes Barrett need only
//! a single correction step.
//!
//! # NOT production cryptography
//! This code is **educational**. It is **NOT constant-time**: it branches and
//! divides on secret-dependent values, so it leaks timing information and must
//! never be used to process real keys or ciphertexts. It is a vehicle for
//! studying formal verification of Rust, not a crypto library.

#![forbid(unsafe_code)]

#[cfg(kani)]
mod proofs;

/// Smallest valid modulus. A modulus of `0` or `1` makes `Z_q` degenerate.
pub const Q_MIN: u64 = 2;

/// Largest valid modulus: `2^31 - 1`.
///
/// Keeping `q < 2^31` guarantees that products of two residues stay below
/// `2^62` (so they fit a `u64`) and that Barrett reduction needs only one
/// correction step. See `DESIGN.md`.
pub const Q_MAX: u64 = (1 << 31) - 1;

/// Bit position used by Barrett reduction: `2 * 31`. The precomputed constant
/// is `floor(2^62 / q)`.
const BARRETT_SHIFT: u32 = 62;

/// Returns `true` iff `q` is a valid modulus (`2 <= q <= Q_MAX`).
#[inline]
#[must_use]
pub fn is_valid_modulus(q: u64) -> bool {
    (Q_MIN..=Q_MAX).contains(&q)
}

/// Returns `true` iff `a` is a valid residue modulo `q`, assuming `q` is a
/// valid modulus. A valid residue is simply one already reduced: `a < q`.
#[inline]
#[must_use]
pub fn is_valid_residue(a: u64, q: u64) -> bool {
    a < q
}

/// Modular addition: returns `(a + b) mod q`.
///
/// # Preconditions
/// - `q` is a valid modulus: `2 <= q <= Q_MAX`.
/// - `a` and `b` are valid residues: `a < q` and `b < q`.
///
/// # Postconditions
/// - The result equals `(a + b) mod q`.
/// - The result is itself a valid residue: `result < q`.
///
/// # How it stays in range
/// `a + b < 2q < 2^32`, so the sum never overflows a `u64`, and because the sum
/// is below `2q` a single conditional subtraction reduces it into `[0, q)`.
#[inline]
#[must_use]
pub fn mod_add(a: u64, b: u64, q: u64) -> u64 {
    let sum = a + b; // < 2q < 2^32, no overflow
    if sum >= q {
        sum - q
    } else {
        sum
    }
}

/// Modular subtraction: returns `(a - b) mod q`, the non-negative representative.
///
/// # Preconditions
/// - `q` is a valid modulus: `2 <= q <= Q_MAX`.
/// - `a` and `b` are valid residues: `a < q` and `b < q`.
///
/// # Postconditions
/// - The result equals `(a - b) mod q` in `[0, q)`.
/// - The result is a valid residue: `result < q`.
///
/// # How it stays in range
/// If `a >= b` the answer is just `a - b`. Otherwise we add `q` first:
/// `a + q - b` with `a < q` gives a value in `(0, q)` and `a + q < 2q < 2^32`,
/// so there is no overflow and no underflow.
#[inline]
#[must_use]
pub fn mod_sub(a: u64, b: u64, q: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + q - b // a + q < 2^32, and b < q so the result is in (0, q)
    }
}

/// Modular multiplication, **reference implementation**: returns
/// `(a * b) mod q` by widening to `u128` and using the `%` operator.
///
/// This is the obviously-correct specification that the Barrett path is checked
/// against. It is deliberately simple, not fast: it performs a real division.
///
/// # Preconditions
/// - `q` is a valid modulus: `2 <= q <= Q_MAX`.
/// - `a` and `b` are valid residues: `a < q` and `b < q`.
///
/// # Postconditions
/// - The result equals `(a * b) mod q`.
/// - The result is a valid residue: `result < q`.
#[inline]
#[must_use]
pub fn mod_mul(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 * b as u128) % q as u128) as u64
}

/// Precomputed state for Barrett reduction modulo a fixed `q`.
///
/// Barrett reduction replaces the division in a modular reduction with a
/// multiply by the precomputed constant `m = floor(2^62 / q)` plus a shift and
/// at most one subtraction.
///
/// # Invariants
/// A `Barrett` built by [`Barrett::new`] from a valid modulus always satisfies
/// `2 <= q <= Q_MAX` and `m == floor(2^62 / q)`.
#[derive(Clone, Copy, Debug)]
pub struct Barrett {
    /// The modulus.
    q: u64,
    /// Precomputed `floor(2^62 / q)`, fits in a `u64` because `q >= 2`.
    m: u64,
}

impl Barrett {
    /// Precomputes Barrett state for modulus `q`.
    ///
    /// # Preconditions
    /// - `q` is a valid modulus: `2 <= q <= Q_MAX`.
    ///
    /// # Postconditions
    /// - `self.modulus() == q` and `self.m == floor(2^62 / q)`.
    ///
    /// # Panics
    /// Panics (debug and release) if `q` is not a valid modulus. Callers in the
    /// verified paths are expected to uphold the precondition; the check just
    /// turns misuse into a loud failure instead of silent wrong answers.
    #[must_use]
    pub fn new(q: u64) -> Self {
        assert!(is_valid_modulus(q), "Barrett::new requires 2 <= q <= Q_MAX");
        // 2^62 fits in u128; the quotient is <= 2^61, so it fits back in u64.
        let m = ((1u128 << BARRETT_SHIFT) / q as u128) as u64;
        Barrett { q, m }
    }

    /// The modulus this instance reduces by.
    #[inline]
    #[must_use]
    pub fn modulus(&self) -> u64 {
        self.q
    }

    /// Barrett reduction: returns `x mod q`.
    ///
    /// # Preconditions
    /// - `self` was built from a valid modulus via [`Barrett::new`].
    /// - `x < q * q` (equivalently `x < 2^62`), i.e. `x` is a product of two
    ///   valid residues. This is the regime Barrett reduction is designed for.
    ///
    /// # Postconditions
    /// - The result equals `x mod q`.
    /// - The result is a valid residue: `result < q`.
    ///
    /// # Why one correction suffices
    /// With `m = floor(2^62 / q)` and `x < q^2 <= 2^62`, the estimated quotient
    /// `t = floor(x * m / 2^62)` satisfies `Q - 1 <= t <= Q` where
    /// `Q = floor(x / q)`. Hence `r = x - t*q` lies in `[0, 2q)` and a single
    /// `if r >= q { r -= q }` lands it in `[0, q)`. The full derivation is in
    /// `DESIGN.md`.
    #[inline]
    #[must_use]
    pub fn barrett_reduce(&self, x: u64) -> u64 {
        // x < 2^62 and m < 2^62, so the product fits u128; the shift brings it
        // back below 2^62, and t <= x/q < q < 2^31, so t fits u64.
        let t = ((x as u128 * self.m as u128) >> BARRETT_SHIFT) as u64;
        // t <= Q = floor(x/q), so t*q <= x: the subtraction cannot underflow,
        // and t*q < 2^62 cannot overflow. r is in [0, 2q).
        let mut r = x - t * self.q;
        if r >= self.q {
            r -= self.q;
        }
        r
    }

    /// Modular multiplication via Barrett reduction: returns `(a * b) mod q`.
    ///
    /// This is the fast path the Barrett machinery exists for; it must agree
    /// with [`mod_mul`] on every valid input.
    ///
    /// # Preconditions
    /// - `self` was built from a valid modulus via [`Barrett::new`].
    /// - `a` and `b` are valid residues: `a < q` and `b < q`.
    ///
    /// # Postconditions
    /// - The result equals `(a * b) mod q`.
    /// - The result is a valid residue: `result < q`.
    #[inline]
    #[must_use]
    pub fn mul_mod_barrett(&self, a: u64, b: u64) -> u64 {
        // a, b < q < 2^31, so the product is < 2^62 and fits a u64 exactly.
        let x = a * b;
        self.barrett_reduce(x)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ---- hand-checked values -------------------------------------------

    #[test]
    fn mod_add_hand_checked() {
        // 5 + 4 = 9 ≡ 2 (mod 7)
        assert_eq!(mod_add(5, 4, 7), 2);
        // 3 + 3 = 6 ≡ 6 (mod 7), no wrap
        assert_eq!(mod_add(3, 3, 7), 6);
        // (q-1) + (q-1) = 2q-2 ≡ q-2
        assert_eq!(mod_add(6, 6, 7), 5);
    }

    #[test]
    fn mod_sub_hand_checked() {
        // 2 - 5 = -3 ≡ 4 (mod 7)
        assert_eq!(mod_sub(2, 5, 7), 4);
        // 5 - 2 = 3
        assert_eq!(mod_sub(5, 2, 7), 3);
        // a - a = 0
        assert_eq!(mod_sub(4, 4, 7), 0);
    }

    #[test]
    fn mod_mul_hand_checked() {
        // 3 * 4 = 12 ≡ 5 (mod 7)
        assert_eq!(mod_mul(3, 4, 7), 5);
        // 6 * 6 = 36 ≡ 1 (mod 7)
        assert_eq!(mod_mul(6, 6, 7), 1);
        // anything * 0 = 0
        assert_eq!(mod_mul(5, 0, 7), 0);
    }

    #[test]
    fn barrett_matches_mod_mul_hand_checked() {
        let b = Barrett::new(7);
        assert_eq!(b.mul_mod_barrett(3, 4), 5);
        assert_eq!(b.mul_mod_barrett(6, 6), 1);
        assert_eq!(b.barrett_reduce(36), 1);
        assert_eq!(b.barrett_reduce(0), 0);
        assert_eq!(b.barrett_reduce(6), 6); // already reduced
    }

    // ---- edge cases: 0, q-1, and the extreme valid moduli ---------------

    #[test]
    fn edge_zero_and_qminus1() {
        for &q in &[Q_MIN, 7, 1000, Q_MAX] {
            assert_eq!(mod_add(0, 0, q), 0);
            assert_eq!(mod_add(q - 1, 1, q), 0);
            assert_eq!(mod_sub(0, q - 1, q), 1);
            assert_eq!(mod_sub(0, 0, q), 0);
            assert_eq!(mod_mul(q - 1, q - 1, q), 1); // (-1)^2 = 1
            assert_eq!(mod_mul(0, q - 1, q), 0);

            let b = Barrett::new(q);
            assert_eq!(b.mul_mod_barrett(q - 1, q - 1), 1);
            assert_eq!(b.mul_mod_barrett(0, q - 1), 0);
            assert_eq!(b.barrett_reduce(q * q - 1), (q * q - 1) % q);
        }
    }

    #[test]
    fn q_min_is_boolean_ring() {
        // Modulo 2 everything collapses to parity.
        assert_eq!(mod_add(1, 1, 2), 0);
        assert_eq!(mod_mul(1, 1, 2), 1);
        let b = Barrett::new(2);
        assert_eq!(b.mul_mod_barrett(1, 1), 1);
    }

    #[test]
    fn barrett_constant_is_correct() {
        for &q in &[Q_MIN, 3, 7, 97, 1000, Q_MAX] {
            let b = Barrett::new(q);
            assert_eq!(b.modulus(), q);
            assert_eq!(b.m, ((1u128 << BARRETT_SHIFT) / q as u128) as u64);
        }
    }

    #[test]
    #[should_panic(expected = "requires 2 <= q <= Q_MAX")]
    fn barrett_rejects_modulus_one() {
        let _ = Barrett::new(1);
    }

    #[test]
    #[should_panic(expected = "requires 2 <= q <= Q_MAX")]
    fn barrett_rejects_too_large_modulus() {
        let _ = Barrett::new(Q_MAX + 1);
    }
}
