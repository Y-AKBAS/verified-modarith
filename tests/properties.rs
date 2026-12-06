//! Property tests (Step 3).
//!
//! These compare every public function to an independent `u128`/`i128`
//! reference on thousands of random *valid* inputs, and check the algebraic
//! laws that modular arithmetic must obey. Unlike the Kani harnesses these do
//! not prove anything for *all* inputs — they sample — but they are cheap, run
//! on stable Rust, and catch regressions fast.

use proptest::prelude::*;
use verified_modarith::{mod_add, mod_mul, mod_sub, Barrett, Q_MAX, Q_MIN};

// ---- trusted references in wider types ---------------------------------

fn ref_add(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 + b as u128) % q as u128) as u64
}
fn ref_sub(a: u64, b: u64, q: u64) -> u64 {
    (a as i128 - b as i128).rem_euclid(q as i128) as u64
}
fn ref_mul(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 * b as u128) % q as u128) as u64
}

proptest! {
    // Strategy: pick a valid modulus, then two residues strictly below it.
    // `prop_flat_map` lets the residue range depend on the chosen q.
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn add_matches_reference((q, a, b) in modulus_and_two_residues()) {
        prop_assert_eq!(mod_add(a, b, q), ref_add(a, b, q));
        prop_assert!(mod_add(a, b, q) < q);
    }

    #[test]
    fn sub_matches_reference((q, a, b) in modulus_and_two_residues()) {
        prop_assert_eq!(mod_sub(a, b, q), ref_sub(a, b, q));
        prop_assert!(mod_sub(a, b, q) < q);
    }

    #[test]
    fn mul_matches_reference((q, a, b) in modulus_and_two_residues()) {
        prop_assert_eq!(mod_mul(a, b, q), ref_mul(a, b, q));
        prop_assert!(mod_mul(a, b, q) < q);
    }

    // Barrett's fast path must equal the reference multiply.
    #[test]
    fn barrett_equals_mod_mul((q, a, b) in modulus_and_two_residues()) {
        let bar = Barrett::new(q);
        prop_assert_eq!(bar.mul_mod_barrett(a, b), mod_mul(a, b, q));
        prop_assert!(bar.mul_mod_barrett(a, b) < q);
    }

    // barrett_reduce on any x < q*q must equal x mod q.
    #[test]
    fn barrett_reduce_matches_reference((q, x) in modulus_and_product()) {
        let bar = Barrett::new(q);
        prop_assert_eq!(bar.barrett_reduce(x), (x as u128 % q as u128) as u64);
        prop_assert!(bar.barrett_reduce(x) < q);
    }

    // ---- algebraic laws ------------------------------------------------

    #[test]
    fn add_commutes((q, a, b) in modulus_and_two_residues()) {
        prop_assert_eq!(mod_add(a, b, q), mod_add(b, a, q));
    }

    #[test]
    fn mul_commutes((q, a, b) in modulus_and_two_residues()) {
        prop_assert_eq!(mod_mul(a, b, q), mod_mul(b, a, q));
    }

    #[test]
    fn add_associates((q, a, b, c) in modulus_and_three_residues()) {
        let left = mod_add(mod_add(a, b, q), c, q);
        let right = mod_add(a, mod_add(b, c, q), q);
        prop_assert_eq!(left, right);
    }

    #[test]
    fn mul_associates((q, a, b, c) in modulus_and_three_residues()) {
        let left = mod_mul(mod_mul(a, b, q), c, q);
        let right = mod_mul(a, mod_mul(b, c, q), q);
        prop_assert_eq!(left, right);
    }

    // The additive inverse: a + (q - a) ≡ 0 (mod q). For a == 0 the inverse is
    // 0 itself, which mod_add(0, 0) handles.
    #[test]
    fn additive_inverse((q, a) in modulus_and_one_residue()) {
        let neg_a = if a == 0 { 0 } else { q - a };
        prop_assert_eq!(mod_add(a, neg_a, q), 0);
    }

    // Distributivity ties add and mul together: a*(b+c) == a*b + a*c (mod q).
    #[test]
    fn distributes((q, a, b, c) in modulus_and_three_residues()) {
        let left = mod_mul(a, mod_add(b, c, q), q);
        let right = mod_add(mod_mul(a, b, q), mod_mul(a, c, q), q);
        prop_assert_eq!(left, right);
    }
}

// ---- input strategies --------------------------------------------------

fn any_modulus() -> impl Strategy<Value = u64> {
    Q_MIN..=Q_MAX
}

fn modulus_and_one_residue() -> impl Strategy<Value = (u64, u64)> {
    any_modulus().prop_flat_map(|q| (Just(q), 0..q))
}

fn modulus_and_two_residues() -> impl Strategy<Value = (u64, u64, u64)> {
    any_modulus().prop_flat_map(|q| (Just(q), 0..q, 0..q))
}

fn modulus_and_three_residues() -> impl Strategy<Value = (u64, u64, u64, u64)> {
    any_modulus().prop_flat_map(|q| (Just(q), 0..q, 0..q, 0..q))
}

// x ranges over the full Barrett input domain [0, q*q).
fn modulus_and_product() -> impl Strategy<Value = (u64, u64)> {
    any_modulus().prop_flat_map(|q| (Just(q), 0..(q * q)))
}
