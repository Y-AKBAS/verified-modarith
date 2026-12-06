//! Kani bounded proof harnesses, compiled only under `--cfg kani`.
//!
//! Each harness uses `kani::any()` to stand for *every* possible `u64`, then
//! `kani::assume(...)` to restrict to the documented preconditions, then
//! asserts the documented postconditions. Kani/CBMC explores the whole
//! restricted input space symbolically — this is a proof over all valid inputs,
//! not a sampling like the property tests.
//!
//! The assumptions below mirror the functions' documented preconditions
//! exactly. We never narrow them to dodge a failing check (see CLAUDE.md).

use crate::{mod_add, mod_mul, mod_sub, Barrett, Q_MAX, Q_MIN};

/// A fully-symbolic valid modulus: any `u64` constrained to `2 <= q <= Q_MAX`.
fn any_modulus() -> u64 {
    let q: u64 = kani::any();
    kani::assume(Q_MIN <= q && q <= Q_MAX);
    q
}

/// A fully-symbolic valid residue for `q`: any `u64` constrained to `a < q`.
fn any_residue(q: u64) -> u64 {
    let a: u64 = kani::any();
    kani::assume(a < q);
    a
}

// -------------------------------------------------------------------------
// mod_add
//
// Idea: for *any* valid modulus q and *any* two residues a, b < q, running
// mod_add must (1) not panic or overflow — Kani checks arithmetic overflow
// automatically — and (2) return exactly (a + b) mod q, computed independently
// in u128 as the trusted reference, with the result itself below q.
// -------------------------------------------------------------------------
#[kani::proof]
fn proof_mod_add_matches_reference() {
    let q = any_modulus();
    let a = any_residue(q);
    let b = any_residue(q);

    let got = mod_add(a, b, q);

    // Independent wide reference: no overflow possible in u128.
    let want = ((a as u128 + b as u128) % q as u128) as u64;

    assert!(got == want, "mod_add disagrees with the u128 reference");
    assert!(got < q, "mod_add result must be a valid residue");
}

// -------------------------------------------------------------------------
// mod_sub
//
// Idea: same shape as mod_add. The trusted reference is the mathematical
// (a - b) mod q in [0, q). We compute it in signed i128 with rem_euclid, which
// always returns the non-negative representative, so it cannot be accidentally
// "the same code" as the implementation.
// -------------------------------------------------------------------------
#[kani::proof]
fn proof_mod_sub_matches_reference() {
    let q = any_modulus();
    let a = any_residue(q);
    let b = any_residue(q);

    let got = mod_sub(a, b, q);

    // rem_euclid gives the least non-negative residue of a - b.
    let want = (a as i128 - b as i128).rem_euclid(q as i128) as u64;

    assert!(got == want, "mod_sub disagrees with the i128 reference");
    assert!(got < q, "mod_sub result must be a valid residue");
}

// -------------------------------------------------------------------------
// mod_mul (reference multiply)
//
// Idea: mod_mul is itself the u128 reference, so this harness cannot catch a
// disagreement with another spec; what it *does* prove, over all valid inputs,
// is that no overflow or panic occurs and the result is always a valid residue
// (< q). That rules out the two failure modes that matter for the reference.
// -------------------------------------------------------------------------
#[kani::proof]
fn proof_mod_mul_result_in_range() {
    let q = any_modulus();
    let a = any_residue(q);
    let b = any_residue(q);

    let got = mod_mul(a, b, q);

    assert!(got < q, "mod_mul result must be a valid residue");
}

// -------------------------------------------------------------------------
// barrett_reduce  (ATTEMPT — nonlinear; may time out, see DESIGN.md)
//
// Idea: Barrett::new divides 2^62 by a symbolic q and barrett_reduce multiplies
// a symbolic x by the symbolic constant m — both nonlinear over the solver's
// bit-vectors. We claim: for any valid q and any x < q*q, barrett_reduce(x)
// equals x mod q (trusted u128 reference) and is < q, with no overflow in the
// single-correction code path.
//
// OUTCOME (see DESIGN.md): CBMC did not converge after ~10 minutes of CPU on
// this harness, exactly because of the nonlinear `floor(x*m / 2^62)` reasoning.
// We did NOT narrow the assumptions to force a pass. Instead this harness is
// gated behind `--cfg kani_barrett` so a plain `cargo kani` stays fast and
// green, while the full (currently non-terminating) attempt remains runnable:
//
//     RUSTFLAGS="--cfg kani_barrett" cargo kani \
//         --harness proof_barrett_reduce_matches_reference
//
// The real proof of this property is deferred to Lean (Step 6).
// -------------------------------------------------------------------------
#[cfg(kani_barrett)]
#[kani::proof]
fn proof_barrett_reduce_matches_reference() {
    let q = any_modulus();
    let b = Barrett::new(q);

    // Precondition of barrett_reduce: x < q*q. q < 2^31 so q*q < 2^62, no
    // overflow forming the bound.
    let x: u64 = kani::any();
    kani::assume(x < q * q);

    let got = b.barrett_reduce(x);
    let want = (x as u128 % q as u128) as u64;

    assert!(
        got == want,
        "barrett_reduce disagrees with the u128 reference"
    );
    assert!(got < q, "barrett_reduce result must be a valid residue");
}

// -------------------------------------------------------------------------
// mul_mod_barrett vs mod_mul  (ATTEMPT — nonlinear; may time out)
//
// Idea: the whole point of Barrett is that the fast path agrees with the slow
// reference. For any valid q and residues a, b, mul_mod_barrett(a, b) must
// equal mod_mul(a, b, q). Same nonlinear difficulty as above, so it is gated
// behind `--cfg kani_barrett` for the same reason and deferred to Lean.
// -------------------------------------------------------------------------
#[cfg(kani_barrett)]
#[kani::proof]
fn proof_mul_mod_barrett_equals_mod_mul() {
    let q = any_modulus();
    let b = Barrett::new(q);
    let x = any_residue(q);
    let y = any_residue(q);

    assert!(b.mul_mod_barrett(x, y) == mod_mul(x, y, q));
}
