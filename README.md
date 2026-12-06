[![CI](https://github.com/Y-AKBAS/verified-modarith/actions/workflows/ci.yml/badge.svg)](https://github.com/Y-AKBAS/verified-modarith/actions/workflows/ci.yml)

# verified-modarith

A tiny Rust library of **modular arithmetic as used in homomorphic encryption**,
verified in layers — property tests → Kani bounded proofs → (planned) Lean
proofs via Aeneas.

> ⚠️ **Educational, not production crypto.** This code is **not constant-time**
> and must never touch real keys or ciphertexts. See
> [Not guaranteed](#not-guaranteed).

## Motivation

My bachelor thesis built a privacy-preserving smart-mobility system on
**homomorphic encryption (HE)** using **Microsoft SEAL** (C++). SEAL and the
BGV/BFV schemes it implements spend almost all their time doing arithmetic in
the ring `Z_q` — integers modulo a modulus `q`. The hot loop is modular
addition, subtraction and, above all, modular multiplication, which is made fast
by **Barrett reduction** (replacing a hardware division with a multiply, a
shift, and one subtraction).

That makes `Z_q` arithmetic a perfect small target for **formal verification**:
the functions are tiny and pure, the correctness property is crisp (`result ==
(a ∘ b) mod q`), and the fast path (Barrett) is a classic place for subtle
off-by-one bugs. This project re-implements those operations in safe Rust and
pins down their correctness with three independent techniques, mirroring the
Rust-semantics / Lean verification work the library is a study for.

## API overview

All values are `u64`. A modulus `q` is **valid** iff `2 ≤ q ≤ Q_MAX` where
`Q_MAX = 2³¹ − 1`. A residue `a` is **valid for `q`** iff `a < q`. (See
[`DESIGN.md`](DESIGN.md) for why this exact bound is chosen.)

| Function | Meaning | Preconditions | Postcondition |
|---|---|---|---|
| `mod_add(a, b, q)` | `(a + b) mod q` | `q` valid; `a, b < q` | result `< q` |
| `mod_sub(a, b, q)` | `(a − b) mod q`, non-negative rep | `q` valid; `a, b < q` | result `< q` |
| `mod_mul(a, b, q)` | `(a · b) mod q` (reference, via `u128`) | `q` valid; `a, b < q` | result `< q` |
| `Barrett::new(q)` | precompute `m = ⌊2⁶² / q⌋` | `q` valid (panics otherwise) | — |
| `Barrett::barrett_reduce(x)` | `x mod q` without division | `x < q·q` | result `< q` |
| `Barrett::mul_mod_barrett(a, b)` | `(a · b) mod q`, fast path | `a, b < q` | result `< q` |

Also exported: `Q_MIN`, `Q_MAX`, `is_valid_modulus`, `is_valid_residue`.

```rust
use verified_modarith::{mod_add, Barrett};

let q = 7;
assert_eq!(mod_add(5, 4, q), 2);          // 9 ≡ 2 (mod 7)

let b = Barrett::new(q);
assert_eq!(b.mul_mod_barrett(6, 6), 1);   // 36 ≡ 1 (mod 7)
```

## Verification status

Three independent layers. "Tested" samples inputs; "Kani-proven" is exhaustive
over **all** valid inputs within the stated bounds; "Lean-proven" would be a
machine-checked theorem.

| Function | Tested | Kani-proven (bounds) | Lean-proven (theorem) |
|---|---|---|---|
| `mod_add` | ✅ | ✅ `proof_mod_add_matches_reference` — all `2 ≤ q ≤ 2³¹−1`, all `a,b < q`: `== (a+b) mod q`, `< q`, no overflow | ⏳ deferred (Step 6 not completed) |
| `mod_sub` | ✅ | ✅ `proof_mod_sub_matches_reference` — same bounds: `== (a−b) mod q`, `< q`, no overflow | ⏳ deferred |
| `mod_mul` | ✅ | ✅ `proof_mod_mul_result_in_range` — same bounds: result `< q`, no overflow | — (is itself the `u128` reference) |
| `barrett_reduce` | ✅ | ⛔ attempted, **solver did not converge** (nonlinear); run via `--cfg kani_barrett` | ⏳ deferred — intended home for this proof |
| `mul_mod_barrett` | ✅ | ⛔ same nonlinear issue; `--cfg kani_barrett` | ⏳ deferred |

**What is actually proven today:** `mod_add`, `mod_sub` and `mod_mul` are
*exhaustively* correct over the entire valid input space (Kani/CBMC, not
sampling). **What is only tested:** the Barrett fast path — thousands of random
cases pass and it matches `mod_mul` on every one, but it is not yet formally
proven. The honest reasons are in [`DESIGN.md`](DESIGN.md): CBMC does not
converge on the nonlinear `⌊x·m / 2⁶²⌋` reasoning, and the Lean/Aeneas toolchain
was not finished building in this environment. No assumption was ever weakened
to make a check pass.

## Not guaranteed

- **Not constant-time.** `mod_sub`, `mod_mul` and `barrett_reduce` branch and/or
  divide on their inputs. Running them on secret data leaks timing information.
- **Not production cryptography.** No parameter validation beyond the modulus
  bound, no RNS/NTT, no side-channel hardening, no security review.
- **Bounded domain.** Correctness is stated and proven only for valid inputs
  (`2 ≤ q ≤ 2³¹−1`, residues `< q`, Barrett inputs `< q·q`). Out-of-range inputs
  are out of contract; `Barrett::new` panics on an invalid modulus.
- **Barrett is tested, not proven** (see table above).

## Reproduce every check

```bash
# Formatting (must be clean)
cargo fmt --all -- --check

# Lints (warnings are hard errors)
cargo clippy --all-targets -- -D warnings

# Unit tests (hand-checked) + property tests (random, u128/i128 oracle)
cargo test

# Kani bounded proofs — runs the three terminating, exhaustive proofs
cargo kani

# The deferred Barrett proof attempt (expected: does NOT converge; Ctrl-C it)
RUSTFLAGS="--cfg kani_barrett" cargo kani \
    --harness proof_barrett_reduce_matches_reference
```

Tooling used: Rust stable 1.100, Kani 0.68 (CBMC 6.11), `proptest` 1 (dev-only,
no runtime dependencies). Install Kani with
`cargo install --locked kani-verifier && cargo kani setup`.

## Repository layout

```
src/lib.rs          core arithmetic + unit tests, fully documented
src/proofs.rs       Kani harnesses (#[cfg(kani)])
tests/properties.rs proptest property tests
DESIGN.md           type-width decision, the bound on q, and every finding/deferral
LEARNING.md         a from-scratch walkthrough (Barrett, the verification layers, the proofs)
CLAUDE.md           the project's non-negotiable working rules
.github/workflows/  CI: fmt, clippy, test, Kani
```

See [`LEARNING.md`](LEARNING.md) for a ground-up explanation aimed at someone
coming from Java/C++.
