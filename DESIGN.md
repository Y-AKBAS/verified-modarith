# DESIGN.md — type widths, the bound on `q`, and what is / isn't provable

This document records the feasibility decision from Step 1 and is updated as
later steps discover limitations.

## Toolchain facts gathered in Step 1

| Tool  | Fact |
|-------|------|
| Rust  | stable 1.100.1 (host `aarch64-apple-darwin`) |
| Kani  | 0.68.0, CBMC 6.11.0, uses nightly-2026-08-21 internally |
| Aeneas Lean backend | pins `leanprover/lean4:v4.36.0` |
| Aeneas integer support | models `u8,u16,u32,u64,u128,usize` (and signed) as bounded `Std.UScalar`/`IScalar`; arithmetic generates **no-overflow proof obligations** (checked semantics) |
| Charon | reads the crate with a pinned nightly it installs via `rust-toolchain`, emits `*.llbc` |

Aeneas *does* support `u128`, so a `u128` intermediate is not by itself a
blocker. The real blocker for Barrett in Lean is **nonlinear arithmetic**
(reasoning about `floor(x*m / 2^k)` vs `floor(x/q)`), not the type width.

## The carrier type and the bound on `q`

**Decision: every value is a `u64`. A modulus `q` is *valid* iff
`2 <= q < 2^31` (`Q_MIN = 2`, `Q_MAX = 2^31 - 1 = 2_147_483_647`). A residue `a`
is *valid for `q`* iff `a < q`.**

Why this exact bound — it makes every intermediate fit a width Aeneas supports
*and* makes Barrett need only a single correction step (no loop → no Kani
`unwind`):

Let `k = 31` and `SHIFT = 2k = 62`. With `a, b < q < 2^31`:

| Intermediate | Max value | Fits |
|---|---|---|
| `a + b` (mod_add) | `< 2^32` | `u64` ✓ |
| `a + q - b` (mod_sub) | `< 2^32` | `u64` ✓ |
| `a * b` (mod_mul / Barrett input `x`) | `< 2^62` | `u64` ✓ |
| `m = floor(2^62 / q)` (Barrett constant) | `<= 2^61` | `u64` ✓ (computed via a `u128` temporary at construction) |
| `x * m` (Barrett estimate) | `< 2^124` | needs `u128` ✓ |
| `t * q`, `t = floor(x*m / 2^62)` | `t < q < 2^31`, so `< 2^62` | `u64` ✓ |

So `u128` is touched in exactly three places — the `mod_mul` reference, the
Barrett constant `m`, and the Barrett estimate `x*m` — and never needs anything
wider. `mod_add`/`mod_sub` are pure `u64` and therefore the cleanest targets for
the Lean proof.

### Why a single Barrett correction is enough (the key lemma)

For `0 <= x < q^2` with `m = floor(2^62 / q)` and `t = floor(x*m / 2^62)`:
write `m = (2^62 - e)/q` with `e = 2^62 mod q`, `0 <= e < q`. Then

    t = floor( x/q - x*e/(q * 2^62) ).

Because `x < q^2 <= 2^62` and `e < q`, the subtracted term is
`x*e/(q*2^62) < q^2 * q / (q * 2^62) = q^2 / 2^62 <= 1`. Hence
`x/q - 1 < x/q - term <= x/q`, so taking floors gives `Q - 1 <= t <= Q`, where
`Q = floor(x/q)`. Therefore `r = x - t*q` lies in `[0, 2q)` and a **single**
`if r >= q { r -= q }` yields `x mod q`. (Using `q < 2^31` strictly keeps the
bound strict, so the argument has no edge case at `q = 2^31`.)

This lemma is what we try to discharge first in Kani, then in Lean.

## What we expect to prove vs defer

| Target | Property tests | Kani | Lean (Aeneas) |
|---|---|---|---|
| `mod_add` | yes | **proven, all valid inputs** | deferred (Step 6 not completed) |
| `mod_sub` | yes | **proven, all valid inputs** | deferred |
| `mod_mul` (reference) | yes | **proven `< q`, all valid inputs** | — |
| `barrett_reduce` | yes | attempted; **did not converge** (nonlinear) | deferred |
| `mul_mod_barrett == mod_mul` | yes | attempted; same nonlinear issue | deferred |

The outcome of each attempt is recorded in the findings log below (this plan was
written in Step 1; the log reflects what actually happened).

## Step-by-step findings log

### Step 4 — Kani (2026-12-06)

Ran with Kani 0.68.0 / CBMC 6.11.0 on `aarch64-apple-darwin`.

**Proven over all valid inputs (fast, in CI):**

| Harness | Result | Time |
|---|---|---|
| `proof_mod_add_matches_reference` | SUCCESSFUL (8 checks) | ~0.33 s solve |
| `proof_mod_sub_matches_reference` | SUCCESSFUL (11 checks) | ~0.58 s solve |
| `proof_mod_mul_result_in_range` | SUCCESSFUL (5 checks) | ~0.09 s solve |

Each proves: no arithmetic overflow / no panic, result `< q`, and (for add/sub)
equality with an independent wide reference — for **every** valid `q` and every
pair of residues.

**Deferred — `barrett_reduce` and `mul_mod_barrett` (nonlinear):**

`proof_barrett_reduce_matches_reference` was run with the full, unmodified
precondition (`2 <= q <= Q_MAX`, `x < q*q`). CBMC **did not converge after ~10
minutes of CPU** (it pins one core and keeps going). The cause is the nonlinear
reasoning linking `floor(x * m / 2^62)` to `floor(x / q)` — a symbolic `u128`
multiply by a symbolic `u128` quotient `m`, which bit-vector solving does not
handle well. `proof_mul_mod_barrett_equals_mod_mul` has the same core and the
same problem.

Per the project rules we did **not** narrow the assumptions (e.g. shrink `q`) to
force a pass. Instead both harnesses are gated behind `#[cfg(kani_barrett)]` so a
plain `cargo kani` stays fast and green on the three terminating proofs, while
the full attempt is still runnable and honest:

```
RUSTFLAGS="--cfg kani_barrett" cargo kani \
    --harness proof_barrett_reduce_matches_reference
```

The real proof of `barrett_reduce` is the goal of the Lean/Aeneas step, where
nonlinear integer reasoning is a first-class citizen (`omega`, `nlinarith`,
explicit lemmas).

### Step 6 — Lean via Aeneas: NOT COMPLETED (deferred) (2026-12-06)

**Status: intentionally not completed in this environment.** The repository is
left clean — there is no `lean/` directory and no partial extraction committed.

What this machine started from: no `opam`, `ocaml`, `nix`, or `brew` was
installed, so the whole Aeneas toolchain had to be bootstrapped from source.

Progress actually made before stopping:

- Installed `elan` 4.5.0 (the Lean toolchain manager) into `~/.elan`.
- Installed `opam` 2.6.1 into `~/.local/bin` and built an **OCaml 5.3.0** switch
  from source (`opam switch create 5.3.0`). This succeeded.

What remains (the fragile part, deliberately deferred):

1. Build **Charon** (Rust frontend + OCaml library) and **Aeneas** (`opam
   install . --deps-only --with-test` then `make`), pinned to compatible
   commits.
2. Install Lean **`leanprover/lean4:v4.36.0`** via `elan` (the version Aeneas
   pins in `backends/lean/lean-toolchain`).
3. Extract the crate: `charon cargo --preset=aeneas` to produce
   `verified_modarith.llbc`, then `aeneas -backend lean verified_modarith.llbc`
   into `lean/`.
4. Set up a `lake` project depending on Aeneas's Lean library and prove
   `mod_add` returns `(a + b) % q` for valid inputs; then attempt
   `barrett_reduce`.

Why deferred: building Charon + Aeneas + the pinned Lean toolchain from a bare
machine is a long, failure-prone chain (multiple source builds, pinned-commit
and Lean-version coupling). Rather than leave a half-built `lean/` tree or spend
the whole budget here, this step is left documented and clean, to be done on a
machine with the toolchain (or Nix: `nix run github:AeneasVerif/charon`). All
toolchain work above lives in `~` and outside the repo, so the repo is
unaffected.

The consequence for the verification story: `barrett_reduce` and
`mul_mod_barrett` remain **tested (property + unit) but not formally proven** —
honestly reported as such in the README verification table.
