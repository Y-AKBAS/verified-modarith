# LEARNING.md

A ground-up explanation of this project, written for someone comfortable with
Java/Kotlin/C++ but new to Rust, Kani, Lean, and formal verification. Read it
top to bottom; each section assumes the previous one.

---

## 1. How Barrett reduction works (with a worked example)

### The problem

In homomorphic encryption we multiply residues mod `q` constantly:
`c = (a * b) mod q`. The `mod` is the expensive part — integer **division** is
one of the slowest instructions on a CPU, often 20–40× a multiply. Barrett
reduction removes the division from the hot loop by doing a one-time setup per
modulus.

### The idea

`x mod q = x − ⌊x / q⌋ · q`. So if we can get the quotient `⌊x / q⌋` cheaply, we
avoid division. Barrett approximates `1/q` by the **precomputed integer**

```
m = ⌊ 2^k / q ⌋          (k is a fixed shift; in this crate k = 62)
```

Then `x / q ≈ x · m / 2^k`, and dividing by `2^k` is just a **right shift**. So
the estimated quotient is

```
t = ⌊ (x · m) >> k ⌋
```

`m` is a touch too small (we floored it), so `t` can be one short of the true
quotient `Q = ⌊x/q⌋`. The fix is a single conditional subtraction at the end.

### Why one correction is always enough (the key fact)

With `m = ⌊2^k/q⌋` and `x < q²  ≤ 2^k`, you can show `Q − 1 ≤ t ≤ Q`. So
`r = x − t·q` is in `[0, 2q)`, and **one** `if r ≥ q { r −= q }` lands it in
`[0, q)`. (Full derivation in `DESIGN.md`. This crate picks `q < 2³¹` and
`k = 62 = 2·31` precisely so that `q² < 2^k`, which is what makes "one
correction" true with no edge case.)

### Worked example by hand

Real code uses `k = 62`, which gives huge numbers, so here is the *same
algorithm* scaled down to `k = 6` so you can check it on paper. Take `q = 7`
(note `7² = 49 ≤ 2⁶ = 64`, so the one-correction fact applies).

Setup once:
```
m = ⌊ 2⁶ / 7 ⌋ = ⌊ 64 / 7 ⌋ = ⌊ 9.14 ⌋ = 9
```

Reduce `x = 36` (this is `6·6`, the "square the max residue" case):
```
t = ⌊ (36 · 9) >> 6 ⌋ = ⌊ 324 / 64 ⌋ = ⌊ 5.06 ⌋ = 5
r = 36 − 5·7 = 36 − 35 = 1
1 < 7  → no correction.     Result = 1.   Check: 36 mod 7 = 1 ✓
```

Now a case that *needs* the correction, `x = 28` (`= 4·7`, so the answer is 0):
```
Q = ⌊28 / 7⌋ = 4   (the true quotient)
t = ⌊ (28 · 9) >> 6 ⌋ = ⌊ 252 / 64 ⌋ = ⌊ 3.9375 ⌋ = 3   (= Q − 1, undershot by one)
r = 28 − 3·7 = 28 − 21 = 7
7 ≥ 7  → correct once: r = 7 − 7 = 0.    Result = 0.   Check: 28 mod 7 = 0 ✓
```

That second example is exactly the off-by-one Barrett bug class that formal
verification is meant to catch: forget the correction, or use `>` instead of
`≥`, and you return `7` — a value that is not even a valid residue.

---

## 2. Testing vs property testing vs model checking vs theorem proving

Four tools, increasing in strength and cost. This project uses the first three
and documents the fourth.

| Technique | What it checks | Coverage | Cost | In this repo |
|---|---|---|---|---|
| **Unit test** | one hand-picked input → expected output | the cases you thought of | trivial | `src/lib.rs` `#[test]`s |
| **Property test** | an invariant holds on *random* inputs | thousands of samples | cheap | `tests/properties.rs` (proptest) |
| **Model checking** | an invariant holds on *all* inputs in a bounded domain, by symbolic exploration | exhaustive within bounds | seconds–minutes, can blow up | `src/proofs.rs` (Kani/CBMC) |
| **Theorem proving** | a theorem holds for *all* inputs, unbounded, machine-checked | total | high (human effort) | planned via Lean/Aeneas (`DESIGN.md`) |

Analogy for a Java developer:

- A **unit test** is `assertEquals(2, modAdd(5, 4, 7))`.
- A **property test** is jqwik/QuickCheck: "for 4000 random valid `(a,b,q)`,
  `modAdd` equals a slow reference." A counterexample *disproves*; passing does
  **not** prove.
- **Model checking** (Kani) hands the function to an SMT/SAT solver that reasons
  about *every* bit-pattern at once. If it says SUCCESS, there is genuinely no
  input in the bounded domain that violates the assertion. It can prove
  *absence* of bugs — but only within bounds, and it can time out.
- **Theorem proving** (Lean) is a human writing a mathematical proof that a
  computer checks step by step. No bounds, no sampling — but you do the
  intellectual work, and the machine refuses to believe anything you have not
  justified (no `sorry`).

The layers are complementary: tests catch mistakes in *seconds* during
development; Kani upgrades the ones it can to exhaustive guarantees; theorem
proving reaches the nonlinear facts (like Barrett) that the solver chokes on.

---

## 3. How each Kani harness works, line by line

A Kani harness is an ordinary Rust function marked `#[kani::proof]`. The trick
is `kani::any::<T>()`, which returns a **symbolic** value — think "a `T` whose
bits are all unknown variables the solver controls," not a random number. Kani
then proves every assertion holds for *all* concrete values those variables
could take. `kani::assume(cond)` tells the solver to only consider inputs where
`cond` is true — this is how we encode preconditions.

Two shared helpers (`src/proofs.rs`):

```rust
fn any_modulus() -> u64 {
    let q: u64 = kani::any();            // q is an arbitrary u64...
    kani::assume(Q_MIN <= q && q <= Q_MAX); // ...restricted to a VALID modulus
    q
}
fn any_residue(q: u64) -> u64 {
    let a: u64 = kani::any();            // a is an arbitrary u64...
    kani::assume(a < q);                 // ...restricted to a valid residue
    a
}
```

These assumptions are *exactly* the documented preconditions — nothing narrower.

### `proof_mod_add_matches_reference`

```rust
let q = any_modulus();                   // ∀ valid q
let a = any_residue(q);                  // ∀ a < q
let b = any_residue(q);                  // ∀ b < q
let got  = mod_add(a, b, q);             // the function under test
let want = ((a as u128 + b as u128) % q as u128) as u64;  // independent oracle
assert!(got == want);                    // claim 1: matches the oracle
assert!(got < q);                        // claim 2: result is a valid residue
```

Line by line: we let the solver pick any valid `q`, `a`, `b`; compute the real
result and, separately, a **trusted reference** in `u128` (wide enough that
`a + b` cannot overflow, so the reference is obviously `(a+b) mod q`); then
assert they agree and that the output is in range. Kani *also* automatically
inserts checks that `mod_add`'s own `a + b` does not overflow a `u64` and that
no indexing/panic occurs — that is why the summary shows 8 checks, not 2. Result:
SUCCESSFUL over the whole domain in ~0.3 s.

### `proof_mod_sub_matches_reference`

Identical shape. The oracle is `(a as i128 - b as i128).rem_euclid(q as i128)` —
signed, because `a − b` can be negative, and `rem_euclid` returns the
non-negative representative. Using a *different* computation path from the
implementation is deliberate: if both used the same trick, a bug could hide in
both. SUCCESSFUL over the whole domain.

### `proof_mod_mul_result_in_range`

`mod_mul` *is* the `u128` reference, so comparing it to a `u128` oracle would be
circular. What is still worth proving — and what this harness proves for all
valid inputs — is that it never overflows/panics and the result is always
`< q`. Those are the two real failure modes for the reference.

### `proof_barrett_reduce_matches_reference` / `proof_mul_mod_barrett_equals_mod_mul` (deferred)

Same pattern — pick valid `q`, pick `x < q·q`, assert `barrett_reduce(x) == x %
q` and `< q`. These are *correct statements*, but CBMC does not converge: the
estimate `⌊x·m / 2⁶²⌋` couples a symbolic `u128` multiply with the symbolic
quotient `m`, i.e. **nonlinear** arithmetic, which bit-vector solvers handle
badly. Rather than cheat (shrinking `q` would make it pass but prove almost
nothing), they are gated behind `#[cfg(kani_barrett)]`, left runnable, and
documented as deferred to Lean. Run them explicitly with:

```bash
RUSTFLAGS="--cfg kani_barrett" cargo kani --harness proof_barrett_reduce_matches_reference
```

---

## 4. How each Lean proof works, step by step

**Not completed in this environment** — see `DESIGN.md`, Step 6. The Aeneas
toolchain (Charon + Aeneas + Lean `v4.36.0`) was partially bootstrapped (OCaml
5.3.0 built) but the extraction and proofs were deferred, so there are no Lean
proofs to walk through yet. When done, this section will explain, tactic by
tactic, the proof that `mod_add` returns `(a + b) % q` and the attempt at
`barrett_reduce`.

What the plan *would* look like, briefly, so the gap is clear: `charon` compiles
the crate to an `.llbc` intermediate; `aeneas -backend lean` translates each
function into a pure Lean function plus the proof obligations Aeneas generates
for non-overflow; you then prove, e.g.,
`theorem mod_add_spec (a b q) (ha : a < q) (hb : b < q) (hq : 2 ≤ q) : mod_add a
b q = (a + b) % q` using tactics like `simp [mod_add]`, `omega` (linear integer
arithmetic — enough for add/sub), and for Barrett `nlinarith` plus the
hand-proved `Q − 1 ≤ t ≤ Q` lemma from `DESIGN.md`.
