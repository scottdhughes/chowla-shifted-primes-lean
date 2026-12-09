import Mathlib

/-!
# Frozen definitions: the Bombieri-Vinogradov theorem as a hypothesis

Imports Mathlib only. Only definitions; no proofs. Nothing here depends on any other file of the formalization.

* `piAP q a y = π(y; q, a)`, the number of primes `p ≤ y` with `p ≡ a (mod q)` (as natural numbers, `p % q = a % q`).
* `BVIn` : the Bombieri-Vinogradov theorem in the classical form with the maximum over `y ≤ x` and over the reduced
 classes inside the sum over the moduli, compared with `π(y)/φ(q)`: for every `A > 0` there are `B > 0` and `K` such
 that for every real `x ≥ 2`, every choice of a class `a q` coprime to `q` and of a height `0 ≤ y q ≤ x` for each
 modulus,
 `∑_{1 ≤ q ≤ √x (log x)^{-B}} |π(y_q; q, a_q) - π(y_q)/φ(q)| ≤ K x (log x)^{-A}`.
 (The maximum over `y` and `a` is the supremum over the choice functions.) `π(y) = piAP 1 1 y`.

`BVIn` is taken as a hypothesis by modules importing this file and is discharged at the top-level audit
by the proved Bombieri-Vinogradov formalization in `vendor/bv_goldbach/` (via `OwnerBVBridge.lean`).
-/

namespace BV

open Finset

/-- `π(y; q, a)`: the number of primes `p ≤ y` with `p ≡ a (mod q)`. -/
noncomputable def piAP (q a : ℕ) (y : ℝ) : ℝ :=
  (((Icc 1 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ p % q = a % q).card : ℝ)

/-- The Bombieri-Vinogradov theorem, with the maximum over `y ≤ x` and over the reduced classes. -/
def BVIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, Nat.Coprime (a q) q) → ∀ y : ℕ → ℝ, (∀ q, 0 ≤ y q ∧ y q ≤ x) →
      ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
        |piAP q (a q) (y q) - piAP 1 1 (y q) / (q.totient : ℝ)| ≤ K * x / Real.log x ^ A

/-- Pin on `piAP`: `π(20; 4, 1) = 3` (5, 13, 17); `π(10) = 4`; the end is included (`π(2; 3, 2) = 1`); the class is
reduced modulo `q` and the height is rounded down (`π(23/2; 3, 5) = 3`: 2, 5, 11); `π(21/2) = 4`; a negative height
gives `0`. -/
def PiPin : Prop :=
  piAP 4 1 20 = 3 ∧ piAP 1 1 10 = 4 ∧ piAP 3 2 2 = 1 ∧ piAP 3 5 (23 / 2) = 3 ∧ piAP 1 1 (21 / 2) = 4 ∧
    piAP 4 1 (-1) = 0

end BV
