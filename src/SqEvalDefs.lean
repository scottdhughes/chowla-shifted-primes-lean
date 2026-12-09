import SqModelDefs

/-!
# Frozen definitions for SqEval (the paper: Corollary cor:squares, lines 136-141; its proof,
lines 411-437)

Imports the frozen `SqModelDefs` (`Sq.b`, `SqModel.vw`, `SqModel.bC`, `SqModel.bv`, `Mob.atInt`). Only definitions;
no proofs.

* `KL` : the Landau–Ramanujan constant `K = 2^{-1/2} ∏_{q ≡ 3 (4)} (1 − q^{-2})^{-1/2}` (line 139, first product with
 the factor `1/√2`; line 141; line 425).
* `Cnu ν` : the constant `C_ν` of line 139: `K ∏_{q ≡ 3 (4), q ∤ ν} (1 − 1/(q(q−1))) ∏_{q ≡ 3 (4), q ∣ ν} (1 + 1/q)`.
 The infinite products are `∏'` over the natural numbers with the factor `1` off the primes `q ≡ 3 (mod 4)`; the
 last product is finite (the primes of `ν`). Pins `MultPin`, `KLPin`, `CnuPin`: the products converge, and the
 values are not the default value of a divergent `∏'`.
* `SqStep` : HYPOTHESIS (proved by the top-level audit, outside the stage, from the audited results of the earlier
 stages): the step (eq:squaresmodel), line 413, uniformly in the model parameter `w` in the range
 `L^B ≤ w ≤ exp(L^{1/2})`, in the indexing of the frozen `SqModel.SqModelBody`: the model sum is over
 `1 ≤ n ≤ x` with `(n, 2|ν|) = 1`, at the arguments `N = n + ν ≥ 1`. `B` may be any real number.
* `LandauShanks` : a NAMED INPUT (literature): Landau's theorem with an error term,
 `|#{1 ≤ n ≤ Y : n a sum of two squares} − K Y (log Y)^{-1/2}| ≤ C Y (log Y)^{-3/2}` for `Y ≥ 2` (line 425).
* `SqEvalBody` : Corollary cor:squares. "Sum of two squares of integers" is read for the integer `p + ν`
 (so `p + ν = 0` counts and negative values do not); the relative error `O((log x)^{-1/4+η})` of line 137 is
 written as the absolute error `K x (log x)^{-7/4+η}`.
-/

namespace SqEval

open Finset

/-- The factor at `q` of the Landau–Ramanujan constant: `(1 − q^{-2})^{-1/2}` at the primes `q ≡ 3 (mod 4)`. -/
noncomputable def kFac (q : ℕ) : ℝ :=
  if q.Prime ∧ q % 4 = 3 then (1 - 1 / (q : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) else 1

/-- The Landau–Ramanujan constant `K = 2^{-1/2} ∏_{q ≡ 3 (4)} (1 − q^{-2})^{-1/2}`. -/
noncomputable def KL : ℝ := (1 / Real.sqrt 2) * ∏' q : ℕ, kFac q

/-- The factor `1 − 1/(q(q−1))` at the primes `q ≡ 3 (mod 4)` not dividing `ν`. -/
noncomputable def aFac (ν : ℤ) (q : ℕ) : ℝ :=
  if q.Prime ∧ q % 4 = 3 ∧ ¬ (q : ℤ) ∣ ν then 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)) else 1

/-- The constant `C_ν` of Corollary cor:squares (line 139). -/
noncomputable def Cnu (ν : ℤ) : ℝ :=
  KL * (∏' q : ℕ, aFac ν q) *
    ∏ q ∈ ν.natAbs.primeFactors.filter (fun q : ℕ => q % 4 = 3), (1 + 1 / (q : ℝ))

/-- HYPOTHESIS: the step (eq:squaresmodel), line 413, uniformly in `w`. -/
def SqStep : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → η < 1 / 2 → ν ≠ 0 →
    ∃ B K x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt SqModel.bC ((p : ℤ) + ν) -
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n (2 * ν.natAbs)),
            Mob.atInt (SqModel.bv ν w) ((n : ℤ) + ν)‖ ≤
        K * x * Real.log x ^ (-(3 / 4 : ℝ) + η)

/-- NAMED INPUT: Landau's theorem with an error term (line 425). -/
def LandauShanks : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
    |∑ n ∈ Icc 1 ⌊Y⌋₊, Sq.b n - KL * Y * Real.log Y ^ (-(1 / 2 : ℝ))| ≤
      C * Y * Real.log Y ^ (-(3 / 2 : ℝ))

open Classical in
/-- The number of primes `p ≤ x` for which `p + ν` is a sum of two squares of integers. -/
noncomputable def count (ν : ℤ) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ ∃ u v : ℤ, (p : ℤ) + ν = u ^ 2 + v ^ 2)).card

/-- Corollary cor:squares (lines 136-140). -/
def SqEvalBody : Prop :=
  ∀ (η : ℝ) (ν : ℤ), 0 < η → ν ≠ 0 →
    ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      |(count ν x : ℝ) - Cnu ν * x * Real.log x ^ (-(3 / 2 : ℝ))| ≤
        K * x * Real.log x ^ (-(7 / 4 : ℝ) + η)

/-- Target: Corollary cor:squares from the model step and Landau's theorem. -/
def MainSqEval : Prop := SqStep → LandauShanks → SqEvalBody

/-- Pin: the infinite products converge. -/
def MultPin : Prop := Multipliable kFac ∧ ∀ ν : ℤ, ν ≠ 0 → Multipliable (aFac ν)

/-- Pin: `K > 3/4` (a divergent product would give `1/√2 < 3/4`; the value is `0.7642…`), and `K < 1`. -/
def KLPin : Prop := 3 / 4 < KL ∧ KL < 1

/-- Pin: values of `C_ν`: `25/36 K ≤ C_1 ≤ 5/6 K` (the factor at `q = 3` is `5/6`); at `ν = 3` the factor `5/6`
becomes `4/3`; `5 ≡ 1 (mod 4)` changes nothing; `C_ν` depends on the set of primes `q ≡ 3 (mod 4)` of `ν` only. -/
def CnuPin : Prop :=
  25 / 36 * KL ≤ Cnu 1 ∧ Cnu 1 ≤ 5 / 6 * KL ∧ Cnu 3 = 8 / 5 * Cnu 1 ∧ Cnu 5 = Cnu 1 ∧
    Cnu (-3) = Cnu 3 ∧ Cnu 9 = Cnu 3

/-- Pin: the count at small arguments: for `ν = 1`, `p ≤ 10`: `p + 1 ∈ {3, 4, 6, 8}`, two sums of two squares;
for `ν = -2`, `p ≤ 3`: `p − 2 ∈ {0, 1}`, both counted; for `ν = -3`, `p ≤ 3`: `p − 3 ∈ {−1, 0}`, one counted. -/
def CountPin : Prop := count 1 10 = 2 ∧ count (-2) 3 = 2 ∧ count (-3) 3 = 1

end SqEval
