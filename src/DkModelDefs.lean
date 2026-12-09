import TitchDefs

/-!
# Frozen definitions for DkModel (the paper: Lemma lem:dkmodel, lines 354-359; its proof,
lines 361-371)

Imports the frozen `TitchDefs` only (`Titch.dk`, `Titch.Q`, `Titch.DkTwistBody`, `Titch.TailBody`). Only definitions;
no proofs. The definitions `cZ`, `Lw`, `atInt` below are copies, expression for expression, of `Rough.cZ`,
`Cof2.Lw` (with `ArcsMS.RZ` unfolded) and `Mob.atInt` of the earlier stages, so that this file does not import
the earlier chain; the top-level audit has checked in Lean, outside the stage, that the copies and the three hypotheses
below are the originals (by `rfl`).

* `cZ w = ∏_{p ≤ w} p/(p − 1)`; `Lw w n = Λ_w(n)` (line 61): `cZ w` if no prime `p ≤ w` divides `n`, else `0`.
* `atInt f m` : `f(m)` for an integer `m ≥ 1`, and `0` for `m ≤ 0`.
* `DkModelBody` : Lemma lem:dkmodel. The condition `2 ≤ w` is the paper's standing convention (line 60: `Λ_w` is
 introduced for `w ≥ 2`), written out. It is needed: for `h = ±1`, `k ≥ 2`, `1 < w < 2` no prime is `≤ w`, the
 formula gives `Λ_w = 1`, and the left side has leading coefficient `1/(k−1)!`, not `A_{k,h}(1)/(k−1)!`.
* Hypotheses of the target (not proved here): `Titch.DkTwistBody`, `Titch.TailBody` (the two targets of
 DkRes); `RecipAbs` (`∑_{p ≤ y} 1/p = log log y + O(1)`; a copy of `TruncPlan.RecipAbs` of
 Trunc); `DkMoment` (`∑_{m ≤ M} d_C(m)² ≤ M (1 + log M)^{C²−1}`; a copy of `Trunc.DCMoment`); `CZLog`
 (`cZ(w) ≤ D L` for `w ≤ e^L`; a copy of `TruncPlan.CZLog`).
-/

namespace DkModel

open Finset

/-- `∏_{p ≤ w} p/(p − 1)`. -/
noncomputable def cZ (w : ℝ) : ℝ := ∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

/-- The model `Λ_w` (line 61). -/
noncomputable def Lw (w : ℝ) (n : ℕ) : ℝ := cZ w * (if ∀ p ∈ n.primeFactors, w < (p : ℝ) then 1 else 0)

/-- `f(m)` for an integer `m ≥ 1`, and `0` for `m ≤ 0`. -/
noncomputable def atInt (f : ℕ → ℂ) (m : ℤ) : ℂ := if 0 < m then f m.toNat else 0

/-- `∑_{p ≤ y} 1/p = log log y + O(1)` for `y ≥ 2`. -/
def RecipAbs : Prop :=
  ∃ D : ℝ, ∀ y : ℝ, 2 ≤ y →
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - Real.log (Real.log y)| ≤ D

/-- The second moment of `d_C`. -/
def DkMoment : Prop :=
  ∀ C M : ℕ, 1 ≤ C →
    ∑ m ∈ Icc 1 M, (((ArithmeticFunction.zeta ^ C : ArithmeticFunction ℕ) m : ℕ) : ℝ) ^ 2 ≤
      (M : ℝ) * (1 + Real.log M) ^ (C ^ 2 - 1)

/-- `cZ(w) ≤ D L` for `w ≤ e^L`, `L ≥ 1`. -/
def CZLog : Prop := ∃ D : ℝ, ∀ L w : ℝ, 1 ≤ L → w ≤ Real.exp L → cZ w ≤ D * L

/-- Lemma lem:dkmodel (lines 354-359); `2 ≤ w` is the convention of line 60. -/
def DkModelBody : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ K x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Lw w n : ℝ) : ℂ) * atInt (Titch.dk k) ((n : ℤ) + h) -
        (x : ℂ) * Titch.Q k h (Real.log x)‖ ≤
      K * (x * Real.log x ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x * Real.exp (-(Real.log x) / (9 * (k : ℝ) * Real.log w)))

/-- Target: Lemma lem:dkmodel from the two analytic facts and three classical estimates. -/
def MainDkModel : Prop :=
  Titch.DkTwistBody → Titch.TailBody → RecipAbs → DkMoment → CZLog → DkModelBody

/-- Pin: values of `Λ_w`: `Λ_3(1) = Λ_3(5) = 3`, `Λ_3(6) = 0`, `Λ_w = 1` on the positive integers for `1 ≤ w < 2`. -/
def LwPin : Prop :=
  Lw 3 1 = 3 ∧ Lw 3 5 = 3 ∧ Lw 3 6 = 0 ∧ ∀ (w : ℝ) (n : ℕ), 1 ≤ w → w < 2 → 1 ≤ n → Lw w n = 1

/-- Pin: for `k = 1` the lemma says `∑_{n ≤ x} Λ_w(n) = x + O_h(x/w + x exp(−L/(9 log w)))` (the terms with
`n + h ≤ 0` are omitted on the left). -/
def OnePin : Prop :=
  DkModelBody → ∀ h : ℤ, h ≠ 0 → ∃ K x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + h), Lw w n - x| ≤
      K * (x / w + x * Real.exp (-(Real.log x) / (9 * Real.log w)))

/-- Pin: the range of `w` is not empty for large `x`: `w = (log x)^B` is in it. -/
def RangePin : Prop :=
  ∀ (h : ℤ) (B : ℝ), 1 ≤ B → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    2 ≤ Real.log x ^ B ∧ ((|h| : ℤ) : ℝ) < Real.log x ^ B ∧
      Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ))

end DkModel
