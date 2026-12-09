import WeightedDefs
import TitchDefs

/-!
# Statement of Corollary cor:titchmarsh for the top-level audit's proof (the paper: Corollary cor:titchmarsh, lines
112-117, its proof lines 373-375; Lemma lem:dkmodel, lines 354-359)

In this file, this module proves `MainTitch` at the top-level audit, and the sub-modules only
audits the statement `TitchBody` against the paper.

Imports by name the frozen `WeightedDefs` (Theorem thm:divisor in the form of Theorem thm:cramer is
`Weighted.DivCramBody`; `Cof2.Lw w` is `Λ_w`; `Mob.atInt` omits nonpositive arguments) and the frozen `TitchDefs`
(`Titch.dk`, `Titch.Q`, `Titch.DkTwistBody`, `Titch.TailBody`). Only definitions; no proofs.

* `DkModelBody` : Lemma lem:dkmodel, with the paper's convention `w ≥ 2` (line 60) written out.
* `TitchBody` : Corollary cor:titchmarsh, for every `η > 0`.
* `TauPin` : `Titch.dk k n` is the cast of `TypeI.tau k n`.
-/

namespace Titch

open Finset

/-- Pin: `dk k n` is `TypeI.tau k n`. -/
def TauPin : Prop := ∀ k n : ℕ, dk k n = ((TypeI.tau k n : ℕ) : ℂ)

/-- Lemma lem:dkmodel (lines 354-359); `2 ≤ w` is the convention of line 60. -/
def DkModelBody : Prop :=
  ∀ (k : ℕ) (h : ℤ), 1 ≤ k → h ≠ 0 → ∃ K x0 : ℝ, ∀ x w : ℝ, x0 ≤ x → 2 ≤ w → ((|h| : ℤ) : ℝ) < w →
    w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((Cof2.Lw w n : ℝ) : ℂ) * Mob.atInt (dk k) ((n : ℤ) + h) -
        (x : ℂ) * Q k h (Real.log x)‖ ≤
      K * (x * Real.log x ^ (k - 1) * Real.log w ^ (k - 1) / w +
        x * Real.exp (-(Real.log x) / (9 * (k : ℝ) * Real.log w)))

/-- Corollary cor:titchmarsh (lines 112-117). -/
def TitchBody : Prop :=
  ∀ (k : ℕ) (h : ℤ) (η : ℝ), 1 ≤ k → h ≠ 0 → 0 < η → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt (dk k) ((p : ℤ) + h) -
        (x : ℂ) * Q k h (Real.log x)‖ ≤
      K * x * Real.log x ^ ((k : ℝ) / 2 - 1 + η)

/-- The corollary from Theorem thm:divisor and the lemma (proof of the corollary, lines 373-375). -/
def MainTitch : Prop := Weighted.DivCramBody → DkModelBody → TitchBody

end Titch
