import SharpPlanRoot
import SharpAvgWrap1556
import SharpSquareWrap1556
import SharpRoughWrap1557
import OwnerSharpHyps

/-!
Audit term for Sharp. The stage's verified proofs are for the two roots (with the plan's three
intermediates as hypotheses) and for the three intermediates. Here they are put together into ONE term for each frozen
target, and then composed with the kernel-checked inputs: the two sentences of Proposition prop:sharp with no hypothesis.
-/

namespace AuditSharp

/-- The frozen first target, from the recorded files alone. -/
theorem main1 : Sharp.Main1 := SharpPlanRoot.main1 SharpAvgWrap1556.main SharpSquareWrap1556.main

/-- The frozen second target, from the recorded files alone. -/
theorem main2 : Sharp.Main2 := SharpPlanRoot.main2 SharpAvgWrap1556.main SharpRoughWrap1557.main

/-- First sentence of prop:sharp, no hypothesis. -/
theorem body1 : Sharp.Body1 := OwnerSharpHyps.final1 main1

/-- Second sentence of prop:sharp (every real `w ≤ exp((log x)^(1/2))`), no hypothesis. -/
theorem body2 : Sharp.Body2 := OwnerSharpHyps.final2 main2

/-- The first sentence written out (own text, no `Sharp.Body1`). -/
theorem body1_explicit :
    ∀ ν : ℤ, ν ≠ 0 → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∃ f : ℕ → ℂ,
      (f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
        c * x / Real.log x ≤
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
            (if 0 < (n : ℤ) + ν then f ((n : ℤ) + ν).toNat else 0)).re := body1

/-- The second sentence written out (own text, no `Sharp.Body2`). -/
theorem body2_explicit :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x0 : ℝ, 0 < c ∧ ∀ x : ℝ, x0 ≤ x → ∀ w : ℝ,
      w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) → ∃ f : ℕ → ℂ,
        (f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, f n = 1 ∨ f n = -1) ∧
          c * x / Real.log x ≤
            ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ((Real.log (p : ℝ) : ℝ) : ℂ) *
                  (if 0 < (p : ℤ) + ν then f ((p : ℤ) + ν).toNat else 0) -
                ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Moduli.Lw w n : ℝ) : ℂ) *
                  (if 0 < (n : ℤ) + ν then f ((n : ℤ) + ν).toNat else 0)‖ := body2

/-- Theorem thm:mobius is sharp: no bound `o(x / log x)` uniform in `f`. -/
theorem mob_sharp (ν : ℤ) (hν : ν ≠ 0) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ f : ℕ → ℂ, Mob.MultD f →
        ‖OwnerSharpBridge.mobExpr f ν x‖ ≤ ε * x / Real.log x := OwnerSharpHyps.mob_sharp main1 ν hν

/-- Theorem thm:cramer is sharp for even shifts, whatever `B0` is. -/
theorem cram_sharp (B0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) (hev : Even ν) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (f : ℕ → ℂ) (w : ℝ), Mob.MultD f →
        Real.log x ^ B0 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        ‖OwnerSharpBridge.cramExpr f w ν x‖ ≤ ε * x / Real.log x := OwnerSharpHyps.cram_sharp main2 B0 ν hν hev

end AuditSharp
