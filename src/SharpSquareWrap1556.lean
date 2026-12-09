import SharpPlan
import SharpSquare1552

namespace SharpSquareWrap1556

theorem main : SharpPlan.SqfreeShift := by
  classical
  intro hBV hD ν hν
  obtain ⟨c, x2, hc, h⟩ := SharpSquare1552.squarefree_shifted_primes_explicit hBV hD ν hν
  refine ⟨c, x2, hc, ?_⟩
  intro x hx
  have hset : ((SharpPlan.Qset ν x).filter fun q : ℕ =>
      Squarefree (SharpPlan.shiftNat ν q)) =
      ((Finset.Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat).filter fun q : ℕ =>
        q.Prime ∧ x / 2 < (q : ℝ) ∧ Squarefree (((q : ℤ) - ν).toNat)) := by
    unfold SharpPlan.Qset SharpPlan.shiftNat
    ext q
    simp only [Finset.mem_filter]
    tauto
  change c * x / Real.log x ≤ (((SharpPlan.Qset ν x).filter fun q : ℕ =>
    Squarefree (SharpPlan.shiftNat ν q)).card : ℝ)
  rw [hset]
  exact h x hx

end SharpSquareWrap1556
