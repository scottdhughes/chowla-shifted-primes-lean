import SqEvalPlan
import ConvProduct1458
import ConvGcd1458
import ConvWeight1458
import ConvSummation1458
import ConvPins1458

namespace ConvMain1458
open SqEvalPlan ConvBasics1458 ConvProduct1458 ConvGcd1458 ConvWeight1458 ConvSummation1458 Finset

theorem pointwise (ν : ℤ) (hν : ν ≠ 0) (w : ℝ) (N : ℕ) (hN : N ≠ 0) :
    g ν w N = ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
      if atomM a S ∣ N then atomW ν a S * Sq.b (N/atomM a S) else 0 := by
  rw [atom_sum ν w N hN, parity_factor, weight_product ν w N hN]
  unfold g
  simp only [gcd_condition ν hν N]
  by_cases h2 : (2:ℤ) ∣ (N:ℤ)-ν <;> by_cases ho : ∀ p ∈ oddP ν, ¬p ∣ N
  all_goals simp [h2,ho]

theorem identity (ν : ℤ) (hν : ν ≠ 0) (w X : ℝ) :
    GG ν w X = ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
      atomW ν a S * BB (X/(atomM a S:ℝ)) := by
  classical
  unfold GG
  calc
    _ = ∑ N ∈ Icc 1 ⌊X⌋₊, ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset,
        if atomM a S ∣ N then atomW ν a S * Sq.b (N/atomM a S) else 0 := by
      apply sum_congr rfl
      intro N hN
      exact pointwise ν hν w N (Nat.ne_zero_of_lt (mem_Icc.mp hN).1)
    _ = ∑ a ∈ range 2, ∑ S ∈ (Qset ν w).powerset, ∑ N ∈ Icc 1 ⌊X⌋₊,
        if atomM a S ∣ N then atomW ν a S * Sq.b (N/atomM a S) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro S hS
      exact sum_atom X (atomW ν a S) (atomM a S) (atom_pos (mem_powerset.mp hS) a)

theorem main : SqEvalPlan.ConvSum := ⟨identity,ConvPins1458.all_pins⟩
end ConvMain1458
