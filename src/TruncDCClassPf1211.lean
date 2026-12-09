import TruncPlan

/-! Draft proof of the target `Trunc.DCClass` from `TruncPlan.PrimePow` and `TruncPlan.DivBound`. Fresh namespace. -/

namespace TruncDCClassPf1211

theorem dcClass (hP : TruncPlan.PrimePow) (hD : TruncPlan.DivBound) : Trunc.DCClass := by
  intro C hC
  have hA : ∀ ε : ℝ, ∃ A : ℝ, 0 < A ∧
      (0 < ε → ∀ n : ℕ, 1 ≤ n → (TypeI.tau C n : ℝ) ≤ A * (n : ℝ) ^ ε) := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨A, hA, h⟩ := hD C hC ε hε
      exact ⟨A, hA, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hε⟩
  choose A2 hA2pos hA2 using hA
  refine ⟨(C : ℝ), A2, by exact_mod_cast hC, fun ε _ => hA2pos ε, fun F hF hle => ⟨hF, ?_, ?_⟩⟩
  · intro p j hp _
    have h1 := hle (p ^ j) (Nat.one_le_pow _ _ hp.pos)
    have h2 : (TypeI.tau C (p ^ j) : ℝ) ≤ (C : ℝ) ^ j := by exact_mod_cast hP C p j hC hp
    linarith
  · intro ε hε n hn
    exact (hle n hn).trans (hA2 ε hε n hn)

end TruncDCClassPf1211
