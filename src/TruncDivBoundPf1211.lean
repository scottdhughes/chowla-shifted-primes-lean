import TruncPlan

/-! Draft proof of `TruncPlan.DivBound` from `TruncPlan.TauLePow` and `TruncPlan.Div2`. -/

namespace TruncDivBoundPf1211

theorem divBound (hT : TruncPlan.TauLePow) (hD : TruncPlan.Div2) : TruncPlan.DivBound := by
  intro C hC ε hε
  rcases Nat.lt_or_ge C 2 with h | h
  · have hC1 : C = 1 := by omega
    subst hC1
    refine ⟨1, one_pos, fun n hn => ?_⟩
    have h0 := hT 1 n le_rfl
    simp only [Nat.sub_self, pow_zero] at h0
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
    have h2 : (TypeI.tau 1 n : ℝ) ≤ 1 := by exact_mod_cast h0
    linarith
  · have hm : (0 : ℝ) < ((C - 1 : ℕ) : ℝ) := by
      have : 0 < C - 1 := by omega
      exact_mod_cast this
    obtain ⟨A, hA, hAn⟩ := hD (ε / ((C - 1 : ℕ) : ℝ)) (div_pos hε hm)
    refine ⟨A ^ (C - 1), pow_pos hA _, fun n hn => ?_⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (TypeI.tau C n : ℝ) ≤ (n.divisors.card : ℝ) ^ (C - 1) := by exact_mod_cast hT C n hC
      _ ≤ (A * (n : ℝ) ^ (ε / ((C - 1 : ℕ) : ℝ))) ^ (C - 1) :=
          pow_le_pow_left₀ (by positivity) (hAn n hn) _
      _ = A ^ (C - 1) * (n : ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / ((C - 1 : ℕ) : ℝ))),
            ← Real.rpow_mul hn0, div_mul_cancel₀ ε hm.ne']

end TruncDivBoundPf1211
