import TitchPlan

/-! Root draft: `Titch.DkSumBody` from (T1) `TitchPlan.SomePoly` and (T2) `TitchPlan.CoeffId`. -/

namespace TitchRootSum

open Finset Titch TitchPlan

/-- `(1 + log Y)^k ≤ (1 + 2k²)^k Y^{1/(2k)}` for `Y ≥ 1`, `k ≥ 1`. -/
lemma one_add_log_pow_le (k : ℕ) (hk : 1 ≤ k) (Y : ℝ) (hY : 1 ≤ Y) :
    (1 + Real.log Y) ^ k ≤ (1 + 2 * (k : ℝ) ^ 2) ^ k * Y ^ (1 / (2 * (k : ℝ))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hY0 : 0 ≤ Y := by linarith
  have hlog : Real.log Y ≤ Y ^ ε / ε := Real.log_le_rpow_div hY0 hε0
  have hYε : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε0.le
  have he : Y ^ ε / ε = 2 * (k : ℝ) ^ 2 * Y ^ ε := by rw [hε]; field_simp
  have h1 : 1 + Real.log Y ≤ (1 + 2 * (k : ℝ) ^ 2) * Y ^ ε := by rw [he] at hlog; nlinarith
  have hl0 : 0 ≤ 1 + Real.log Y := by have := Real.log_nonneg hY; linarith
  calc (1 + Real.log Y) ^ k ≤ ((1 + 2 * (k : ℝ) ^ 2) * Y ^ ε) ^ k := pow_le_pow_left₀ hl0 h1 k
    _ = (1 + 2 * (k : ℝ) ^ 2) ^ k * (Y ^ ε) ^ k := mul_pow _ _ _
    _ = (1 + 2 * (k : ℝ) ^ 2) ^ k * Y ^ (1 / (2 * (k : ℝ))) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0]
        congr 1
        rw [hε]; field_simp

/-- Root: (T1) and (T2) give `Titch.DkSumBody` (T3). -/
theorem dkSumBody_of (h1 : TitchPlan.SomePoly) (h2 : TitchPlan.CoeffId) : Titch.DkSumBody := by
  intro k hk
  obtain ⟨c, K, hK⟩ := h1 k hk
  obtain ⟨hck, hcj⟩ := h2 k c K hk hK
  have hK0 : 0 ≤ K := by
    have h := hK 1 le_rfl
    rw [Real.log_one, Real.one_rpow, add_zero, one_pow, mul_one, mul_one] at h
    exact le_trans (norm_nonneg _) h
  refine ⟨K * (1 + 2 * (k : ℝ) ^ 2) ^ k, fun X hX => ?_⟩
  have hpoly : ∑ j ∈ range (k + 1), c j * ((Real.log X : ℝ) : ℂ) ^ j =
      ResPoly k (fun _ => 1) (Real.log X) := by
    rw [Finset.sum_range_succ, hck, zero_mul, add_zero, ResPoly]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero j)
    rw [← hcj j hjk]
    field_simp
  have hb := hK X hX
  rw [hpoly] at hb
  have hX0 : 0 < X := by linarith
  have hsplit : X ^ (1 - 1 / (k : ℝ)) * X ^ (1 / (2 * (k : ℝ))) = X ^ (1 - 1 / (2 * (k : ℝ))) := by
    rw [← Real.rpow_add hX0]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    field_simp
    ring
  have hXa : 0 ≤ X ^ (1 - 1 / (k : ℝ)) := Real.rpow_nonneg hX0.le _
  calc _ ≤ K * X ^ (1 - 1 / (k : ℝ)) * (1 + Real.log X) ^ k := hb
    _ ≤ K * X ^ (1 - 1 / (k : ℝ)) * ((1 + 2 * (k : ℝ) ^ 2) ^ k * X ^ (1 / (2 * (k : ℝ)))) := by
        gcongr
        exact one_add_log_pow_le k hk X hX
    _ = K * (1 + 2 * (k : ℝ) ^ 2) ^ k * (X ^ (1 - 1 / (k : ℝ)) * X ^ (1 / (2 * (k : ℝ)))) := by ring
    _ = K * (1 + 2 * (k : ℝ) ^ 2) ^ k * X ^ (1 - 1 / (2 * (k : ℝ))) := by rw [hsplit]


end TitchRootSum
