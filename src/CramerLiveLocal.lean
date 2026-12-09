import CramerPlan

/-!
# Local proof (NOT submitted): `CramerPlan.Live` from `MobPlan.DefsPins` (the pin of MobPlanDefs; its part (3)
characterizes `N_*`). Part 1: `(log x)^{B0} ≤ exp((log x)^{1/2})` for `log x ≥ max(1, (4|B0|+1)^4)`, by
`log L ≤ 4 L^{1/4}`. Part 2: `K ≤ N_*` once `c (8c)^{K-1} ≤ L^{θ-κ}`.
-/

namespace CramerLiveLocal

theorem live (hP : MobPlan.DefsPins) : CramerPlan.Live := by
  refine ⟨?_, ?_⟩
  · intro B0
    set a : ℝ := 4 * |B0| + 1 with ha
    have ha1 : 1 ≤ a := by have := abs_nonneg B0; linarith
    refine ⟨Real.exp (max 1 (a ^ (4 : ℕ))), fun x hx => ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL : max 1 (a ^ (4 : ℕ)) ≤ Real.log x := by
      rw [← Real.log_exp (max 1 (a ^ (4 : ℕ)))]; exact Real.log_le_log (Real.exp_pos _) hx
    have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
    have hLa : a ^ (4 : ℕ) ≤ Real.log x := le_trans (le_max_right _ _) hL
    set L := Real.log x with hLdef
    have hLpos : 0 < L := by linarith
    -- L^{1/4} ≥ a
    have hq : a ≤ L ^ (1 / 4 : ℝ) := by
      have h1 : (a ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hLa (by norm_num)
      have h2 : (a ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    have hlog : Real.log L ≤ L ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div hLpos.le (by norm_num)
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hq0 : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hhalf : L ^ (1 / 2 : ℝ) = L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    have hB : Real.log L * B0 ≤ Real.log L * |B0| :=
      mul_le_mul_of_nonneg_left (le_abs_self B0) hlog0
    have h4 : Real.log L * |B0| ≤ (4 * L ^ (1 / 4 : ℝ)) * |B0| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have : L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * L ^ (1 / 4 : ℝ) := by ring
      linarith
    have h5 : (4 * L ^ (1 / 4 : ℝ)) * |B0| ≤ L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
      have : 4 * |B0| ≤ L ^ (1 / 4 : ℝ) := by linarith
      nlinarith
    rw [hhalf]; linarith
  · intro c κ θ K hc hκ hκθ
    rcases Nat.eq_zero_or_pos K with hK | hK
    · exact ⟨0, fun x _ => by rw [hK]; exact Nat.zero_le _⟩
    · obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      set d : ℝ := θ - κ with hd
      have hdpos : 0 < d := by simp only [hd]; linarith
      set a : ℝ := c * (8 * c) ^ j with ha
      have hapos : 0 < a := by positivity
      refine ⟨Real.exp (max 1 (a ^ d⁻¹)), fun x hx => ?_⟩
      have hx1 : 1 < x := by
        have h0 : (0 : ℝ) < max 1 (a ^ d⁻¹) := lt_of_lt_of_le one_pos (le_max_left _ _)
        have : (1 : ℝ) < Real.exp (max 1 (a ^ d⁻¹)) := by
          have := Real.add_one_le_exp (max 1 (a ^ d⁻¹)); linarith
        linarith
      have hL : max 1 (a ^ d⁻¹) ≤ Real.log x := by
        rw [← Real.log_exp (max 1 (a ^ d⁻¹))]; exact Real.log_le_log (Real.exp_pos _) hx
      have hLpos : 0 < Real.log x := by linarith [le_max_left (1 : ℝ) (a ^ d⁻¹)]
      have hLa : a ^ d⁻¹ ≤ Real.log x := le_trans (le_max_right _ _) hL
      have hc1 : (1 : ℝ) ≤ c := by linarith
      have key : c * MobPlan.bw x κ c j ≤ Real.log x ^ θ := by
        unfold MobPlan.bw
        have hsplit : Real.log x ^ θ = Real.log x ^ κ * Real.log x ^ d := by
          rw [← Real.rpow_add hLpos]; simp only [hd]; ring_nf
        have hpow : a ≤ Real.log x ^ d := by
          have h1 : (a ^ d⁻¹) ^ d ≤ Real.log x ^ d :=
            Real.rpow_le_rpow (Real.rpow_nonneg hapos.le _) hLa hdpos.le
          rwa [Real.rpow_inv_rpow hapos.le hdpos.ne'] at h1
        have hk0 : 0 ≤ Real.log x ^ κ := Real.rpow_nonneg hLpos.le _
        rw [hsplit]
        calc c * (Real.log x ^ κ * (8 * c) ^ j) = Real.log x ^ κ * a := by simp only [ha]; ring
          _ ≤ Real.log x ^ κ * Real.log x ^ d := mul_le_mul_of_nonneg_left hpow hk0
      have hlt : j < MobPlan.Nstar x κ θ c := (hP.2.2.1 x κ θ c hx1 hc1 j).mpr key
      omega

end CramerLiveLocal
