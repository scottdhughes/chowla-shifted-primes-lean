import Growth1029

/-! Draft: the large-x conditions of the MainWMob root beyond `MobRootLocal1029.large_conditions`. -/

open Filter
open scoped Topology

namespace WRootW1234

lemma extra_conditions (κ Xs A E0 : ℝ) (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop,
      Xs ≤ x ^ (1 / 2 : ℝ) / 2 ∧ 3 ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      Real.exp (-(Real.log x ^ κ) / 3) ≤ Real.log x ^ (-2 : ℝ) ∧
      6 * Real.log 2 ≤ Real.log x ∧
      A * x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) ≤ Real.exp (-E0) * (x * Real.log x ^ (-1 : ℝ)) := by
  have hX := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (eventually_ge_atTop (2 * max Xs 3))
  -- exp(-L^κ/3) ≤ L^(-2): L^2 ≤ exp(L^κ/3)
  have hsm := (MobRootLocal1029.rpow_exp_small (2 / κ) (1 / 3) 1 (by norm_num) (by norm_num))
  have hκL := ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually hsm
  have hL := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (6 * Real.log 2) 1))
  have hlin := Real.tendsto_log_atTop.eventually
    (MobRootLocal1029.rpow_exp_small 1 (3 / 8) (1 / (max A 1 * Real.exp E0)) (by norm_num) (by positivity))
  filter_upwards [hX, hκL, hL, hlin, eventually_gt_atTop (1 : ℝ)] with x hx hk hl hlin hx1
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos hx1
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_right _ _) hl
  refine ⟨?_, ?_, ?_, le_trans (le_max_left _ _) hl, ?_⟩
  · linarith [le_max_left Xs 3]
  · linarith [le_max_right Xs 3]
  · -- (L^κ)^(2/κ) = L^2 ≤ exp(L^κ/3)
    have hk' : (Real.log x ^ κ) ^ (2 / κ) ≤ 1 * Real.exp (1 / 3 * Real.log x ^ κ) := hk
    have hpow : (Real.log x ^ κ) ^ (2 / κ) = Real.log x ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      field_simp
    rw [hpow, one_mul] at hk'
    have hL2pos : 0 < Real.log x ^ (2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    rw [Real.rpow_neg hLpos.le, show -(Real.log x ^ κ) / 3 = -(1 / 3 * Real.log x ^ κ) by ring,
      Real.exp_neg]
    exact inv_anti₀ hL2pos hk'
  · -- A x^(1/8) x^(1/2) ≤ e^(-E0) x / L ⟸ max A 1 · e^E0 · L ≤ x^(3/8)
    have hlin' : Real.log x ≤ 1 / (max A 1 * Real.exp E0) * Real.exp (3 / 8 * Real.log x) := by
      simpa using hlin
    have hexp38 : Real.exp (3 / 8 * Real.log x) = x ^ (3 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      ring_nf
    rw [hexp38] at hlin'
    have hA1 : 0 < max A 1 * Real.exp E0 := by positivity
    have key : max A 1 * Real.exp E0 * Real.log x ≤ x ^ (3 / 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlin' hA1.le
      rwa [← mul_assoc, mul_one_div_cancel hA1.ne', one_mul] at this
    have hsplit : x = x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      norm_num
    have h18 : 0 ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) := by positivity
    rw [Real.rpow_neg_one]
    have hAle : A ≤ max A 1 := le_max_left _ _
    have hgoal : max A 1 * Real.exp E0 * Real.log x * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)) ≤ x := by
      calc max A 1 * Real.exp E0 * Real.log x * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ))
          ≤ x ^ (3 / 8 : ℝ) * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right key h18
        _ = x := by rw [mul_comm]; exact hsplit.symm
    have hE : Real.exp (-E0) * Real.exp E0 = 1 := by rw [← Real.exp_add]; simp
    calc A * x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) ≤ max A 1 * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hAle h18
      _ = Real.exp (-E0) * ((max A 1 * Real.exp E0 * Real.log x * (x ^ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ)))
            * (Real.log x)⁻¹) := by
          field_simp
          rw [← Real.exp_add]
          simp
      _ ≤ Real.exp (-E0) * (x * (Real.log x)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hgoal (inv_nonneg.mpr hLpos.le)

end WRootW1234
