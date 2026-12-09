import OmFinalF5Tools1635

open Finset Filter

namespace OmFinalF5Scales1635

theorem growth : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ 16 ≤ Real.log x ∧
    Real.log x^3 ≤ x^(1/2:ℝ) ∧
    Real.exp (Real.log x^(1/2:ℝ)) ≤ x^(1/2:ℝ)/2 := by
  have hp := (isLittleO_log_rpow_rpow_atTop 3
    (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num : (0:ℝ) < 1)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  have hsmall : ∀ᶠ L : ℝ in atTop, L^(1/2:ℝ) ≤ L/4 := by
    filter_upwards [ht, eventually_gt_atTop (0:ℝ)] with L h hL
    have he : L^(1/2:ℝ) = L^(-(1/2:ℝ))*L := by
      calc L^(1/2:ℝ) = L^(-(1/2:ℝ)+1) := by norm_num
        _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
    rw [he]
    nlinarith
  filter_upwards [hp, Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop 16,
    eventually_gt_atTop (1:ℝ)] with x hp hs hL hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hp' : Real.log x^3 ≤ x^(1/2:ℝ) := by
    calc Real.log x^3 = Real.log x^((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := by
        simpa only [Nat.cast_ofNat, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le 3),
          abs_of_pos (Real.rpow_pos_of_pos hx0 (1/2)), one_mul] using hp
  refine ⟨hx, hL, hp', ?_⟩
  have h2 : Real.log 2 ≤ Real.log x/4 := by
    linarith [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos hx0]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc Real.exp (Real.log x^(1/2:ℝ))*2 =
      Real.exp (Real.log x^(1/2:ℝ)+Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log x*(1/2)) := Real.exp_le_exp.mpr (by linarith)

theorem dyadic_range (x : ℝ) (J j : ℕ) (hx : 0 < x)
    (hlog : 0 < Real.log x) (hJ : (2:ℝ)^J ≤ 2*Real.log x^3)
    (hj : j ∈ Icc 1 J) (hsmall : Real.log x^3 ≤ x^(1/2:ℝ)) :
    x^(1/2:ℝ)/2 ≤ x/(2:ℝ)^j ∧ x/(2:ℝ)^j ≤ x := by
  have hden0 : (0:ℝ) < (2:ℝ)^j := by positivity
  have hden : (2:ℝ)^j ≤ 2*Real.log x^3 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (mem_Icc.mp hj).2).trans hJ
  have hident : x^(1/2:ℝ)*x^(1/2:ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  constructor
  · apply (le_div_iff₀ hden0).mpr
    have hh := mul_le_mul_of_nonneg_left hden
      (by positivity : 0 ≤ x^(1/2:ℝ)/2)
    have hh' := mul_le_mul_of_nonneg_left hsmall
      (Real.rpow_nonneg hx.le (1/2:ℝ))
    nlinarith
  · exact div_le_self hx.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))


end OmFinalF5Scales1635
