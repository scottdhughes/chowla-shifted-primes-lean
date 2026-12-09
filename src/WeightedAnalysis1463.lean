import SqEvalPlan
namespace WeightedAnalysis1463
open Real Filter Asymptotics

noncomputable def F (x : ℝ) : ℝ := x * (Real.log x) ^ (-(1/2:ℝ))

theorem F_lipschitz {x y : ℝ} (hx : Real.exp 1 ≤ x) (hy : Real.exp 1 ≤ y) :
    |F y - F x| ≤ 2 * |y-x| := by
  have hd : ∀ t : ℝ, Real.exp 1 ≤ t → HasDerivAt F
      ((Real.log t)^(-(1/2:ℝ)) - (1/2:ℝ)*(Real.log t)^(-(3/2:ℝ))) t := by
    intro t ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
    have hl : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) ht
    have h := (hasDerivAt_id t).mul (((Real.hasDerivAt_log ht0.ne').rpow_const (p := -(1/2:ℝ)) (Or.inl (by linarith))))
    convert h using 1
    · rfl
    · have he : -(1/2:ℝ)-1 = -(3/2:ℝ) := by norm_num
      rw [he]
      dsimp only [id_eq]
      field_simp
      <;> ring
  have hb : ∀ t : ℝ, Real.exp 1 ≤ t →
      ‖(Real.log t)^(-(1/2:ℝ)) - (1/2:ℝ)*(Real.log t)^(-(3/2:ℝ))‖ ≤ 2 := by
    intro t ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
    have hl : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) ht
    have h1 : (Real.log t)^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
    have h2 : (Real.log t)^(-(3/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
    have hn1 := Real.rpow_nonneg (by linarith : 0 ≤ Real.log t) (-(1/2:ℝ))
    have hn2 := Real.rpow_nonneg (by linarith : 0 ≤ Real.log t) (-(3/2:ℝ))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Set.Ici (Real.exp 1)) => (hd t ht).hasDerivWithinAt)
      (fun t (ht : t ∈ Set.Ici (Real.exp 1)) => hb t ht)
      (convex_Ici (Real.exp 1)) hx hy

theorem log_power_absorb (r : ℝ) : ∀ᶠ x : ℝ in atTop, 1 ≤ x * Real.log x ^ r := by
  have ht := (tendsto_exp_div_rpow_atTop (-r)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simpa [Real.exp_log (lt_of_lt_of_le zero_lt_one hx1),Real.rpow_neg (Real.log_nonneg hx1),div_eq_mul_inv] using hx


noncomputable def Y (ν : ℤ) (x : ℝ) : ℝ := (⌊x⌋₊ : ℝ)+(ν:ℝ)

theorem Y_eventually (ν : ℤ) : ∀ᶠ x : ℝ in atTop,
    0 < x ∧ Real.exp 1 ≤ x ∧ Real.exp 1 ≤ Y ν x ∧ 4 ≤ Y ν x ∧
    1 ≤ Real.log x ∧ x/2 ≤ Y ν x ∧ Y ν x ≤ 2*x ∧
    Real.log x / 2 ≤ Real.log (Y ν x) ∧ |Y ν x-x| ≤ |(ν:ℝ)|+1 := by
  filter_upwards [eventually_ge_atTop (2*(|(ν:ℝ)|+Real.exp 1+4)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2*Real.log 2)))] with x hx hlog
  have ha := abs_nonneg (ν:ℝ)
  have he := Real.exp_pos 1
  have hxp : 0 < x := by linarith
  have hf := Nat.floor_le hxp.le
  have hfl := Nat.lt_floor_add_one x
  have hv1 := le_abs_self (ν:ℝ)
  have hv2 := neg_abs_le (ν:ℝ)
  have hy0 : Real.exp 1 ≤ Y ν x := by unfold Y; linarith
  have hy4 : 4 ≤ Y ν x := by unfold Y; linarith
  have hylo : x/2 ≤ Y ν x := by unfold Y; linarith
  have hyhi : Y ν x ≤ 2*x := by unfold Y; linarith
  have hl := Real.log_le_log (by positivity : 0 < x/2) hylo
  rw [Real.log_div hxp.ne' (by norm_num : (2:ℝ) ≠ 0)] at hl
  refine ⟨hxp,by linarith,hy0,hy4,(le_max_left _ _).trans hlog,hylo,hyhi,?_,?_⟩
  · have hh := (le_max_right _ _).trans hlog
    linarith
  · rw [abs_le]
    unfold Y
    constructor <;> linarith

noncomputable def A : ℝ := 2 * (1/2:ℝ)^(-(3/2:ℝ))

theorem evaluation_scale {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hy : 0 ≤ y) (hyhi : y ≤ 2*x) (hlog : Real.log x/2 ≤ Real.log y) :
    y * Real.log y ^ (-(3/2:ℝ)) ≤ A * (x * Real.log x ^ (-1:ℝ)) := by
  have hL : 0 < Real.log x := by linarith
  have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Real.log x/2) hlog (by norm_num : -(3/2:ℝ) ≤ 0)
  have he : (Real.log x/2)^(-(3/2:ℝ)) = Real.log x ^ (-(3/2:ℝ)) * (1/2:ℝ)^(-(3/2:ℝ)) := by
    rw [div_eq_mul_one_div,Real.mul_rpow hL.le (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ ≤ (2*x) * (Real.log x/2)^(-(3/2:ℝ)) :=
      mul_le_mul hyhi hp (Real.rpow_nonneg (by linarith : 0 ≤ Real.log y) _) (by positivity)
    _ = A * (x * Real.log x ^ (-(3/2:ℝ))) := by rw [he]; unfold A; ring
    _ ≤ A * (x * Real.log x ^ (-1:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) hx.le

theorem F_bound {x y : ℝ} (hx : 0 ≤ x) (hy : Real.exp 1 ≤ y) (hyhi : y ≤ 2*x) :
    0 ≤ F y ∧ F y ≤ 2*x := by
  have hyp := (Real.exp_pos 1).trans_le hy
  have hl : 1 ≤ Real.log y := by simpa using Real.log_le_log (Real.exp_pos 1) hy
  have h := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num : -(1/2:ℝ) ≤ 0)
  refine ⟨mul_nonneg hyp.le (Real.rpow_nonneg (by linarith) _), ?_⟩
  exact (mul_le_of_le_one_right hyp.le h).trans hyhi

end WeightedAnalysis1463

