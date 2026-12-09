import OmFinalF4Tools1635

open Finset Filter

namespace OmFinalF4Scales1635

theorem density_power (P : Finset ℕ) (hP : ∀ q ∈ P, 2 < q)
    (L C s r : ℝ) (hL : 0 < L) (hC : 1 ≤ C) (hr0 : 0 < r) (hr : r ≤ 3 / 2)
    (hp : ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) ≤ C * L ^ s) :
    Real.exp (-(r * ∑ q ∈ P, (1 : ℝ) / (q : ℝ))) ≤
      Real.exp ((3 / 2) * (4 + Real.log C)) * L ^ (r * s) := by
  have hC0 : 0 < C := by linarith
  have hp0 : 0 < ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) := by
    apply prod_pos
    intro q hq
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have : (1 : ℝ) / q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hd := OmFinalF4Tools1635.exp_density P hP
  have hl := Real.log_le_log hp0 hp
  rw [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hL s).ne', Real.log_rpow hL] at hl
  have h := mul_le_mul_of_nonneg_left (hd.trans (by linarith :
    4 + Real.log (∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) ≤
      4 + Real.log C + s * Real.log L)) hr0.le
  have hconst : r * (4 + Real.log C) ≤ (3 / 2) * (4 + Real.log C) :=
    mul_le_mul_of_nonneg_right hr (by linarith [Real.log_nonneg hC])
  rw [Real.rpow_def_of_pos hL, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem log_power (L y r : ℝ) (hL : 0 < L) (hy : L / 4 ≤ Real.log y)
    (hyL : Real.log y ≤ L) (hr : 0 < r) :
    Real.log y ^ (r - 1) ≤ 4 * L ^ (r - 1) := by
  have hy0 : 0 < Real.log y := by linarith
  rw [Real.rpow_sub hy0, Real.rpow_one,
    Real.rpow_sub hL, Real.rpow_one]
  have hn := Real.rpow_le_rpow hy0.le hyL hr.le
  have hd := div_le_div₀ (Real.rpow_nonneg hL.le r) hn
    (by positivity : 0 < L / 4) hy
  convert hd using 1 <;> ring

theorem inverse_power (k : ℕ) (x r m : ℝ) (hL : 1 < Real.log x)
    (hr : 0 < r) (hm : 0 < m) (hmr : m ≤ r) :
    (r ^ k)⁻¹ ≤ m⁻¹ * Real.log x ^ (-OmFinalPlan.al k x * Real.log r) := by
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hi : (r ^ k)⁻¹ = r⁻¹ *
      Real.log x ^ (-OmFinalPlan.al k x * Real.log r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le,
      ← Real.rpow_neg_one, Real.rpow_def_of_pos hr,
      Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hL0, ← Real.exp_add]
    congr 1
    unfold OmFinalPlan.al
    field_simp
    <;> ring
  rw [hi]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact inv_anti₀ hm hmr

theorem growth (κ θ X : ℝ) (hκ : 0 < κ) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 16 ≤ Real.log x ∧ X ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      2 ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      2 ≤ Real.exp (Real.log x ^ κ) ∧
      Real.exp (Real.log x ^ θ) ≤ x ^ (1 / 2 : ℝ) / 2 := by
  have hsmall : ∀ᶠ L : ℝ in atTop, L ^ θ ≤ L / 4 := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with L h hL
    have he : L ^ θ = L ^ (-(1-θ)) * L := by
      calc L ^ θ = L ^ (-(1-θ)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
    rw [he]
    nlinarith
  have hsqrt : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) / 2) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_div_const (by norm_num)
  have hprime := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)).eventually_ge_atTop 2
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    Real.tendsto_log_atTop.eventually_ge_atTop 16,
    hsqrt.eventually_ge_atTop X, hsqrt.eventually_ge_atTop 2,
    hprime, eventually_gt_atTop (1 : ℝ)] with x hs hL hX h2 hp hx
  refine ⟨hx, hL, hX, h2, hp, ?_⟩
  have hl2 : Real.log 2 ≤ Real.log x / 4 := by
    have := Real.log_two_lt_d9
    linarith
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc Real.exp (Real.log x ^ θ) * 2 =
      Real.exp (Real.log x ^ θ + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (Real.log x * (1 / 2)) := Real.exp_le_exp.mpr (by linarith)


end OmFinalF4Scales1635
