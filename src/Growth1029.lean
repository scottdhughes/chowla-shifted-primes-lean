import MobPlan

open Filter
open scoped Topology
namespace MobRootLocal1029

lemma rpow_linear_small (r C : ℝ) (hr : r < 1) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, L ^ r ≤ C * L := by
  have ht : Tendsto (fun L : ℝ => L ^ (-(1-r))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have he := ht.eventually (gt_mem_nhds hC)
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L hL hpos
  have hi : L ^ r = L ^ (-(1-r)) * L := by
    calc
      _ = L ^ (-(1-r) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hpos, Real.rpow_one]
  rw [hi]
  exact mul_le_mul_of_nonneg_right hL.le hpos.le

lemma rpow_exp_small (r b C : ℝ) (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, L ^ r ≤ C * Real.exp (b * L) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop r hb).bound hC
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L hL hpos
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos r),
    abs_of_pos (Real.exp_pos _)] using hL

lemma elementary_growth (κ θ P : ℝ) (hκ : 0 < κ) (hθ : θ < 1) (hP : 0 < P) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ Real.exp (-L ^ κ) ≤ L ^ (-1 : ℝ) ∧
      Real.exp (L ^ θ) ≤ (Real.exp (L / 2) / 2) * L ^ (-1 : ℝ) ∧
      Real.exp (L / 8) * (1 + L / 8) ^ 3 ≤ (Real.exp (L / 2) / 2) * L ^ (-1 : ℝ) ∧
      4 * P * L ^ θ ≤ L / 8 := by
  have hlog := (isLittleO_log_rpow_atTop hκ).bound (by norm_num : (0 : ℝ) < 1)
  have hθsmall := rpow_linear_small θ (1 / 4) hθ (by norm_num)
  have hPlarge := rpow_linear_small θ (1 / (32 * P)) hθ (by positivity)
  have hexp1 := rpow_exp_small 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  have hexp4 := rpow_exp_small 4 (3 / 8) (1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hlog, hθsmall, hPlarge, hexp1, hexp4,
    eventually_ge_atTop (8 : ℝ)] with L hl hθl hpl he1 he4 hL
  have hpos : 0 < L := by linarith
  have hpowpos : 0 < L ^ κ := Real.rpow_pos_of_pos hpos κ
  have hlogle : Real.log L ≤ L ^ κ := by
    apply (le_abs_self (Real.log L)).trans
    simpa only [Real.norm_eq_abs, abs_of_pos hpowpos, one_mul] using hl
  have hneg : Real.exp (-L ^ κ) ≤ L ^ (-1 : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.rpow_def_of_pos hpos]; congr 1; ring
  have he1' : 2 * L ≤ Real.exp (L / 4) := by
    simp only [Real.rpow_one] at he1
    convert (show 2 * L ≤ Real.exp ((1 / 4 : ℝ) * L) by linarith) using 1 <;> congr 1 <;> ring
  have he4' : 2 * L ^ (4 : ℕ) ≤ Real.exp (3 * L / 8) := by
    have hr4 : L ^ (4 : ℝ) = L ^ (4 : ℕ) := Real.rpow_natCast L 4
    rw [hr4] at he4
    convert (show 2 * L ^ (4 : ℕ) ≤ Real.exp ((3 / 8 : ℝ) * L) by linarith) using 1 <;> congr 1 <;> ring
  have hθl' : L ^ θ ≤ L / 4 := by linarith
  refine ⟨by linarith, hneg, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (le_div_iff₀ hpos).mpr
    have hmul := mul_le_mul_of_nonneg_left he1' (Real.exp_nonneg (L / 4))
    have he : Real.exp (L / 4) * Real.exp (L / 4) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hθexp := Real.exp_le_exp.mpr hθl'
    have := mul_le_mul_of_nonneg_right hθexp hpos.le
    nlinarith [Real.exp_pos (L / 4)]
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (le_div_iff₀ hpos).mpr
    have hpoly : (1 + L / 8) ^ 3 * L ≤ L ^ (4 : ℕ) := by
      have hc : 0 ≤ 1 + L / 8 := by linarith
      have hb : 1 + L / 8 ≤ L := by linarith
      have := pow_le_pow_left₀ hc hb 3
      nlinarith
    have hm := mul_le_mul_of_nonneg_left he4' (Real.exp_nonneg (L / 8))
    have he : Real.exp (L / 8) * Real.exp (3 * L / 8) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    have hh := mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg (L / 8))
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left hpl (show 0 ≤ 4 * P by positivity)
    have hcancel : 4 * P * (1 / (32 * P) * L) = L / 8 := by field_simp; ring
    rw [hcancel] at hm
    exact hm

lemma large_conditions (κ θ P q : ℝ) (a Q : ℕ)
    (hκ : 0 < κ) (hθ : θ < 1) (hP : 0 < P) :
    ∀ᶠ x : ℝ in atTop,
      1 < x ∧ 1 ≤ Real.log x ∧
      2 * (Q : ℝ) ≤ x ^ (1 / 2 : ℝ) / 2 ∧
      x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 4 ∧
      (a : ℝ) < Real.exp (Real.log x ^ κ) ∧
      Real.exp (-(Real.log x ^ κ)) ≤ Real.log x ^ (-1 : ℝ) ∧
      Real.exp (Real.log x ^ θ) ≤ (x ^ (1 / 2 : ℝ) / 2) * Real.log x ^ (-1 : ℝ) ∧
      x ^ (1 / 8 : ℝ) * (1 + Real.log x / 8) ^ 3 ≤
        (x ^ (1 / 2 : ℝ) / 2) * Real.log x ^ (-1 : ℝ) ∧
      4 * P * Real.log x ^ θ ≤ Real.log x / 8 ∧
      x ^ (1 / 2 : ℝ) ≤ x * Real.log x ^ q := by
  have hslow := Real.tendsto_log_atTop.eventually (elementary_growth κ θ P hκ hθ hP)
  have hQlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (eventually_ge_atTop (4 * (Q : ℝ)))
  have hscale := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hprime := (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop)).eventually
    (eventually_gt_atTop (a : ℝ))
  have hlast := Real.tendsto_log_atTop.eventually
    (rpow_exp_small (-q) (1 / 2) 1 (by norm_num) (by norm_num))
  filter_upwards [hslow, hQlarge, hscale, hprime, hlast, eventually_gt_atTop (1 : ℝ)]
    with x hslow hQlarge hscale hprime hlast hx
  rcases hslow with ⟨hL, hneg, hband, hrem, hlevel⟩
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hsqrt : x ^ (1 / 2 : ℝ) = Real.exp (Real.log x / 2) := by
    rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  have heighth : x ^ (1 / 8 : ℝ) = Real.exp (Real.log x / 8) := by
    rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  have hscale' : x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 4 := by
    have hh := mul_le_mul_of_nonneg_left hscale
      (Real.rpow_nonneg hxpos.le (1 / 3 : ℝ))
    have hi : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxpos]; congr 1; norm_num
    rw [hi] at hh
    linarith
  have hlast' : x ^ (1 / 2 : ℝ) ≤ x * Real.log x ^ q := by
    have hi : Real.log x ^ (-q) * Real.log x ^ q = 1 := by
      rw [← Real.rpow_add hLpos]; simp
    have he : Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) = x := by
      rw [← Real.exp_add]
      convert Real.exp_log hxpos using 1 <;> congr 1 <;> ring
    rw [hsqrt]
    calc
      _ = Real.log x ^ (-q) * (Real.exp (Real.log x / 2) * Real.log x ^ q) := by
        calc
          _ = Real.exp (Real.log x / 2) * (Real.log x ^ (-q) * Real.log x ^ q) := by rw [hi, mul_one]
          _ = _ := by ring
      _ ≤ Real.exp (Real.log x / 2) * (Real.exp (Real.log x / 2) * Real.log x ^ q) := by
        apply mul_le_mul_of_nonneg_right
        · simpa only [one_mul, one_div_mul_eq_div] using hlast
        · positivity
      _ = _ := by rw [← mul_assoc, he]
  refine ⟨hx, hL, by linarith, hscale', hprime, hneg, ?_, ?_, hlevel, hlast'⟩
  · simpa only [hsqrt] using hband
  · simpa only [heighth, hsqrt] using hrem

end MobRootLocal1029
