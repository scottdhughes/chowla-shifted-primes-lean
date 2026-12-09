import MobPlan

namespace Opus1032

open Filter

theorem asymp_key (a b c : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, c * L ^ a ≤ Real.exp (b * L) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with L hL
  have he := Real.exp_pos (b * L)
  have h1 : c * (L ^ a * Real.exp (-b * L)) * Real.exp (b * L) = c * L ^ a := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  rw [← h1]
  exact mul_le_of_le_one_left he.le hL.le

theorem asymp_pow_small (θ c : ℝ) (hθ : θ < 1) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ θ ≤ c * L := by
  have h := tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)
  filter_upwards [h.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with L hL hL0
  have h1 : L ^ θ = L ^ (-(1 - θ)) * L := by
    rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right hL.le hL0.le

theorem asymp_c5 (θ Bc : ℝ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop, 8 * Bc * L ^ θ ≤ L / 4 := by
  have hM : 0 < |Bc| + 1 := by positivity
  filter_upwards [asymp_pow_small θ (1 / (32 * (|Bc| + 1))) hθ (by positivity),
    eventually_gt_atTop 0] with L h hL0
  have h1 : Bc ≤ |Bc| + 1 := by have := le_abs_self Bc; linarith
  have h2 : 0 ≤ L ^ θ := Real.rpow_nonneg hL0.le θ
  calc 8 * Bc * L ^ θ ≤ 8 * (|Bc| + 1) * L ^ θ := by nlinarith
    _ ≤ 8 * (|Bc| + 1) * (1 / (32 * (|Bc| + 1)) * L) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = L / 4 := by field_simp; ring

theorem asymp_c6 (κ ε s : ℝ) (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, L ^ ε * Real.exp (-(L ^ κ)) ≤ L ^ (-s) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((ε + s) / κ) 1 one_pos).comp
    (tendsto_rpow_atTop hκ)
  have h2 := h1.eventually (gt_mem_nhds one_pos)
  filter_upwards [h2, eventually_gt_atTop 0] with L hL hL0
  simp only [Function.comp_apply] at hL
  have hk : κ * ((ε + s) / κ) = ε + s := by field_simp
  rw [← Real.rpow_mul hL0.le, hk, neg_mul, one_mul] at hL
  have he : L ^ ε = L ^ (ε + s) * L ^ (-s) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  rw [he, mul_right_comm]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hL0.le _) hL.le

theorem asymp_c7 (θ ε s : ℝ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop, 2 * (L ^ ε * Real.exp (L ^ θ)) ≤ Real.exp (L * (1 / 2)) * L ^ (-s) := by
  filter_upwards [asymp_pow_small θ (1 / 4) hθ (by norm_num),
    asymp_key (ε + s) (1 / 4) 2 (by norm_num), eventually_gt_atTop 0] with L h1 h2 hL0
  have he : L ^ ε = L ^ (ε + s) * L ^ (-s) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hexp : Real.exp (L * (1 / 2)) = Real.exp (1 / 4 * L) * Real.exp (1 / 4 * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (L ^ θ) ≤ Real.exp (1 / 4 * L) := Real.exp_le_exp.mpr h1
  have hp : 0 ≤ L ^ (-s) := Real.rpow_nonneg hL0.le _
  rw [he, hexp]
  calc 2 * (L ^ (ε + s) * L ^ (-s) * Real.exp (L ^ θ))
        = (2 * L ^ (ε + s)) * Real.exp (L ^ θ) * L ^ (-s) := by ring
    _ ≤ Real.exp (1 / 4 * L) * Real.exp (1 / 4 * L) * L ^ (-s) := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le

theorem asymp_c8 (ε s : ℝ) :
    ∀ᶠ L : ℝ in atTop, 2 * (L ^ ε * (Real.exp (L / 4) * (1 + L / 4) ^ 6)) ≤
      Real.exp (L * (1 / 2)) * L ^ (-s) := by
  filter_upwards [asymp_key (ε + s + 6) (1 / 4) 2 (by norm_num), eventually_ge_atTop 2]
    with L h2 hL2
  have hL0 : 0 < L := by linarith
  have he : L ^ ε * L ^ 6 = L ^ (ε + s + 6) * L ^ (-s) := by
    rw [← Real.rpow_natCast L 6, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; push_cast; ring
  have hexp : Real.exp (L * (1 / 2)) = Real.exp (L / 4) * Real.exp (1 / 4 * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : (1 + L / 4) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  have hp : 0 ≤ L ^ (-s) := Real.rpow_nonneg hL0.le _
  have hq : 0 ≤ L ^ ε := Real.rpow_nonneg hL0.le _
  have hE := Real.exp_pos (L / 4)
  rw [hexp]
  calc 2 * (L ^ ε * (Real.exp (L / 4) * (1 + L / 4) ^ 6))
        = Real.exp (L / 4) * (2 * (L ^ ε * (1 + L / 4) ^ 6)) := by ring
    _ ≤ Real.exp (L / 4) * (2 * (L ^ ε * L ^ 6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h6 hq) (by norm_num)) hE.le
    _ = Real.exp (L / 4) * ((2 * L ^ (ε + s + 6)) * L ^ (-s)) := by rw [he]; ring
    _ ≤ Real.exp (L / 4) * (Real.exp (1 / 4 * L) * L ^ (-s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hp) hE.le
    _ = Real.exp (L / 4) * Real.exp (1 / 4 * L) * L ^ (-s) := by ring

theorem asymp_c9 (s : ℝ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (L * (1 / 2)) ≤ Real.exp L * L ^ (-s) := by
  filter_upwards [asymp_key s (1 / 2) 1 (by norm_num), eventually_gt_atTop 0] with L h hL0
  rw [one_mul] at h
  have hexp : Real.exp L = Real.exp (L * (1 / 2)) * Real.exp (1 / 2 * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs : L ^ s * L ^ (-s) = 1 := by
    rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
  have hp : 0 ≤ L ^ (-s) := Real.rpow_nonneg hL0.le _
  have hE := Real.exp_pos (L * (1 / 2))
  calc Real.exp (L * (1 / 2)) = Real.exp (L * (1 / 2)) * (L ^ s * L ^ (-s)) := by
        rw [hs, mul_one]
    _ ≤ Real.exp (L * (1 / 2)) * (Real.exp (1 / 2 * L) * L ^ (-s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hp) hE.le
    _ = Real.exp L * L ^ (-s) := by rw [hexp]; ring

/-- The large-x inequalities used by the assembly (fixed statement; proof to be supplied). -/
theorem asymp (κ θ ε s Bc Hc J : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ : θ < 1) (hε : 0 < ε)
    (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧
      x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 2 : ℝ) / 4 ∧
      Hc ≤ x ^ (1 / 2 : ℝ) ∧
      J ≤ Real.exp (Real.log x ^ κ) ∧
      8 * Bc * Real.log x ^ θ ≤ Real.log x / 4 ∧
      Real.log x ^ ε * Real.exp (-(Real.log x ^ κ)) ≤ Real.log x ^ (-s) ∧
      2 * (Real.log x ^ ε * Real.exp (Real.log x ^ θ)) ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-s) ∧
      2 * (Real.log x ^ ε * (Real.exp (Real.log x / 4) * (1 + Real.log x / 4) ^ 6)) ≤
        x ^ (1 / 2 : ℝ) * Real.log x ^ (-s) ∧
      x ^ (1 / 2 : ℝ) ≤ x * Real.log x ^ (-s) := by
  have hlog := Real.tendsto_log_atTop
  have e1 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := hlog.eventually_ge_atTop 1
  have e2 : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 4
  have e3 : ∀ᶠ x : ℝ in atTop, Hc ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop Hc
  have e4 : ∀ᶠ x : ℝ in atTop, J ≤ Real.exp (Real.log x ^ κ) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hκ).comp hlog)).eventually_ge_atTop J
  have e5 := hlog.eventually (asymp_c5 θ Bc hθ)
  have e6 := hlog.eventually (asymp_c6 κ ε s hκ)
  have e7 := hlog.eventually (asymp_c7 θ ε s hθ)
  have e8 := hlog.eventually (asymp_c8 ε s)
  have e9 := hlog.eventually (asymp_c9 s)
  filter_upwards [eventually_gt_atTop 0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    with x hx h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hsq : x ^ (1 / 2 : ℝ) = Real.exp (Real.log x * (1 / 2)) := Real.rpow_def_of_pos hx _
  refine ⟨h1, ?_, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx.le _
    have hsplit : x ^ (1 / 2 : ℝ) = x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    rw [hsplit]
    nlinarith
  · rw [hsq]; exact h7
  · rw [hsq]; exact h8
  · rw [Real.exp_log hx] at h9
    rw [hsq]; exact h9

end Opus1032
