import MobPins
/-! Local check (not a submission): MobPins.LiveStep0 with n50's witnesses. The two margin lemmas are n50's
Rev21.mobius_margin and Rev21.chowla_margin (Step0Check.lean), restated in a fresh namespace. -/
namespace LocalS0

theorem mobius_margin (e m : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (hm : 12 / e ≤ m) :
    1 / 2 - e < (1 / 2 - e / 4 - e / 24) * m / (m + 3) - e / 12 := by
  have hme : 12 ≤ m * e := by rw [div_le_iff₀ he0] at hm; linarith
  have hm0 : 0 < m := by nlinarith
  have h3 : 0 < m + 3 := by linarith
  rw [lt_sub_iff_add_lt, lt_div_iff₀ h3]
  nlinarith

theorem chowla_margin (e m : ℝ) (he0 : 0 < e) (he1 : e < 1) (hm : 12 / e ≤ m) :
    1 - e < 2 * ((1 / 2 - e / 4 - e / 24) * m / (m + 3)) - e / 12 := by
  have hme : 12 ≤ m * e := by rw [div_le_iff₀ he0] at hm; linarith
  have hm0 : 0 < m := by nlinarith
  have h3 : 0 < m + 3 := by linarith
  have key : (1 - e + e / 12) * (m + 3) < (1 - 7 * e / 12) * m := by nlinarith
  have : 2 * ((1 / 2 - e / 4 - e / 24) * m / (m + 3)) = (1 - 7 * e / 12) * m / (m + 3) := by
    field_simp; ring
  rw [this, lt_sub_iff_add_lt, lt_div_iff₀ h3]
  linarith

/-- `log (2^m) / log (8 * 2^m) = m / (m + 3)`. -/
theorem ratio (m : ℕ) (a : ℝ) :
    a * Real.log ((2 : ℝ) ^ m) / Real.log (8 * (2 : ℝ) ^ m) = a * (m : ℝ) / ((m : ℝ) + 3) := by
  have h8 : (8 : ℝ) * 2 ^ m = 2 ^ (m + 3) := by rw [pow_add]; ring
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h8, Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem common (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    let m := ⌈12 / η⌉₊
    0 < η / 24 ∧ η / 24 < min (min (1 / 2 - η / 4) ((1 - 2 * (1 / 2 - η / 4)) / 3)) (η / 4) ∧
      2 ≤ (2 : ℝ) ^ m ∧ 2 * (1 / 2 - η / 4) + 3 * (η / 24) < 1 ∧ 1 / 2 - η / 4 < 1 / 2 - 3 * η / 16 ∧
      2 * (1 / 2 - 3 * η / 16) + 3 * (η / 24) < 1 ∧ 12 / η ≤ (m : ℝ) := by
  intro m
  have hm : 12 / η ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  refine ⟨by positivity, ?_, ?_, by linarith, by linarith, by linarith, hm⟩
  · rw [lt_min_iff, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm1

theorem liveStep0 : MobPins.LiveStep0 := by
  refine ⟨fun η h0 h1 => ?_, fun η h0 h1 => ?_⟩
  · obtain ⟨a, b, c2, d, e, f, hm⟩ := common η h0 (by linarith)
    refine ⟨η / 24, (2 : ℝ) ^ ⌈12 / η⌉₊, 1 / 2 - 3 * η / 16, a, b, c2, ?_, d, e, f⟩
    rw [ratio]
    have := mobius_margin η _ h0 h1 hm
    have hpos : 0 ≤ (1 / 2 - η / 4 - η / 24) * (⌈12 / η⌉₊ : ℝ) / ((⌈12 / η⌉₊ : ℝ) + 3) := by
      apply div_nonneg _ (by positivity); apply mul_nonneg (by linarith) (by positivity)
    linarith
  · obtain ⟨a, b, c2, d, e, f, hm⟩ := common η h0 h1
    refine ⟨η / 24, (2 : ℝ) ^ ⌈12 / η⌉₊, 1 / 2 - 3 * η / 16, a, b, c2, ?_, d, e, f⟩
    rw [ratio]
    have := chowla_margin η _ h0 h1 hm
    linarith

end LocalS0
