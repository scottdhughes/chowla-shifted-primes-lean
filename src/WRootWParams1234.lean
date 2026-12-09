import WeightedPlan

/-! Draft: step (0) of the top-level audit's route, the parameters of the MainWMob root.
`θ = 1/2 − η/(16C)`, `κ = η/(48C)`, `θ' = 1/2 − 3η/(64C)`, `ε = η/16`, `c = 8^m` with
`m = 3C/η + 8E0/η + 1`; then `γ0 > 1/2 − η/(4C)` and `E0 (θ − κ)/log(8c) ≤ η/16`, and for `0 ≤ δ ≤ C` the exponent
of the unmarked part, `−1 − δγ0 + E0(θ−κ)/log(8c) + ε`, is at most `−1 − δ/2 + η`. -/

namespace WRootW1234

lemma parametersW (C : ℕ) (E0 η : ℝ) (hC : 1 ≤ C) (hE0 : 0 ≤ E0) (hη : 0 < η) (hηh : η < 1 / 2) :
    ∃ c κ θ θ' ε : ℝ, 2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ κ < θ ∧ θ < θ' ∧ θ < 1 ∧ κ < 1 ∧
      2 * θ' + 3 * κ < 1 ∧ 1 - η < 1 - κ ∧ 0 < ε ∧ ε = η / 16 ∧
      1 / 2 - η / (4 * C) < MobPlan.gam0 c κ θ ∧
      E0 * (θ - κ) / Real.log (8 * c) ≤ η / 16 := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < C := by linarith
  set m : ℝ := 3 * C / η + 8 * E0 / η + 1 with hm_def
  have hm3 : 3 * C / η ≤ m := by
    have : 0 ≤ 8 * E0 / η := by positivity
    linarith
  have hm1 : 1 ≤ m := by
    have : 0 ≤ 3 * C / η := by positivity
    have : 0 ≤ 8 * E0 / η := by positivity
    linarith
  set c : ℝ := (8 : ℝ) ^ m with hc_def
  have hc8 : 8 ≤ c := by
    simpa [hc_def] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hm1
  have hcpos : 0 < c := by linarith
  have hl8 : 1 < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogc : Real.log c = m * Real.log 8 := Real.log_rpow (by norm_num) m
  have hlog8c : Real.log (8 * c) = (1 + m) * Real.log 8 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hcpos), hlogc]
    ring
  have hl8c : 0 < Real.log (8 * c) := by rw [hlog8c]; positivity
  refine ⟨c, η / (48 * C), 1 / 2 - η / (16 * C), 1 / 2 - 3 * η / (64 * C), η / 16,
    by linarith, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by positivity, rfl, ?_, ?_⟩
  · -- 0 < θ
    have : η / (16 * C) ≤ η / 16 := by
      apply div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
    linarith
  · -- κ < θ
    have h1 : η / (48 * C) ≤ η / 48 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
    have h2 : η / (16 * C) ≤ η / 16 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
    linarith
  · -- θ < θ'
    have : 3 * η / (64 * C) < η / (16 * C) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · -- θ < 1
    have : 0 < η / (16 * C) := by positivity
    linarith
  · -- κ < 1
    have h1 : η / (48 * C) ≤ η / 48 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
    linarith
  · -- 2θ' + 3κ < 1
    have he : 2 * (1 / 2 - 3 * η / (64 * C)) + 3 * (η / (48 * C)) = 1 - η / (32 * C) := by
      field_simp
      ring
    rw [he]
    have : 0 < η / (32 * C) := by positivity
    linarith
  · -- κ < η
    have : η / (48 * C) < η := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- γ0 > 1/2 − η/(4C)
    have hg : MobPlan.gam0 c (η / (48 * C)) (1 / 2 - η / (16 * C)) =
        (1 / 2 - η / (12 * C)) * m / (1 + m) := by
      unfold MobPlan.gam0
      rw [hlogc, hlog8c]
      have hl8' : Real.log 8 ≠ 0 := by linarith
      field_simp
      ring
    rw [hg, lt_div_iff₀ (by linarith)]
    have hmη : 3 * C ≤ m * η := by
      have := (div_le_iff₀ hη).mp hm3
      linarith
    have key : (1 / 2 - η / (4 * C)) * (1 + m) + (η * m / (6 * C) - 1 / 2 + η / (4 * C)) =
        (1 / 2 - η / (12 * C)) * m := by
      field_simp
      ring
    have hpos : 0 < η * m / (6 * C) - 1 / 2 + η / (4 * C) := by
      have h1 : 1 / 2 ≤ η * m / (6 * C) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : 0 < η / (4 * C) := by positivity
      linarith
    linarith
  · -- E0 (θ − κ) / log(8c) ≤ η/16
    rw [div_le_iff₀ hl8c, hlog8c]
    have hθκ : (1 / 2 - η / (16 * C)) - η / (48 * C) ≤ 1 / 2 := by
      have : 0 ≤ η / (16 * C) := by positivity
      have : 0 ≤ η / (48 * C) := by positivity
      linarith
    have hmE : 8 * E0 ≤ η * m := by
      have h8 : 8 * E0 / η ≤ m := by
        have : 0 ≤ 3 * C / η := by positivity
        linarith
      have := (div_le_iff₀ hη).mp h8
      linarith
    have hA : E0 * ((1 / 2 - η / (16 * C)) - η / (48 * C)) ≤ E0 * (1 / 2) :=
      mul_le_mul_of_nonneg_left hθκ hE0
    have hB : E0 * (1 / 2) ≤ η / 16 * ((1 + m) * Real.log 8) := by
      have h1 : η / 16 * ((1 + m) * 1) ≤ η / 16 * ((1 + m) * Real.log 8) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hl8.le (by linarith)
      nlinarith
    linarith

/-- The exponent of the unmarked part (steps (6), (7)): for `0 ≤ δ ≤ C`,
`−1 − δγ0 + E0(θ−κ)/log(8c) + ε ≤ −1 − δ/2 + η` once `γ0 > 1/2 − η/(4C)`, the `E0` term is `≤ η/16` and
`ε = η/16`. -/
lemma exponent_unmarked (C : ℕ) (hC : 1 ≤ C) (η δ g e ε : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) (hδC : δ ≤ C)
    (hg : 1 / 2 - η / (4 * C) < g) (he : e ≤ η / 16) (hε : ε = η / 16) :
    -1 - δ * g + e + ε ≤ -1 - δ / 2 + η := by
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < C := by linarith
  have h1 : δ * (1 / 2 - η / (4 * C)) ≤ δ * g := mul_le_mul_of_nonneg_left hg.le hδ
  have h2 : δ * (η / (4 * C)) ≤ η / 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end WRootW1234
