import TitchPlan

open Filter MeasureTheory Set
open scoped Topology

namespace T1333

lemma log_weight_bound (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 1 ≤ y →
      (1 + Real.log y) ^ n ≤ B * y ^ (θ / 2) := by
  let q : ℝ := θ / (2 * (n + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨(1 + 1 / q) ^ n, by positivity, ?_⟩
  intro y hy
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hr : 1 ≤ y ^ q := Real.one_le_rpow hy hq.le
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hl := Real.log_le_rpow_div hy0.le hq
  have hbase : 1 + Real.log y ≤ (1 + 1 / q) * y ^ q := by
    calc
      _ ≤ y ^ q + y ^ q / q := add_le_add hr hl
      _ = _ := by ring
  calc
    (1 + Real.log y) ^ n ≤ ((1 + 1 / q) * y ^ q) ^ n :=
      pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log y) hbase n
    _ = (1 + 1 / q) ^ n * y ^ (q * (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ q) n, ← Real.rpow_mul hy0.le]
    _ ≤ (1 + 1 / q) ^ n * y ^ (θ / 2) := by
      gcongr
      have he : q * (n + 1) = θ / 2 := by
        dsimp [q]
        field_simp
      nlinarith


lemma weight_scale (n : ℕ) (θ B U y : ℝ) (hB : 0 ≤ B)
    (hb : (1 + Real.log y) ^ n ≤ B * y ^ (θ / 2)) (hU : 1 ≤ U) (hy : 1 ≤ y) :
    (U * y) ^ (-1 - θ) * (1 + Real.log (U * y)) ^ n ≤
      (B * U ^ (-1 - θ) * (1 + Real.log U) ^ n) * y ^ (-1 - θ / 2) := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlu : 0 ≤ Real.log U := Real.log_nonneg hU
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hluy : 0 ≤ Real.log (U * y) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hU hy)
  have hw : 1 + Real.log (U * y) ≤ (1 + Real.log U) * (1 + Real.log y) := by
    rw [Real.log_mul hU0.ne' hy0.ne']
    nlinarith
  calc
    _ ≤ (U * y) ^ (-1 - θ) * ((1 + Real.log U) * (1 + Real.log y)) ^ n := by
      gcongr
    _ ≤ (U * y) ^ (-1 - θ) * ((1 + Real.log U) ^ n * (B * y ^ (θ / 2))) := by
      rw [mul_pow]
      gcongr
    _ = _ := by
      rw [Real.mul_rpow hU0.le hy0.le]
      have hr : y ^ (-1 - θ) * y ^ (θ / 2) = y ^ (-1 - θ / 2) := by
        rw [← Real.rpow_add hy0]
        congr 1
        ring
      calc
        _ = (B * U ^ (-1 - θ) * (1 + Real.log U) ^ n) *
          (y ^ (-1 - θ) * y ^ (θ / 2)) := by ring
        _ = _ := by rw [hr]

lemma tail_bound (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : ℝ → ℂ) (K : ℝ), 0 ≤ K → Measurable g →
      (∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ K * t ^ (-1 - θ) * (1 + Real.log t) ^ n) →
      ∀ U : ℝ, 1 ≤ U → IntegrableOn g (Ioi U) ∧
        ‖∫ t in Ioi U, g t‖ ≤ K * D * U ^ (-θ) * (1 + Real.log U) ^ n := by
  obtain ⟨B, hB, hb⟩ := log_weight_bound n θ hθ
  refine ⟨B * (2 / θ), mul_nonneg hB (by positivity), ?_⟩
  intro g K hK hg hgb U hU
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let A : ℝ := K * B * U ^ (-1 - θ) * (1 + Real.log U) ^ n
  have hlu : 0 ≤ Real.log U := Real.log_nonneg hU
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpow : -1 - θ / 2 < (-1 : ℝ) := by linarith
  have hi : IntegrableOn (fun y : ℝ => A * y ^ (-1 - θ / 2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hpow zero_lt_one).const_mul A
  have hdom : ∀ y : ℝ, y ∈ Ioi 1 → ‖g (U * y)‖ ≤ A * y ^ (-1 - θ / 2) := by
    intro y hy
    calc
      _ ≤ K * (U * y) ^ (-1 - θ) * (1 + Real.log (U * y)) ^ n :=
        hgb _ (one_le_mul_of_one_le_of_one_le hU hy.le)
      _ ≤ K * ((B * U ^ (-1 - θ) * (1 + Real.log U) ^ n) * y ^ (-1 - θ / 2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (weight_scale n θ B U y hB (hb y hy.le) hU hy.le) hK
      _ = _ := by dsimp [A]; ring
  have hgi : IntegrableOn (fun y : ℝ => g (U * y)) (Ioi 1) := by
    apply hi.mono' (hg.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hdom y hy
  have hgU : IntegrableOn g (Ioi U) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff g 1 hU0).mp hgi
  refine ⟨hgU, ?_⟩
  have hint : (∫ y in Ioi (1 : ℝ), A * y ^ (-1 - θ / 2)) = A * (2 / θ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hpow zero_lt_one]
    simp only [Real.one_rpow]
    congr 1
    rw [show -1 - θ / 2 + 1 = -(θ / 2) by ring]
    simp only [neg_div_neg_eq, one_div_div]
  have hle : ‖∫ y in Ioi (1 : ℝ), g (U * y)‖ ≤ A * (2 / θ) := by
    rw [← hint]
    exact norm_integral_le_of_norm_le hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hdom y hy)
  have hscale := integral_comp_mul_left_Ioi' g 1 hU0
  simp only [mul_one] at hscale
  rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hU0]
  calc
    U * ‖∫ x in Ioi (1 : ℝ), g (U * x)‖ ≤ U * (A * (2 / θ)) :=
      mul_le_mul_of_nonneg_left hle hU0.le
    _ = K * (B * (2 / θ)) * U ^ (-θ) * (1 + Real.log U) ^ n := by
      dsimp [A]
      have hr : U * U ^ (-1 - θ) = U ^ (-θ) := by
        nth_rw 1 [← Real.rpow_one U]
        rw [← Real.rpow_add hU0]
        congr 1
        ring
      calc
        _ = K * (B * (2 / θ)) * (U * U ^ (-1 - θ)) * (1 + Real.log U) ^ n := by ring
        _ = _ := by rw [hr]

end T1333
