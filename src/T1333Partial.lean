import T1333Tail
import T1333Abel
import T1333Poly

open MeasureTheory Set Finset
open scoped Topology

namespace T1333

lemma rpow_div_pow (t a : ℝ) (m : ℕ) (ht : 0 < t) :
    t ^ a / t ^ m = t ^ (a - m) := by
  rw [← Real.rpow_natCast t m, ← Real.rpow_sub ht]

 theorem partialSum : TitchPlan.PartialSum := by
  intro n θ f c K hθ h
  have hK : 0 ≤ K := by
    have h1 := h 1 le_rfl
    simp only [Real.log_one, Real.one_rpow, add_zero, one_pow, mul_one] at h1
    exact le_trans (norm_nonneg _) h1
  let E : ℝ → ℂ := fun t => psum f t - (t : ℂ) * poly n c (Real.log t)
  let g : ℝ → ℂ := fun t => E t / (t : ℂ) ^ 2
  have hmP : Measurable (fun t : ℝ => poly n c (Real.log t)) := by
    unfold poly
    fun_prop
  have hmE : Measurable E := (psum_measurable f).sub (Complex.measurable_ofReal.mul hmP)
  have hmg : Measurable g := hmE.div (Complex.measurable_ofReal.pow_const 2)
  have hE (t : ℝ) (ht : 1 ≤ t) :
      ‖E t‖ ≤ K * t ^ (1 - θ) * (1 + Real.log t) ^ n := h t ht
  have hgb (t : ℝ) (ht : 1 ≤ t) :
      ‖g t‖ ≤ K * t ^ (-1 - θ) * (1 + Real.log t) ^ n := by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    dsimp [g]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    calc
      _ ≤ (K * t ^ (1 - θ) * (1 + Real.log t) ^ n) / t ^ 2 :=
        div_le_div_of_nonneg_right (hE t ht) (sq_nonneg t)
      _ = K * (t ^ (1 - θ) / t ^ 2) * (1 + Real.log t) ^ n := by ring
      _ = _ := by rw [rpow_div_pow t (1 - θ) 2 ht0]; congr 2 <;> norm_num <;> ring
  obtain ⟨D, hD, ht⟩ := tail_bound n θ hθ
  have hg1 := (ht g K hK hmg hgb 1 le_rfl).1
  let e : ℂ := ∫ t in Set.Ioi 1, g t
  obtain ⟨b, hb⟩ := poly_assemble n c e
  refine ⟨b, K * (1 + D), ?_⟩
  intro U hU
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hUn : (U : ℂ) ≠ 0 := by exact_mod_cast hU0.ne'
  have hgU := ht g K hK hmg hgb U hU
  have hgI : IntegrableOn g (Set.Ioc 1 U) := hg1.mono_set Set.Ioc_subset_Ioi_self
  have hpI : IntegrableOn (fun t : ℝ => poly n c (Real.log t) / (t : ℂ)) (Set.Ioc 1 U) :=
    (poly_integrable n c U).mono_set Set.Ioc_subset_Icc_self
  have hdec : (∫ t in Set.Ioc 1 U, psum f t / (t : ℂ) ^ 2) =
      (∫ t in Set.Ioc 1 U, g t) + anti n c (Real.log U) := by
    rw [← poly_integral n c U hU, ← integral_add hgI hpI]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht'
    change psum f t / (t : ℂ) ^ 2 = g t + poly n c (Real.log t) / (t : ℂ)
    have htn : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one ht'.1))
    dsimp [g, E]
    field_simp
    <;> ring
  have hset : Set.Ioi (1 : ℝ) \ Set.Ioi U = Set.Ioc 1 U := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_lt]
  have htail : (∫ t in Set.Ioc 1 U, g t) = e - ∫ t in Set.Ioi U, g t := by
    have hh := setIntegral_sdiff measurableSet_Ioi hg1 (Set.Ioi_subset_Ioi hU)
    simpa only [hset] using hh
  have hAU : psum f U / (U : ℂ) = poly n c (Real.log U) + E U / (U : ℂ) := by
    dsimp [E]
    field_simp
    <;> ring
  have hfinal : (∑ a ∈ Finset.Icc 1 ⌊U⌋₊, f a / (a : ℂ)) -
      (∑ j ∈ range (n + 2), b j * (Real.log U : ℂ) ^ j) =
        E U / (U : ℂ) - ∫ t in Set.Ioi U, g t := by
    rw [abel f U hU, hAU, hdec, htail, ← hb (Real.log U)]
    ring
  have hend : ‖E U / (U : ℂ)‖ ≤ K * U ^ (-θ) * (1 + Real.log U) ^ n := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU0]
    calc
      _ ≤ (K * U ^ (1 - θ) * (1 + Real.log U) ^ n) / U :=
        div_le_div_of_nonneg_right (hE U hU) hU0.le
      _ = K * (U ^ (1 - θ) / U ^ 1) * (1 + Real.log U) ^ n := by ring
      _ = _ := by rw [rpow_div_pow U (1 - θ) 1 hU0]; congr 2 <;> norm_num
  rw [hfinal]
  calc
    _ ≤ ‖E U / (U : ℂ)‖ + ‖∫ t in Set.Ioi U, g t‖ := norm_sub_le _ _
    _ ≤ K * U ^ (-θ) * (1 + Real.log U) ^ n +
        K * D * U ^ (-θ) * (1 + Real.log U) ^ n := add_le_add hend hgU.2
    _ = _ := by ring

end T1333
