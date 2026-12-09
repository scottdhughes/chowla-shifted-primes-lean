import TitchPlan

open Finset MeasureTheory Set
open scoped Topology

namespace T1333

noncomputable def poly (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (n + 1), c j * z ^ j

noncomputable def anti (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (n + 1), c j / (j + 1) * z ^ (j + 1)

lemma anti_deriv (n : ℕ) (c : ℕ → ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => anti n c (Real.log x)) (poly n c (Real.log t) / (t : ℂ)) t := by
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
    simpa using (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hj (j : ℕ) : HasDerivAt
      (fun x : ℝ => c j / (j + 1) * (Real.log x : ℂ) ^ (j + 1))
      (c j * (Real.log t : ℂ) ^ j / (t : ℂ)) t := by
    convert (hlog.pow (j + 1)).const_mul (c j / (j + 1)) using 1
    push_cast
    simp only [Nat.add_sub_cancel, div_eq_mul_inv]
    have he : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    field_simp
  have hh := HasDerivAt.sum (fun j (_ : j ∈ range (n + 1)) => hj j)
  have he : (∑ j ∈ range (n + 1), fun x : ℝ => c j / (j + 1) * (Real.log x : ℂ) ^ (j + 1)) =
      (fun x : ℝ => anti n c (Real.log x)) := by
    funext x
    simp [anti]
  rw [he] at hh
  simpa [poly, sum_div] using! hh

lemma poly_integrable (n : ℕ) (c : ℕ → ℂ) (U : ℝ) :
    IntegrableOn (fun t : ℝ => poly n c (Real.log t) / (t : ℂ)) (Set.Icc 1 U) := by
  have hlog : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Icc 1 U) := by
    intro x hx
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (by linarith [hx.1]))).continuousWithinAt
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  apply ContinuousOn.div
  · unfold poly
    exact continuousOn_finset_sum _ (fun j hj => continuousOn_const.mul (hlog.pow j))
  · exact Complex.continuous_ofReal.continuousOn
  · intro x hx
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))

lemma poly_integral (n : ℕ) (c : ℕ → ℂ) (U : ℝ) (hU : 1 ≤ U) :
    (∫ t in Set.Ioc 1 U, poly n c (Real.log t) / (t : ℂ)) = anti n c (Real.log U) := by
  rw [← intervalIntegral.integral_of_le hU]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr (poly_integrable n c U)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (hx : x ∈ Set.uIcc 1 U) => anti_deriv n c x (by
      rw [Set.uIcc_of_le hU] at hx
      linarith [hx.1])) hi
  simpa [anti, Real.log_one] using H

lemma poly_assemble (n : ℕ) (c : ℕ → ℂ) (e : ℂ) :
    ∃ b : ℕ → ℂ, ∀ z : ℂ,
      poly n c z + anti n c z + e = ∑ j ∈ range (n + 2), b j * z ^ j := by
  let a : ℕ → ℂ := fun j => if j = 0 then 0 else c (j - 1) / j
  let b : ℕ → ℂ := fun j => (if j < n + 1 then c j else 0) + a j + (if j = 0 then e else 0)
  refine ⟨b, ?_⟩
  intro z
  have hp : ∑ j ∈ range (n + 2), (if j < n + 1 then c j else 0) * z ^ j = poly n c z := by
    rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ]
    simp only [lt_self_iff_false, ite_false, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [if_pos (mem_range.mp hj)]
  have ha : ∑ j ∈ range (n + 2), a j * z ^ j = anti n c z := by
    rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ']
    simp only [a, if_pos rfl, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    simp [a, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have he : ∑ j ∈ range (n + 2), (if j = 0 then e else 0) * z ^ j = e := by
    simp [ite_mul]
  simp only [b, add_mul, sum_add_distrib, hp, ha, he]

end T1333
