import ModuliLowPlan

namespace PinCheck1531
open ModuliLowPlan

lemma hL : Real.log (Real.exp (Real.exp 1)) = Real.exp 1 := Real.log_exp _
lemma hLL : Real.log (Real.log (Real.exp (Real.exp 1))) = 1 := by rw [hL, Real.log_exp]

lemma phi0 (x : ℝ) : phiL 0 0 x = x := by
  simp [phiL, Y0L, sigmaL, wL, startL]

lemma sig11 : sigmaL 1 1 (Real.exp (Real.exp 1)) = 17 := by
  simp only [sigmaL, wL, startL, hLL, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

theorem pin : PlanPinL := by
  refine ⟨?_, sig11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [wL, startL, hLL]; norm_num
  · simp only [Y0L, sig11]; norm_num
  · simp only [deltaL]; norm_num
  · rw [hL, Real.exp_one_rpow]; simp only [Y0L, sig11, deltaL]; norm_num
  · ext h
    simp only [moduliL, phi0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h3' : 5 < h := by exact_mod_cast (show (5 : ℝ) < h by linarith)
      interval_cases h <;> simp_all <;> revert h5 <;> decide
    · rintro (rfl | rfl | rfl) <;> norm_num <;> decide
  · ext h
    simp only [moduliL, phi0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h3' : 5 < h := by exact_mod_cast (show (5 : ℝ) < h by linarith)
      interval_cases h <;> simp_all <;> revert h4 h5 <;> decide
    · rintro (rfl | rfl) <;> norm_num <;> decide
  · ext h
    simp only [moduliL, phi0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h3' : 5 < h := by exact_mod_cast (show (5 : ℝ) < h by linarith)
      interval_cases h <;> simp_all <;> revert h4 h5 <;> decide
    · rintro (rfl | rfl) <;> norm_num <;> decide
  · ext p
    simp only [primesAt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(2 : ℝ) * 6⌋₊ = 12 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h5' : 6 < p := by exact_mod_cast h5
      interval_cases p <;> simp_all <;> revert h3 h4 <;> decide
    · rintro (rfl | rfl) <;> norm_num <;> decide
  · ext p
    simp only [primesAt, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
    have : ⌊(2 : ℝ) * 6⌋₊ = 12 := by norm_num
    rw [this]
    rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have h5' : 6 < p := by exact_mod_cast h5
    interval_cases p <;> revert h3 h4 <;> decide
  · ext p
    simp only [primesAt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(2 : ℝ) * 7⌋₊ = 14 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h5' : 7 < p := by exact_mod_cast h5
      interval_cases p <;> simp_all <;> revert h3 h4 <;> decide
    · rintro rfl; norm_num
  · ext p
    simp only [primesAt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    have : ⌊(2 : ℝ) * (11 / 2)⌋₊ = 11 := by norm_num
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      have h5' : 5 < p := by
        have : (5 : ℝ) < p := by linarith
        exact_mod_cast this
      interval_cases p <;> simp_all <;> revert h3 h4 <;> decide
    · rintro (rfl | rfl) <;> norm_num <;> decide

end PinCheck1531
