import SqVrTail1431

noncomputable section
open Classical Finset ArithmeticFunction SqVrArithmetic1431 SqVrReindex1431 SqVrTail1431
namespace SqVrError1431

lemma error_z (y : ℝ) (hy : 1 ≤ y) (ν : ℤ) (w : ℝ) (hw : 1 < w) (r N : ℕ) (hr1 : 1 ≤ r) :
    ‖TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊
      (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N -
      (((if Cof2Plan.Pfr 1 ν w r ∧ Nat.Coprime r N then
        Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) * SqPlan.Gr ν w r N else 0 : ℝ)) : ℂ)‖ ≤
      Rough.cZ w ^ 4 * ((r : ℝ) / y ^ (1 / 100 : ℝ))^(1 / Real.log w) := by
  have hz := cz_nonneg w
  have hE : 0 < y ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hσ : 0 ≤ 1 / Real.log w := div_nonneg zero_le_one (Real.log_pos hw).le
  have hA : 0 ≤ ((r : ℝ) / y ^ (1 / 100 : ℝ))^(1 / Real.log w) :=
    Real.rpow_nonneg (by positivity) _
  by_cases h : Cof2Plan.Pfr 1 ν w r ∧ Nat.Coprime r N
  · rw [if_pos h, vr_tail y hy ν w r N h.1 h.2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hid : Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) *
        (SqPlan.Gr ν w r N - tail ν w (y ^ (1 / 100 : ℝ)) r N) -
        (Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) * SqPlan.Gr ν w r N) =
        -(Rough.cZ w * (Cof2Plan.mu r / (r.totient : ℝ)) * tail ν w (y ^ (1 / 100 : ℝ)) r N) := by ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_of_nonneg hz]
    have hφ1 : (1 : ℝ) ≤ r.totient := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < r))
    have hφ : 0 < (r.totient : ℝ) := by linarith
    have hmf : |Cof2Plan.mu r / (r.totient : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hφ]
      exact (div_le_one hφ).mpr ((mu_abs_le_one r).trans hφ1)
    have ht := (rankin ν w _ _ r N hE hσ).trans
      (mul_le_mul_of_nonneg_left (product_envelope ν w r N hw) hA)
    calc
      _ ≤ Rough.cZ w * 1 *
          (((r : ℝ) / y ^ (1 / 100 : ℝ))^(1 / Real.log w) * Rough.cZ w ^ 3) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hmf hz
        · exact ht
        · exact abs_nonneg _
        · positivity
      _ = _ := by ring
  · rw [if_neg h, vr_ineligible y ν w r N h]
    simp only [Complex.ofReal_zero, sub_self, norm_zero]
    positivity

lemma pre_error (C : ℝ) (y : ℝ) (hy : 1 ≤ y) (ν : ℤ) (w : ℝ) (hw : 1 < w)
    (hC : Rough.cZ w ≤ C * Real.log w) (r N : ℕ) (hr1 : 1 ≤ r) :
    ‖TypeI.Vr ⌊y ^ (9 / 20 : ℝ)⌋₊
      (fun e => ((Cof2Plan.Wmod y 1 ν w e : ℝ) : ℂ)) r N -
      (((if Cof2Plan.Pfr 1 ν w r ∧ Nat.Coprime r N then
        Rough.cZ w * Cof2Plan.mu r / (r.totient : ℝ) * SqPlan.Gr ν w r N else 0 : ℝ)) : ℂ)‖ ≤
      C^4 * (Real.log w)^4 * Real.exp ((Real.log (r : ℝ) - Real.log y / 100) / Real.log w) := by
  have hy0 : 0 < y := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hE : 0 < y ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hpow : ((r : ℝ) / y ^ (1 / 100 : ℝ))^(1 / Real.log w) =
      Real.exp ((Real.log (r : ℝ) - Real.log y / 100) / Real.log w) := by
    rw [Real.rpow_def_of_pos (div_pos hr0 hE), Real.log_div hr0.ne' hE.ne', Real.log_rpow hy0]
    congr 1
    ring
  have h := error_z y hy ν w hw r N hr1
  rw [hpow] at h
  refine h.trans ?_
  have hz := cz_nonneg w
  calc
    _ ≤ (C * Real.log w)^4 * Real.exp ((Real.log (r : ℝ) - Real.log y / 100) / Real.log w) := by
      gcongr
    _ = _ := by ring

end SqVrError1431
