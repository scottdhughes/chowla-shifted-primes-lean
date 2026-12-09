import TruncBrunResidue1221

namespace TruncBrunLwPf1221

open Finset TruncBrunResiduePf1221

 theorem cz_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  apply prod_nonneg
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  exact div_nonneg (by linarith) (by linarith)

 theorem rough_nodvd {w : ℝ} {n : ℕ} (hn : n ≠ 0) (hrough : ArcsMS.RZ w n = 1) :
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → ¬p ∣ n := by
  intro p hp hpw hpd
  have hcond : ∀ q ∈ n.primeFactors, w < (q : ℝ) := by
    unfold ArcsMS.RZ at hrough
    split_ifs at hrough with h
    · exact h
    · norm_num at hrough
  exact (not_lt_of_ge hpw) (hcond p (hp.mem_primeFactors hpd hn))

 theorem cz_saving (hCZ : TruncPlan.CZExp) {fa : ℕ} {ν : ℤ}
    (hfa : 1 ≤ fa) (hν : ν ≠ 0) (w : ℝ) :
    Rough.cZ w * Real.exp (-(∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter
      (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ))) ≤
        Real.exp (1 + ∑ p ∈ (fa*ν.natAbs).primeFactors, (1 : ℝ)/(p : ℝ)) := by
  classical
  have hsplit :
      (∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)) +
      (∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun p => p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)) =
        ∑ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ) := by
    simpa using sum_filter_add_sum_filter_not ((Icc 1 ⌊w⌋₊).filter Nat.Prime)
      (fun p : ℕ => ¬p ∣ fa*ν.natAbs) (fun p => (1 : ℝ)/(p : ℝ))
  calc _ ≤ Real.exp (1 + ∑ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ)) *
      Real.exp (-(∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter
        (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ))) :=
          mul_le_mul_of_nonneg_right (hCZ w) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hbad := bad_mass hfa hν w
      linarith

 theorem brunLw (hcall : TruncPlan.BrunCall) (hCZ : TruncPlan.CZExp) : TruncPlan.BrunLw := by
  classical
  intro hP A1 A2 fa ν hA1 hA2 hfa hν
  obtain ⟨C,x0,hcall⟩ := hcall hP A1 A2 fa ν hA1 hA2 hfa
  let R : ℝ := Real.exp (1 + ∑ p ∈ (fa*ν.natAbs).primeFactors, (1 : ℝ)/(p : ℝ))
  refine ⟨max C 0 * R, max x0 (max 3 |(ν : ℝ)|), ?_⟩
  intro x hx F w hF hw hwx
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hxr := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hxr
  have hv : |(ν : ℝ)| ≤ x := (le_max_right _ _).trans hxr
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : 0 ≤ x/Real.log x := div_nonneg (by linarith) hlog.le
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n => ArcsMS.RZ w n = 1)
  have hbound := hcall x hx0 F (sieve fa ν w) S hF (sieve_guard fa ν w)
    (fun p hp hxp => sieve_empty hwx hxp) (filter_subset _ _)
    (fun n hn p hp hpx => avoid_sieve (affine_pos hfa hx3 hv (mem_filter.mp hn).1).le
      (rough_nodvd (by have := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega) (mem_filter.mp hn).2) p hp)
  rw [exponent_split fa ν (by linarith : 0 ≤ w) hwx F] at hbound
  have hsum : ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, Cof2.Lw w n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) =
      Rough.cZ w * ∑ n ∈ S, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro n hn
    unfold Cof2.Lw ArcsMS.RZ
    split_ifs <;> simp_all
  have hsaving := cz_saving hCZ hfa hν w
  have hC : C * (x/Real.log x) * Real.exp
        ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ)) -
         (∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ))) ≤
      max C 0 * (x/Real.log x) * Real.exp
        ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ)) -
         (∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ))) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac) (Real.exp_pos _).le
  rw [hsum]
  calc _ ≤ Rough.cZ w * (max C 0 * (x/Real.log x) * Real.exp
        ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ)) -
         (∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hbound.trans hC) (cz_nonneg w)
    _ = (max C 0 * (x/Real.log x) * Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ))) *
        (Rough.cZ w * Real.exp (-(∑ p ∈ ((Icc 1 ⌊w⌋₊).filter Nat.Prime).filter
          (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)))) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (max C 0 * (x/Real.log x) * Real.exp (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ))) * R :=
        mul_le_mul_of_nonneg_left hsaving (by positivity)
    _ = _ := by ring

end TruncBrunLwPf1221
