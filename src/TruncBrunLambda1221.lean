import TruncBrunResidue1221

namespace TruncBrunLambdaPf1221

open Finset TruncBrunResiduePf1221

 theorem harmonic_split (fa : ℕ) (ν : ℤ) (x : ℝ) :
    (∑ p ∈ ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)) +
    (∑ p ∈ ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)) =
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ)/(p : ℝ) := by
  classical
  simpa using sum_filter_add_sum_filter_not ((Icc 1 ⌊x⌋₊).filter Nat.Prime)
    (fun p : ℕ => ¬p ∣ fa*ν.natAbs) (fun p => (1 : ℝ)/(p : ℝ))

 theorem atR_nonneg {A1 : ℝ} {A2 : ℝ → ℝ} {F : ℕ → ℝ}
    (hF : Trunc.PClass A1 A2 F) (m : ℤ) : 0 ≤ Trunc.atR F m := by
  unfold Trunc.atR
  split_ifs
  · exact hF.1.2.2 _
  · exact le_rfl

 theorem brunLambda (hcall : TruncPlan.BrunCall) (hRecip : TruncPlan.RecipAbs)
    (hPP : TruncPlan.BrunPP) : TruncPlan.BrunLambda := by
  classical
  intro hP A1 A2 fa ν hA1 hA2 hfa hν
  obtain ⟨C,x0,hcall⟩ := hcall hP A1 A2 fa ν hA1 hA2 hfa
  obtain ⟨CP,xP,hPP⟩ := hPP A1 A2 fa ν hfa
  obtain ⟨D,hD⟩ := hRecip
  let HB : ℝ := ∑ p ∈ (fa*ν.natAbs).primeFactors, (1 : ℝ)/(p : ℝ)
  let R : ℝ := Real.exp (D+HB)
  refine ⟨2*max C 0*R+max CP 0, max x0 (max xP (max 3 |(ν : ℝ)|)), ?_⟩
  intro x hx F hF
  have hx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hxr := (le_max_right _ _).trans hx
  have hxP : xP ≤ x := (le_max_left _ _).trans hxr
  have hxr' := (le_max_right _ _).trans hxr
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hxr'
  have hv : |(ν : ℝ)| ≤ x := (le_max_right _ _).trans hxr'
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : 0 ≤ x/Real.log x := div_nonneg hxpos.le hlog.le
  have hlog2pos : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (2*x) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ x)]
  let U : ℝ := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F p/(p : ℝ)
  let G : ℝ := ∑ p ∈ ((Icc 1 ⌊x⌋₊).filter Nat.Prime).filter
    (fun p => ¬p ∣ fa*ν.natAbs), (1 : ℝ)/(p : ℝ)
  have hG : Real.log (Real.log x)-D-HB ≤ G := by
    have hm := (abs_le.mp (hD x (by linarith))).1
    have hb := bad_mass hfa hν x
    have hs := harmonic_split fa ν x
    dsimp [G,HB]
    linarith
  have hsaving0 : Real.log x * Real.exp (-G) ≤ R := by
    rw [←Real.exp_log hlog, ←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hsaving : Real.log (2*x) * Real.exp (-G) ≤ 2*R := by
    calc _ ≤ (2*Real.log x)*Real.exp (-G) := mul_le_mul_of_nonneg_right hlog2 (Real.exp_pos _).le
      _ ≤ _ := by nlinarith [hsaving0]
  let S := (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  have havoid : ∀ n ∈ S, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x →
      ((fa : ℤ)*(n : ℤ)+ν).toNat % p ∉ sieve fa ν x p := by
    intro n hn p hp hpx
    have hnpr := (mem_filter.mp hn).2
    have hni := (mem_filter.mp hn).1
    apply avoid_sieve (affine_pos hfa hx3 hv hni).le _ p hp
    intro q hq hqx hqd
    have hn1 : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hni).1
    rcases (Nat.dvd_prime hnpr).mp hqd with hq1 | hqn
    · exact hq.ne_one hq1
    · have : (q : ℝ) = n := by exact_mod_cast hqn
      linarith
  have hbound := hcall x hx0 F (sieve fa ν x) S hF (sieve_guard fa ν x)
    (fun p hp hxp => sieve_empty le_rfl hxp) (filter_subset _ _) havoid
  rw [exponent_split fa ν hxpos.le le_rfl F] at hbound
  change (∑ n ∈ S, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν)) ≤ C*(x/Real.log x)*Real.exp (U-G) at hbound
  have hbound' : (∑ n ∈ S, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν)) ≤
      max C 0*(x/Real.log x)*Real.exp (U-G) := hbound.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac) (Real.exp_pos _).le)
  have hprime : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
      (2*max C 0*R)*(x/Real.log x)*Real.exp U := by
    calc _ ≤ Real.log (2*x)*∑ n ∈ S, Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) := by
            rw [mul_sum]
            apply sum_le_sum
            intro n hn
            apply mul_le_mul_of_nonneg_right _ (atR_nonneg hF _)
            rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
            have hn2 : (n : ℝ) ≤ 2*x := (Nat.le_floor_iff (by linarith : 0 ≤ 2*x)).mp
              (mem_Ioc.mp (mem_filter.mp hn).1).2
            exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hn).2.pos) hn2
      _ ≤ Real.log (2*x)*(max C 0*(x/Real.log x)*Real.exp (U-G)) :=
            mul_le_mul_of_nonneg_left hbound' hlog2pos
      _ = (max C 0*(x/Real.log x)*Real.exp U) * (Real.log (2*x)*Real.exp (-G)) := by
            rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ (max C 0*(x/Real.log x)*Real.exp U)*(2*R) :=
            mul_le_mul_of_nonneg_left hsaving (by positivity)
      _ = _ := by ring
  have hU : 0 ≤ U := sum_nonneg fun p hp => div_nonneg (hF.1.2.2 _) (Nat.cast_nonneg _)
  have hrest : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
      ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
      max CP 0*(x/Real.log x)*Real.exp U := by
    calc _ ≤ CP*(x/Real.log x) := hPP x hxP F hF
      _ ≤ max CP 0*(x/Real.log x) := mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hU)
  have hsplit := sum_filter_add_sum_filter_not (Ioc ⌊x⌋₊ ⌊2*x⌋₊) Nat.Prime
    (fun n => ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν))
  change _ ≤ (2*max C 0*R+max CP 0)*(x/Real.log x)*Real.exp U
  calc _ = (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν)) +
        ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
          ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) := hsplit.symm
    _ ≤ (2*max C 0*R)*(x/Real.log x)*Real.exp U+max CP 0*(x/Real.log x)*Real.exp U := add_le_add hprime hrest
    _ = _ := by ring

end TruncBrunLambdaPf1221
