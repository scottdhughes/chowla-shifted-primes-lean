import TruncPlan

namespace TruncBrunPPPf1221

open Finset

 theorem nonprime_mass (z : ℝ) :
    ∑ n ∈ (Ioc 0 ⌊z⌋₊).filter (fun n : ℕ => ¬n.Prime), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi z - Chebyshev.theta z := by
  classical
  unfold Chebyshev.psi Chebyshev.theta
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [hp]

 theorem atR_nonneg {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n) (m : ℤ) : 0 ≤ Trunc.atR F m := by
  unfold Trunc.atR
  split_ifs <;> simp_all

 theorem atR_bound {A1 : ℝ} {A2 : ℝ → ℝ} {F : ℕ → ℝ} (hF : Trunc.PClass A1 A2 F)
    {x : ℝ} (hx : 3 ≤ x) {fa n : ℕ} {ν : ℤ} (hv : |(ν : ℝ)| ≤ x)
    (hn : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊) :
    Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
      max (A2 (1/4)) 0 * ((2*(fa : ℝ)+1)*x) ^ (1/4 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hn2 : (n : ℝ) ≤ 2*x := (Nat.le_floor_iff (by linarith : 0 ≤ 2*x)).mp (mem_Ioc.mp hn).2
  unfold Trunc.atR
  split_ifs with hm
  · have hnat : 1 ≤ ((fa : ℤ)*(n : ℤ)+ν).toNat := by omega
    have hcast : (((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) = (fa : ℝ)*(n : ℝ)+(ν : ℝ) := by
      have h := Int.toNat_of_nonneg hm.le
      exact_mod_cast h
    have hbound : (((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) ≤ (2*(fa : ℝ)+1)*x := by
      rw [hcast]
      have := (le_abs_self (ν : ℝ)).trans hv
      nlinarith [show (0 : ℝ) ≤ fa by positivity]
    calc F (((fa : ℤ)*(n : ℤ)+ν).toNat)
        ≤ A2 (1/4) * ((((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) ^ (1/4 : ℝ)) :=
          hF.2.2 (1/4) (by norm_num) _ hnat
      _ ≤ max (A2 (1/4)) 0 * ((((fa : ℤ)*(n : ℤ)+ν).toNat : ℝ) ^ (1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max (A2 (1/4)) 0 * ((2*(fa : ℝ)+1)*x) ^ (1/4 : ℝ) := by
          gcongr
  · positivity

 theorem brunPP : TruncPlan.BrunPP := by
  classical
  intro A1 A2 fa ν hfa
  obtain ⟨c, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B : ℝ := max (A2 (1/4)) 0
  let K : ℝ := 2*(fa : ℝ)+1
  let d : ℝ := B * K^(1/4 : ℝ) * max c 0 * Real.sqrt 2
  have hB : 0 ≤ B := le_max_right _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨4*d, max 3 |(ν : ℝ)|, ?_⟩
  intro x hx F hF
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hv : |(ν : ℝ)| ≤ x := (le_max_right _ _).trans hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hw : 0 ≤ B * (K*x)^(1/4 : ℝ) := by positivity
  have hmass : ∑ n ∈ (Ioc 0 ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
      ArithmeticFunction.vonMangoldt n ≤ max c 0 * Real.sqrt (2*x) := by
    rw [nonprime_mass]
    exact (hc (2*x)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hsum : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
      ArithmeticFunction.vonMangoldt n * Trunc.atR F ((fa : ℤ)*(n : ℤ)+ν) ≤
      B * (K*x)^(1/4 : ℝ) * (max c 0 * Real.sqrt (2*x)) := by
    calc _ ≤ ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
        (B * (K*x)^(1/4 : ℝ)) * ArithmeticFunction.vonMangoldt n := by
          apply sum_le_sum
          intro n hn
          simpa only [B, K, mul_comm] using mul_le_mul_of_nonneg_left
            (atR_bound hF hx3 (fa := fa) hv (mem_filter.mp hn).1)
            (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      _ ≤ ∑ n ∈ (Ioc 0 ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime),
        (B * (K*x)^(1/4 : ℝ)) * ArithmeticFunction.vonMangoldt n := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rcases mem_filter.mp hn with ⟨hn, hp⟩
            apply mem_filter.mpr
            exact ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩, hp⟩
          · intro n hn hnot
            exact mul_nonneg hw ArithmeticFunction.vonMangoldt_nonneg
      _ = (B * (K*x)^(1/4 : ℝ)) *
        ∑ n ∈ (Ioc 0 ⌊2*x⌋₊).filter (fun n : ℕ => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hw
  have hid : B * (K*x)^(1/4 : ℝ) * (max c 0 * Real.sqrt (2*x)) = d * x^(3/4 : ℝ) := by
    rw [Real.mul_rpow hK hx0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    dsimp [d]
    rw [Real.sqrt_eq_rpow]
    rw [show (3/4 : ℝ) = 1/4 + 1/2 by norm_num, Real.rpow_add (by linarith : 0 < x)]
    ring
  have hlogbound : Real.log x ≤ 4*x^(1/4 : ℝ) := by
    have := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1/4)
    linarith
  have hpow : x^(3/4 : ℝ) * x^(1/4 : ℝ) = x := by
    rw [← Real.rpow_add (by linarith : 0 < x)]
    norm_num
  have hlast : d*x^(3/4 : ℝ) ≤ 4*d*(x/Real.log x) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog).mpr
    calc d*x^(3/4 : ℝ)*Real.log x ≤ d*x^(3/4 : ℝ)*(4*x^(1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogbound (by positivity)
      _ = 4*d*(x^(3/4 : ℝ)*x^(1/4 : ℝ)) := by ring
      _ = 4*d*x := by rw [hpow]
  exact (hsum.trans_eq hid).trans hlast

end TruncBrunPPPf1221
