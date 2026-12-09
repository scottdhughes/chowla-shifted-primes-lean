import ParPlan

/-! Local proof of `ParPlan.AddNonVac`, with no plan or pin input.
Omega is additive (coprime 0 n forces n = 1); for x large, w = exp(L^(1/2)) <= x/4, and Bertrand gives a prime
p in (x/2 - 1, x], so p > w, p > abs nu, and the term p lies in both sums of `Par.AddAt` with k = Omega(p + nu). -/

namespace NonVac1174

open Finset Filter

theorem range_eventually (B : ℝ) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    1 ≤ Real.log x ∧ Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * B) 1 one_pos
  have hev : ∀ᶠ s : ℝ in atTop, s ^ (2 * B) * Real.exp (-1 * s) < 1 :=
    (tendsto_order.1 h0).2 1 one_pos
  have hs : Tendsto (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hev2 := hs.eventually hev
  have hev3 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hev2.and hev3)
  refine ⟨X, fun x hx => ⟨(hX x hx).2, ?_⟩⟩
  obtain ⟨h1, hL⟩ := hX x hx
  have hL0 : 0 ≤ Real.log x := by linarith
  have heq : (Real.log x ^ (1 / 2 : ℝ)) ^ (2 * B) = Real.log x ^ B := by
    rw [← Real.rpow_mul hL0]; congr 1; ring
  have h1' : (Real.log x ^ (1 / 2 : ℝ)) ^ (2 * B) * Real.exp (-1 * Real.log x ^ (1 / 2 : ℝ)) < 1 := h1
  rw [heq] at h1'
  have hexp : Real.exp (-1 * Real.log x ^ (1 / 2 : ℝ)) = (Real.exp (Real.log x ^ (1 / 2 : ℝ)))⁻¹ := by
    rw [neg_one_mul, Real.exp_neg]
  rw [hexp] at h1'
  have hpos : 0 < Real.exp (Real.log x ^ (1 / 2 : ℝ)) := Real.exp_pos _
  rw [mul_inv_lt_iff₀ hpos, one_mul] at h1'
  exact h1'.le

theorem cZ_pos (w : ℝ) : 0 < Rough.cZ w := by
  unfold Rough.cZ
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact div_pos (by linarith) (by linarith)

theorem addNonVac : ParPlan.AddNonVac := by
  refine ⟨?_, ?_⟩
  · intro m n hmn
    funext j
    simp only [Pi.add_apply]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have : n = 1 := (Nat.coprime_zero_left n).mp hmn
      subst this; simp
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : m = 1 := (Nat.coprime_zero_right m).mp hmn
      subst this; simp
    rw [ArithmeticFunction.cardFactors_mul hm.ne' hn.ne']; push_cast; ring
  · intro B0 ν hν
    obtain ⟨X, hX⟩ := range_eventually B0
    refine ⟨max (max X (Real.exp 4)) (2 * |(ν : ℝ)| + 4), fun x hx => ?_⟩
    have hxX : X ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxe : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxν : 2 * |(ν : ℝ)| + 4 ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨_, hrange⟩ := hX x hxX
    refine ⟨hrange, ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe
    have hL4 : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hxe
    set L := Real.log x with hLdef
    set w := Real.exp (L ^ (1 / 2 : ℝ)) with hw
    -- w ≤ x / 4
    have hsqrt : L ^ (1 / 2 : ℝ) ≤ L - Real.log 4 := by
      have hs : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
      rw [hs]
      have hl4 : Real.log 4 < 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [this]; have := Real.log_two_lt_d9; linarith
      have h1 : Real.sqrt L ≤ L / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      linarith
    have hwx : w ≤ x / 4 := by
      calc w ≤ Real.exp (L - Real.log 4) := Real.exp_le_exp.mpr hsqrt
        _ = x / 4 := by rw [Real.exp_sub, hLdef, Real.exp_log hxpos, Real.exp_log (by norm_num)]
    -- a prime in (x/2 - 1, x]
    set n0 := ⌊x / 2⌋₊ with hn0
    have hn0pos : n0 ≠ 0 := by
      have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by push_cast; linarith [abs_nonneg (ν : ℝ)])
      omega
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n0 hn0pos
    have hn0r : x / 2 - 1 < (n0 : ℝ) := by
      have := Nat.lt_floor_add_one (x / 2); rw [← hn0] at this; linarith
    have hpx : (p : ℝ) ≤ x := by
      have h2n : (p : ℝ) ≤ 2 * (n0 : ℝ) := by exact_mod_cast hle
      have : (n0 : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
      linarith
    have hpgt : x / 2 - 1 < (p : ℝ) := by
      have : (n0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
      linarith
    have hx4 : (4 : ℝ) ≤ x := by linarith [abs_nonneg (ν : ℝ)]
    have hpw : w < (p : ℝ) := by linarith
    have hpν : |(ν : ℝ)| < (p : ℝ) := by linarith [abs_nonneg (ν : ℝ)]
    have hpν' : 0 < (p : ℤ) + ν := by
      have h1 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
      have : (0 : ℝ) < (p : ℝ) + (ν : ℝ) := by linarith
      exact_mod_cast this
    have hpI : p ∈ Icc 1 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨hp.one_lt.le, Nat.le_floor hpx⟩
    refine ⟨fun _ : Fin 1 => (ArithmeticFunction.cardFactors ((p : ℤ) + ν).toNat : ℤ), ?_, ?_⟩
    · refine Finset.sum_pos' (fun q hq => ?_) ⟨p, ?_, ?_⟩
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        exact Real.log_nonneg hq1
      · exact Finset.mem_filter.mpr ⟨hpI, hp, hpν', rfl⟩
      · exact Real.log_pos (by exact_mod_cast hp.one_lt)
    · refine Finset.sum_pos' (fun q _ => ?_) ⟨p, ?_, ?_⟩
      · unfold Cof2.Lw ArcsMS.RZ
        exact mul_nonneg (cZ_pos _).le (by split_ifs <;> norm_num)
      · exact Finset.mem_filter.mpr ⟨hpI, hpν', rfl⟩
      · unfold Cof2.Lw ArcsMS.RZ
        have hR : ∀ q ∈ p.primeFactors, w < (q : ℝ) := by
          intro q hq; rw [hp.primeFactors, Finset.mem_singleton] at hq; rw [hq]; exact hpw
        rw [if_pos hR, mul_one]
        exact cZ_pos _

end NonVac1174
