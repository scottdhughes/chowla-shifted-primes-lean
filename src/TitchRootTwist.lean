import TitchPlan

/-! Root draft: `Titch.MainTwist` from (T3) `Titch.DkSumBody`, (T4)(i) `TitchPlan.TwistOne`, (T4)(ii)
`TitchPlan.TwistSum`, (T4)(iii) `TitchPlan.ConvSwap` and (T4)(iv, `m > X`) `TitchPlan.SmallTail`. -/

namespace TitchRootTwist

open Finset Titch TitchPlan

/-- The term `m = 0`: `ResPoly k (s ↦ 0^{−s}) T = 0`, since `s ↦ ζ1(s)^k 0^{−s}/s` is identically `0`. -/
lemma resPoly_zero_cpow (k : ℕ) (T : ℝ) : ResPoly k (fun s => ((0 : ℕ) : ℂ) ^ (-s)) T = 0 := by
  have hfun : (fun s : ℂ => zeta1 s ^ k * (0 : ℂ) ^ (-s) / s) = fun _ => 0 := by
    funext s
    by_cases hs : s = 0
    · simp [hs]
    · simp [Complex.zero_cpow (neg_ne_zero.mpr hs)]
  simp only [Nat.cast_zero, ResPoly, resCoeff, hfun, iteratedDeriv_const, zero_div, mul_zero,
    Finset.sum_const_zero, ite_self]

/-- Root: (T3), (T4)(i)-(iv) give `Titch.MainTwist`. -/
theorem mainTwist_of (hS : Titch.DkSumBody) (h1 : TitchPlan.TwistOne) (h2 : TitchPlan.TwistSum)
    (h3 : TitchPlan.ConvSwap) (h4 : TitchPlan.SmallTail) : Titch.MainTwist := by
  intro k hk
  obtain ⟨K0, hK0⟩ := hS k hk
  obtain ⟨C, hC⟩ := h4 k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - 1 / (2 * (k : ℝ)) := ⟨_, rfl⟩
  have ha_half : 1 / 2 ≤ a := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [ha]; linarith
  have hK0nn : 0 ≤ K0 := by
    have h := hK0 1 le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hCnn : 0 ≤ C := by
    have h := hC 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  refine ⟨K0 + C, fun u M X hX hsum hM => ?_⟩
  rw [← ha]
  have hX0 : 0 < X := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun m =>
      if m ∈ Icc 1 ⌊X⌋₊ then u m * ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, dk k n else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, g = fun m =>
      (X : ℂ) * (u m * ResPoly k (fun s => (m : ℂ) ^ (-s)) (Real.log X)) := ⟨_, rfl⟩
  obtain ⟨hsg, htw⟩ := h2 k u (Real.log X) hsum
  have hf0 : ∀ m ∉ Icc 1 ⌊X⌋₊, f m = 0 := fun m hm => by rw [hf]; exact if_neg hm
  have hfs : Summable f := summable_of_ne_finset_zero hf0
  have hgs : Summable g := by rw [hg]; exact hsg.mul_left (X : ℂ)
  have hLHS : ∑ N ∈ Icc 1 ⌊X⌋₊, (∑ d ∈ N.divisors, dk k d * u (N / d)) = ∑' m, f m := by
    rw [h3 k u X, tsum_eq_sum hf0]
    refine Finset.sum_congr rfl (fun m hm => by rw [hf]; exact (if_pos hm).symm)
  have hRHS : (X : ℂ) * ResPoly k (LSeries u) (Real.log X) = ∑' m, g m := by
    rw [htw, ← tsum_mul_left, hg]
  rw [hLHS, hRHS, ← hfs.tsum_sub hgs]
  have hpt : ∀ m : ℕ, ‖f m - g m‖ ≤ (K0 + C) * X ^ a * (‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hg0 : g 0 = 0 := by simp only [hg]; rw [resPoly_zero_cpow]; simp
      have hf00 : f 0 = 0 := hf0 0 (by simp)
      rw [hf00, hg0, sub_zero, norm_zero]
      have : (0 : ℝ) ≤ X ^ a := Real.rpow_nonneg hX0.le _
      have : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg 0) _
      positivity
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hgm : g m = u m * (((X / m : ℝ) : ℂ) * ResPoly k (fun _ => 1) (Real.log (X / m))) := by
        simp only [hg]
        rw [h1 k m (Real.log X) hm1, Real.log_div hX0.ne' hm0.ne']
        push_cast
        ring
      have hXa : 0 ≤ X ^ a := Real.rpow_nonneg hX0.le _
      have hma : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hm0.le _
      have hum : 0 ≤ ‖u m‖ * X ^ a * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      by_cases hmX : m ∈ Icc 1 ⌊X⌋₊
      · have hfm : f m = u m * ∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, dk k n := by rw [hf]; exact if_pos hmX
        rw [hfm, hgm, ← mul_sub, norm_mul]
        have hmle : (m : ℝ) ≤ X := by
          have := (Finset.mem_Icc.mp hmX).2
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hX0.le)
        have hY : 1 ≤ X / m := by rw [le_div_iff₀ hm0]; linarith
        have hb : ‖∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, dk k n -
            ((X / m : ℝ) : ℂ) * ResPoly k (fun _ => 1) (Real.log (X / m))‖ ≤ K0 * (X / m) ^ a := by
          have := hK0 (X / m) hY
          rw [← ha] at this
          exact this
        have hpow : (X / m) ^ a ≤ X ^ a * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hX0.le hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1' (by linarith)) hXa
        calc ‖u m‖ * ‖∑ n ∈ Icc 1 ⌊X / (m : ℝ)⌋₊, dk k n -
              ((X / m : ℝ) : ℂ) * ResPoly k (fun _ => 1) (Real.log (X / m))‖
            ≤ ‖u m‖ * (K0 * (X ^ a * (m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (le_trans hb ?_) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hpow hK0nn
          _ ≤ (K0 + C) * X ^ a * (‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by nlinarith
      · have hfm : f m = 0 := hf0 m hmX
        rw [hfm, zero_sub, norm_neg, hgm, norm_mul]
        have hXm : X < m := by
          have : ⌊X⌋₊ < m := by
            simp only [Finset.mem_Icc, not_and, not_le] at hmX
            exact hmX hm1
          exact Nat.lt_of_floor_lt this
        have hy0 : 0 < X / m := div_pos hX0 hm0
        have hy1 : X / m ≤ 1 := by rw [div_le_one hm0]; exact hXm.le
        have hb := hC (X / m) hy0 hy1
        have hpow : (X / m) ^ (1 / 2 : ℝ) ≤ X ^ a * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hX0.le hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX ha_half) hma
        calc ‖u m‖ * ‖((X / m : ℝ) : ℂ) * ResPoly k (fun _ => 1) (Real.log (X / m))‖
            ≤ ‖u m‖ * (C * (X ^ a * (m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (le_trans hb ?_) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hpow hCnn
          _ ≤ (K0 + C) * X ^ a * (‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by nlinarith
  have hbound_s : Summable (fun m : ℕ => (K0 + C) * X ^ a * (‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)))) :=
    hsum.mul_left _
  have hnorm_s : Summable (fun m => ‖f m - g m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hpt hbound_s
  have hXa : 0 ≤ X ^ a := Real.rpow_nonneg hX0.le _
  calc ‖∑' m, (f m - g m)‖ ≤ ∑' m, ‖f m - g m‖ := norm_tsum_le_tsum_norm hnorm_s
    _ ≤ ∑' m, (K0 + C) * X ^ a * (‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Summable.tsum_le_tsum hpt hnorm_s hbound_s
    _ = (K0 + C) * X ^ a * ∑' m, ‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (K0 + C) * X ^ a * M := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (K0 + C) * M * X ^ a := by ring


end TitchRootTwist
