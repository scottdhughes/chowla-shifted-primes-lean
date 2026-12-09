import OmFinalDefs
import OmegaSDPf_Value

namespace OmFinalGConv1626

open Finset Filter Topology

/-- Every local factor is strictly positive, including at alpha = 0. -/
theorem gfac_pos (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3)
    (q : ℕ) (hq : 2 < q) : 0 < OmegaSD.gfac a q := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hd : 0 < ((q : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd4 : (4 : ℝ) ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
  have h1 : 0 < 1 - a / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq0]; linarith
  have h2 : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq0]; linarith
  have h3 : 0 < 1 - (1 - a) / ((q : ℝ) - 1) ^ 2 := by
    have : (1 - a) / ((q : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hd]; nlinarith
    linarith
  exact mul_pos (mul_pos (inv_pos.mpr h1) (Real.rpow_pos_of_pos h2 _)) h3

theorem gAll_pos (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) (q : ℕ) :
    0 < OmFinal.gAll a q := by
  unfold OmFinal.gAll
  split_ifs with h
  · exact gfac_pos a ha0 ha3 q h.2
  · norm_num

/-- A uniform logarithmic estimate; no primality hypothesis is needed. -/
theorem log_gfac_bound (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3)
    (q : ℕ) (hq : 4 ≤ q) :
    |Real.log (OmegaSD.gfac a q)| ≤ 56 * ((q : ℝ) ^ 2)⁻¹ := by
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq2 : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hq0
  have hd : 0 < ((q : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd4 : (4 : ℝ) ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
  have hdq : (q : ℝ) ^ 2 ≤ 4 * ((q : ℝ) - 1) ^ 2 := by nlinarith
  have hn : |1 - a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  set t : ℝ := (1 - a) / ((q : ℝ) - 1) ^ 2 with htdef
  have ht : |t| ≤ 1 / 2 := by
    rw [htdef, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    nlinarith
  have ht8 : |t| ≤ 8 / (q : ℝ) ^ 2 := by
    rw [htdef, abs_div, abs_of_pos hd, div_le_div_iff₀ hd hq2]
    nlinarith [mul_le_mul_of_nonneg_right hn hq2.le]
  have hlog := Real.abs_log_sub_add_sum_range_le (show |t| < 1 by linarith) 0
  simp only [range_zero, sum_empty, zero_add, zero_add, pow_one] at hlog
  have hc : |Real.log (1 - t)| ≤ 16 * ((q : ℝ) ^ 2)⁻¹ := by
    calc |Real.log (1 - t)| ≤ |t| / (1 - |t|) := hlog
      _ ≤ 2 * |t| := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - |t|)]
        nlinarith [mul_nonneg (abs_nonneg t) (show 0 ≤ 1 - 2 * |t| by linarith)]
      _ ≤ 2 * (8 / (q : ℝ) ^ 2) := by linarith
      _ = 16 * ((q : ℝ) ^ 2)⁻¹ := by ring
  have hx : 1 / (q : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hq0 (by norm_num : (0 : ℝ) < 4)]; linarith
  have hm := OmegaSDPf_Value.log_bound a (1 / q) ha0 ha3 (by positivity) hx
  have h1 : 0 < 1 - a / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq0]; linarith
  have h2 : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq0]; linarith
  have h3 : 0 < 1 - t := by linarith [le_abs_self t]
  have hid : Real.log (OmegaSD.gfac a q) =
      (a * Real.log (1 - 1 / (q : ℝ)) - Real.log (1 - a / (q : ℝ))) +
        Real.log (1 - t) := by
    rw [OmegaSD.gfac, Real.log_mul (mul_pos (inv_pos.mpr h1)
      (Real.rpow_pos_of_pos h2 _)).ne' h3.ne',
      Real.log_mul (inv_pos.mpr h1).ne' (Real.rpow_pos_of_pos h2 _).ne',
      Real.log_inv, Real.log_rpow h2]
    ring
  rw [hid]
  calc |(a * Real.log (1 - 1 / (q : ℝ)) - Real.log (1 - a / (q : ℝ))) +
        Real.log (1 - t)| ≤
      |a * Real.log (1 - 1 / (q : ℝ)) - Real.log (1 - a / (q : ℝ))| +
        |Real.log (1 - t)| := abs_add_le _ _
    _ ≤ 40 * ((q : ℝ) ^ 2)⁻¹ + 16 * ((q : ℝ) ^ 2)⁻¹ := by
      apply add_le_add _ hc
      simpa [div_eq_mul_inv, ← inv_pow] using hm
    _ = 56 * ((q : ℝ) ^ 2)⁻¹ := by ring

theorem summable_log (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    Summable (fun q : ℕ => Real.log (OmFinal.gAll a q)) := by
  have hs : Summable (fun q : ℕ => 56 * ((q : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 56
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 4] with q hq
  rw [Real.norm_eq_abs]
  unfold OmFinal.gAll
  split_ifs with h
  · exact log_gfac_bound a ha0 ha3 q hq
  · simp only [Real.log_one, abs_zero]; positivity

theorem multipliable (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) :
    Multipliable (OmFinal.gAll a) :=
  Real.multipliable_of_summable_log (gAll_pos a ha0 ha3) (summable_log a ha0 ha3)

theorem G_pos (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a < 3) : 0 < OmFinal.G a := by
  rw [OmFinal.G, ← Real.rexp_tsum_eq_tprod (gAll_pos a ha0 ha3) (summable_log a ha0 ha3)]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)

theorem gConvPin : OmFinal.GConvPin :=
  ⟨multipliable, fun a ha0 ha3 => G_pos a ha0.le ha3⟩


end OmFinalGConv1626
