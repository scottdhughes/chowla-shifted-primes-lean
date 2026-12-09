import ParDefs

/-! Local root for `Par.MainLWW`: assumes no frozen statement (imports only ParDefs). -/

namespace Root1174

open Finset

theorem mainLWW : Par.MainLWW := by
  intro h hh ν hν ε hε
  obtain ⟨C, x0, hC⟩ := hh (1 / 4 : ℝ) ν (by norm_num) hν
  -- for large x, max C 0 * L^{-1/4} ≤ ε
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  refine ⟨max (max x0 3) (Real.exp ((K / ε) ^ (4 : ℕ) + 1)), fun x hx => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp ((K / ε) ^ (4 : ℕ) + 1) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hL1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hLpos : 0 < Real.log x := by linarith
  have hLge : (K / ε) ^ (4 : ℕ) + 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxe
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  have hmain := hC x hx0
  have hexp : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4 : ℝ) := by norm_num
  rw [hexp] at hmain
  -- L^{-1/4} * K ≤ ε
  have hrpow_pos : 0 < Real.log x ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have key : K * Real.log x ^ (-(1 / 4 : ℝ)) ≤ ε := by
    rcases eq_or_lt_of_le hK0 with hK' | hK'
    · rw [← hK']; simp; exact hε.le
    · -- L ≥ (K/ε)^4 so L^{1/4} ≥ K/ε
      have hq : 0 < K / ε := div_pos hK' hε
      have h4 : (K / ε) ^ (4 : ℕ) ≤ Real.log x := by linarith
      have hroot : K / ε ≤ Real.log x ^ (1 / 4 : ℝ) := by
        have : ((K / ε) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = K / ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
        rw [← this]
        exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      have hneg : Real.log x ^ (-(1 / 4 : ℝ)) = (Real.log x ^ (1 / 4 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hLpos.le]
      rw [hneg]
      have hpos4 : 0 < Real.log x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
      rw [mul_inv_le_iff₀ hpos4]
      calc K = (K / ε) * ε := by field_simp
        _ ≤ Real.log x ^ (1 / 4 : ℝ) * ε := by gcongr
        _ = ε * Real.log x ^ (1 / 4 : ℝ) := by ring
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖
      ≤ C * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ^ (-(1 / 4 : ℝ)) := hmain
    _ ≤ K * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ^ (-(1 / 4 : ℝ)) := by
        gcongr; exact le_max_left _ _
    _ = (K * Real.log x ^ (-(1 / 4 : ℝ))) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by ring
    _ ≤ ε * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by gcongr

end Root1174
