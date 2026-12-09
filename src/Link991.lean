import CofTIISum
/-! Bundle for n87 (from proof module unit LinkBandTail.lean): BandTail follows from TailSum (node n139, closed) (with BandShiu, ShiuTau3 as its own premises). -/
namespace Link991
open Finset CofTII
theorem bandTail_of (hTS : CofTII.TailSum) : CofTII.BandTail := by
  intro hBS hS c θ Cp K0 fa hc hθ hθ1 hfa Cflat hCf ν hν
  obtain ⟨C, x0, hB⟩ := hBS hS c θ 1 K0 fa hc hθ hθ1 le_rfl hfa Cflat hCf ν hν
  refine ⟨max C 0, max (max x0 (|(ν : ℝ)| + 2)) (Real.exp 1), le_max_right _ _, ?_⟩
  intro x hx X hXK ξ γ f g hBand hξ hγ hfg
  have hx' := hx
  rw [max_le_iff, max_le_iff] at hx'
  obtain ⟨⟨hx0, hxν⟩, hxe⟩ := hx'
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hH : 0 < Real.log x ^ Cp := Real.rpow_pos_of_pos hL _
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn := (Finset.mem_Ioc.1 hn).1
    have hnx : x < (n : ℝ) := by
      have := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have h4 : (n : ℝ) ≤ (fa : ℝ) * (n : ℝ) := by nlinarith
    have : (0 : ℝ) < (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by linarith
    exact_mod_cast this
  have h1 := hTS X ξ γ fa ν x (Real.log x ^ Cp) f g hH hξ hγ hpos hfg
  have hx34 : x ^ (3 / 4 : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (3 / 4 : ℝ) ≤ 1)
    simpa using this
  have h2 := hB x hx0 X hXK hBand x x le_rfl (by linarith) hx34 le_rfl
  rw [show x + x = 2 * x by ring] at h2
  calc _ ≤ _ := h1
    _ ≤ (C * x * Real.log x ^ (7 : ℝ)) / Real.log x ^ Cp := div_le_div_of_nonneg_right h2 hH.le
    _ = C * x * Real.log x ^ (7 - Cp) := by rw [Real.rpow_sub hL]; ring
    _ ≤ max C 0 * x * Real.log x ^ (7 - Cp) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith))
          (Real.rpow_nonneg hL.le _)
end Link991
