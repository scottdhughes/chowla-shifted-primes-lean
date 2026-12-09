import MuSqBound1060

namespace MuSqShift1060
open Finset MuSqFinite1060 MuSqBound1060
local notation "μ" => fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ)

lemma reindex_right (ν : ℤ) (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν),
      (μ n)^2 * μ ((n : ℤ) + ν).toNat) =
    ∑ m ∈ (Icc 1 ((N : ℤ) + ν).toNat).filter (fun m : ℕ => 0 < (m : ℤ) + (-ν)),
      μ m * (μ ((m : ℤ) + (-ν)).toNat)^2 := by
  classical
  apply sum_bij (fun (n : ℕ) _ => ((n : ℤ) + ν).toNat)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    omega
  · intro n hn m hm heq
    simp only [mem_filter, mem_Icc] at hn hm
    exact shift_inj ν hn.2 hm.2 heq
  · intro m hm
    refine ⟨((m : ℤ) - ν).toNat, ?_, ?_⟩
    · simp only [mem_filter, mem_Icc] at hm ⊢
      omega
    · simp only [mem_filter, mem_Icc] at hm
      omega
  · intro n hn
    have hp := (mem_filter.mp hn).2
    have he : (((((n : ℤ) + ν).toNat : ℕ) : ℤ) + (-ν)).toNat = n := by omega
    rw [he, mul_comm]

lemma scaled_bound {C x y : ℝ} (hC : 0 ≤ C) (hx : 4 ≤ x)
    (hxy : x/2 ≤ y) (hyx : y ≤ 2*x) : C*y/Real.log y ≤ 4*C*x/Real.log x := by
  have hx0 : 0 < x := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hLy : 0 < Real.log y := Real.log_pos (by linarith)
  have hs : x ≤ y^2 := by nlinarith
  have hl := Real.log_le_log hx0 hs
  rw [Real.log_pow] at hl
  norm_num at hl
  apply (div_le_div_iff₀ hLy hLx).mpr
  calc
    C*y*Real.log x ≤ C*(2*x)*Real.log x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyx hC) hLx.le
    _ ≤ C*(2*x)*(2*Real.log y) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

/-- This root uses exactly the two frozen helper statements, in this order. -/
theorem main (hclass : TwoPlan.MuSqClass) (hdiv : TwoPlan.MuSqDiv) : TwoPlan.MuSqShift := by
  intro hap ν
  obtain ⟨C1, X1, hC1, hX1, h1⟩ := one_sided hdiv (hclass hap) ν
  obtain ⟨C2, X2, hC2, hX2, h2⟩ := one_sided hdiv (hclass hap) (-ν)
  refine ⟨C1 + 4*C2, max X1 (max (2*X2) (max 4 (2*((ν.natAbs : ℝ)+1)))), ?_⟩
  intro x hx
  have hx1 : X1 ≤ x := (le_max_left _ _).trans hx
  have hxrest : max (2*X2) (max 4 (2*((ν.natAbs : ℝ)+1))) ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2*X2 ≤ x := (le_max_left _ _).trans hxrest
  have hxrest2 : max 4 (2*((ν.natAbs : ℝ)+1)) ≤ x := (le_max_right _ _).trans hxrest
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hxrest2
  have hxν : 2*((ν.natAbs : ℝ)+1) ≤ x := (le_max_right _ _).trans hxrest2
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  constructor
  · exact (h1 x hx1).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C1 ≤ C1+4*C2) hx0.le) hL.le)
  · let N := ⌊x⌋₊
    let M := ((N : ℤ) + ν).toNat
    have hfloor : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hfloor' : x < (N : ℝ)+1 := Nat.lt_floor_add_one x
    have hνlo : -(ν.natAbs : ℝ) ≤ (ν : ℝ) := by
      have h : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
      simp only [Int.natAbs_neg] at h
      have hh : -(ν.natAbs : ℤ) ≤ ν := by omega
      exact_mod_cast hh
    have hνhi : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have hz : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
      simpa only [Int.cast_natCast] using (Int.cast_le.mpr hz : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ))
    have hposR : (0 : ℝ) ≤ (N : ℝ) + (ν : ℝ) := by linarith
    have hposZ : (0 : ℤ) ≤ (N : ℤ) + ν := by exact_mod_cast hposR
    have hM : (M : ℝ) = (N : ℝ) + (ν : ℝ) := by
      dsimp [M]
      exact_mod_cast Int.toNat_of_nonneg hposZ
    have hMlo : x/2 ≤ (M : ℝ) := by rw [hM]; linarith
    have hMhi : (M : ℝ) ≤ 2*x := by rw [hM]; linarith
    have hMX : X2 ≤ (M : ℝ) := by linarith
    have hbound := h2 (M : ℝ) hMX
    rw [Nat.floor_natCast] at hbound
    rw [reindex_right]
    exact (hbound.trans (scaled_bound hC2 hx4 hMlo hMhi)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : 4*C2 ≤ C1+4*C2) hx0.le) hL.le)

end MuSqShift1060
