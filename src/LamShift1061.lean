import SignFinite1061

namespace LamShift1061
open Finset SignFinite1061
local notation "λ₀" => fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℝ)

theorem main : TwoPlan.LamShift := by
  rintro ⟨K, hK⟩
  let C := max K 0
  have hC : 0 ≤ C := le_max_right _ _
  have hKC : K ≤ C := le_max_left _ _
  have hone (ν : ℤ) (x : ℝ) (hx : 2 ≤ x) :
      |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => 0 < (n : ℤ) + ν), λ₀ n| ≤
        (C + ν.natAbs)*x/Real.log x := by
    have hL : 0 < Real.log x := Real.log_pos (by linarith)
    have hmain : |∑ n ∈ Icc 1 ⌊x⌋₊, λ₀ n| ≤ C*x/Real.log x :=
      (hK x hx).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKC (by linarith)) hL.le)
    have hboundary : (ν.natAbs : ℝ) ≤ ν.natAbs * (x/Real.log x) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_scale hx) (Nat.cast_nonneg (α := ℝ) ν.natAbs)
    calc
      _ ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, λ₀ n| + ν.natAbs := filtered_bound _ lam_abs ν _
      _ ≤ C*x/Real.log x + ν.natAbs*(x/Real.log x) := add_le_add hmain hboundary
      _ = _ := by ring
  intro ν
  refine ⟨4*C+ν.natAbs, max 4 (2*((ν.natAbs : ℝ)+1)), ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  have hxν : 2*((ν.natAbs : ℝ)+1) ≤ x := (le_max_right _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  constructor
  · exact (hone ν x hx2).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C+ν.natAbs ≤ 4*C+ν.natAbs)
        (by linarith)) hL.le)
  · obtain ⟨hlo, hhi⟩ := shifted_endpoint ν hxν
    have hM2 : 2 ≤ (((⌊x⌋₊ : ℤ)+ν).toNat : ℝ) := by linarith
    let M := ((⌊x⌋₊ : ℤ)+ν).toNat
    have hML : 0 < Real.log (M : ℝ) := Real.log_pos (by change 1 < (((⌊x⌋₊ : ℤ)+ν).toNat : ℝ); linarith)
    have hb := hK (M : ℝ) hM2
    rw [Nat.floor_natCast] at hb
    have hmain : |∑ n ∈ Icc 1 M, λ₀ n| ≤ C*(M : ℝ)/Real.log (M : ℝ) :=
      hb.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKC (Nat.cast_nonneg M)) hML.le)
    have hboundary : (ν.natAbs : ℝ) ≤ ν.natAbs*(x/Real.log x) := by
      simpa using mul_le_mul_of_nonneg_left (one_le_scale hx2) (Nat.cast_nonneg (α := ℝ) ν.natAbs)
    rw [shifted_sum (fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℝ)) ν ⌊x⌋₊]
    calc
      _ ≤ |∑ n ∈ Icc 1 M, λ₀ n| + ν.natAbs := by
        simpa only [Int.natAbs_neg] using filtered_bound _ lam_abs (-ν) M
      _ ≤ C*(M : ℝ)/Real.log (M : ℝ)+ν.natAbs := add_le_add hmain le_rfl
      _ ≤ 4*C*x/Real.log x+ν.natAbs*(x/Real.log x) :=
        add_le_add (scaled_bound hC hx4 hlo hhi) hboundary
      _ = _ := by ring

end LamShift1061
