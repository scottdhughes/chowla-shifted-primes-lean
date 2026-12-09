import SqTwistPlan

namespace Sol1392
open Finset

/-- A deliberately nonoptimal, explicit absorption constant. -/
theorem sqrt_log_absorb (A x : ℝ) (hA : 0 < A) (hx : 2 ≤ x) :
    Real.sqrt x * Real.log x ≤
      (2 * (A+1)) ^ (A+1) * x * Real.log x ^ (-A) := by
  let r := A + 1
  have hr : 0 < r := by dsimp [r]; linarith
  let δ := (2*r)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hδr : δ * r = 1/2 := by dsimp [δ]; field_simp
  have hp := Real.rpow_le_rpow hL.le (Real.log_le_rpow_div hx0 hδ) hr.le
  have he : (x ^ δ / δ) ^ r = (2*r) ^ r * Real.sqrt x := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx0, hδr, ← Real.sqrt_eq_rpow]
    simp only [δ, inv_inv]
    ring
  rw [he] at hp
  have hc : Real.log x ^ r * Real.log x ^ (-A) = Real.log x := by
    rw [← Real.rpow_add hL]
    have : r + -A = 1 := by dsimp [r]; ring
    rw [this, Real.rpow_one]
  calc
    Real.sqrt x * Real.log x = Real.sqrt x * (Real.log x ^ r * Real.log x ^ (-A)) := by rw [hc]
    _ ≤ Real.sqrt x * (((2*r) ^ r * Real.sqrt x) * Real.log x ^ (-A)) := by
      gcongr
    _ = (2*(A+1)) ^ (A+1) * (Real.sqrt x)^2 * Real.log x ^ (-A) := by
      dsimp [r]
      ring
    _ = (2*(A+1)) ^ (A+1) * x * Real.log x ^ (-A) := by rw [Real.sq_sqrt hx0]

/-- Enough for the tail estimate; no endpoint below 2 is involved. -/
theorem log_weighted_sum (x D : ℝ) (hx : 2 ≤ x) (hD : 1 ≤ D) (hDx : D ≤ x) :
    (∑ m ∈ Icc 1 ⌊D⌋₊, Real.log m / (m : ℝ)) ≤
      (1 + (Real.log 2)⁻¹) * (Real.log x)^2 := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 1 ≤ ⌊D⌋₊ := (Nat.one_le_floor_iff D).mpr hD
  have hNx : (⌊D⌋₊ : ℝ) ≤ x := (Nat.floor_le (by linarith)).trans hDx
  have hH : (∑ m ∈ Icc 1 ⌊D⌋₊, (m : ℝ)⁻¹) ≤ 1 + Real.log x := by
    calc
      _ = (harmonic ⌊D⌋₊ : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log (⌊D⌋₊ : ℝ) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log x := by
        gcongr
  have hsum : (∑ m ∈ Icc 1 ⌊D⌋₊, Real.log m / (m : ℝ)) ≤
      Real.log x * (1 + Real.log x) := by
    calc
      _ ≤ ∑ m ∈ Icc 1 ⌊D⌋₊, Real.log x * (m : ℝ)⁻¹ := by
        apply sum_le_sum
        intro m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
        have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ D)).mp (mem_Icc.mp hm).2 |>.trans hDx
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hmx) (by positivity)
      _ = Real.log x * ∑ m ∈ Icc 1 ⌊D⌋₊, (m : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ Real.log x * (1 + Real.log x) := mul_le_mul_of_nonneg_left hH hL.le
  have hL2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hi : 1 ≤ (Real.log 2)⁻¹ * Real.log x := by
    exact (one_le_div h2).mpr hL2 |>.trans_eq (by rw [div_eq_mul_inv]; ring)
  calc
    _ ≤ Real.log x * (1 + Real.log x) := hsum
    _ ≤ Real.log x * ((Real.log 2)⁻¹ * Real.log x + Real.log x) := by gcongr
    _ = (1 + (Real.log 2)⁻¹) * (Real.log x)^2 := by ring

end Sol1392
