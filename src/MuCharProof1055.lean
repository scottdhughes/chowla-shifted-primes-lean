import MuCharLarge1055

namespace MuCharProof1055
open Finset Filter

theorem main : TwoPlan.MuChar := by
  intro hm hs A hA
  obtain ⟨K, hK, hb⟩ := MuPrice1048.primitive_uniform_bound hs hm A hA
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (MuPrice1048.eventual_log_power_le_quarter_power A)
  let X : ℝ := max 4 X₀
  have hX4 : 4 ≤ X := le_max_left _ _
  have hX0 : 0 < X := by linarith
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hCX : 0 ≤ Real.log X ^ A := Real.rpow_nonneg hLX.le _
  have hsmall : 0 ≤ K * (2 : ℝ)^A + 1 := by positivity
  refine ⟨K * (2 : ℝ)^A + 1 + Real.log X ^ A, ?_⟩
  intro q χ hq x hx
  have hq0 : 0 < q := by omega
  letI : NeZero q := ⟨by omega⟩
  have hx0 : 0 ≤ x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hln : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlx.le _
  by_cases hxX : X ≤ x
  · have hx4 : 4 ≤ x := hX4.trans hxX
    have hX₀x : X₀ ≤ x := (le_max_right _ _).trans hxX
    have hquarter : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]
      norm_num
    have habs : Real.log x ^ A ≤ Real.sqrt (Real.sqrt x) := by
      rw [hquarter]
      exact hX₀ x hX₀x
    have hbase := MuCharLarge1055.large_bound χ A K hA hK
      (hb χ.conductor χ.primitiveCharacter (Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero)
        χ.primitiveCharacter_isPrimitive) hx4 habs
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hCX) (sq_nonneg (q : ℝ))) hx0) hln)
  · have hxXle : x ≤ X := le_of_lt (lt_of_not_ge hxX)
    have hp : Real.log x ^ A ≤ Real.log X ^ A :=
      Real.rpow_le_rpow hlx.le (Real.log_le_log (by linarith) hxXle) hA.le
    have hid : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hlx]
      simp
    have hone : 1 ≤ Real.log X ^ A * Real.log x ^ (-A) := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_right hp hln
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq2 : (1 : ℝ) ≤ (q : ℝ)^2 := by nlinarith
    calc
      _ ≤ x := MuEstimates1055.trivial_sum χ hx0
      _ = 1 * 1 * x := by ring
      _ ≤ (Real.log X ^ A * Real.log x ^ (-A)) * (q : ℝ)^2 * x := by gcongr
      _ = Real.log X ^ A * (q : ℝ)^2 * x * Real.log x ^ (-A) := by ring
      _ ≤ _ := by gcongr; linarith

end MuCharProof1055
