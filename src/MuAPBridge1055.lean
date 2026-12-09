import TwoPlan
import Orthogonality1048
import Average1048

namespace MuAPBridge1055
open Finset

theorem ap_of_char : TwoPlan.MuAPOfChar := by
  classical
  intro h A hA
  obtain ⟨C, hC⟩ := h A hA
  refine ⟨max C 0, ?_⟩
  intro q c hq hc x hx
  letI : NeZero q := ⟨by omega⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hbound (χ : DirichletCharacter ℂ q) :
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        max C 0 * (q : ℝ)^2 * x * Real.log x ^ (-A) := by
    exact (hC q χ hq x hx).trans (by gcongr; exact le_max_left C 0)
  have hav := MuPrice1048.character_average_bound (c : ZMod q)
    (fun χ : DirichletCharacter ℂ q =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) _ hbound
  rw [← MuPrice1048.class_sum_eq_character_average hc] at hav
  have hid : (∑ n ∈ Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = c then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0) =
      Complex.ofReal (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n ≡ c [MOD q]),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ)) := by
    rw [sum_filter]
    push_cast
    apply sum_congr rfl
    intro n hn
    simp only [ZMod.natCast_eq_natCast_iff]
    split_ifs <;> rfl
  rw [hid, Complex.norm_real, Real.norm_eq_abs] at hav
  refine hav.trans ?_
  have hp : (q : ℝ)^2 ≤ (q : ℝ)^3 := by nlinarith [sq_nonneg ((q : ℝ)-1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (le_max_right C 0)) hx0) hlog

end MuAPBridge1055
