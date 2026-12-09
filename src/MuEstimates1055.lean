import MuSmooth1055
import SmoothEnvelope1048

namespace MuEstimates1055
open Finset

theorem norm_mu (n : ℕ) : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_intCast, Int.cast_abs, Int.cast_one] using
    (show (|ArithmeticFunction.moebius n| : ℝ) ≤ (1 : ℝ) by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))

theorem trivial_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ x := by
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      exact (mul_le_mul (χ.norm_le_one n) (norm_mu n) (norm_nonneg _) zero_le_one).trans (by norm_num)
    _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ x := Nat.floor_le hx

theorem smooth_reciprocal {q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ∈ Nat.factoredNumbers q.primeFactors) :
    ∑ d ∈ s, (d : ℝ)⁻¹ ≤ (q : ℝ) := by
  classical
  rw [← sum_subtype_of_mem (fun d : ℕ => (d : ℝ)⁻¹) hs]
  exact MuSmooth1055.finite_smooth_reciprocal_le hq _

theorem smooth_tail {q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ∈ Nat.factoredNumbers q.primeFactors)
    {Y : ℝ} (hY : 0 < Y) (hd : ∀ d ∈ s, Y ≤ (d : ℝ)) :
    ∑ d ∈ s, (d : ℝ)⁻¹ ≤ (Real.sqrt Y)⁻¹ * (q : ℝ)^2 := by
  classical
  rw [← sum_subtype_of_mem (fun d : ℕ => (d : ℝ)⁻¹) hs]
  apply MuPrice1048.finite_smooth_tail_bound hq _ hY
  intro d hds
  exact hd d (by simpa using hds)

end MuEstimates1055
