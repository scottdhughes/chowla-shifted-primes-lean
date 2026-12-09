import ArithCore1590

namespace OmegaSD1590

open Finset OmegaSD OmegaSDPlan

theorem dzPP_add (z u : ℂ) (j : ℕ) :
    dzPP (z + u) j = ∑ i ∈ range (j + 1), dzPP z i * dzPP u (j - i) := by
  have hv := Ring.add_choose_eq (R := ℂ) (r := -z) (s := -u) j (Commute.all _ _)
  rw [← neg_add, choose_neg_eq] at hv
  have hs : (∑ ij ∈ antidiagonal j,
      Ring.choose (-z) ij.1 * Ring.choose (-u) ij.2) =
      (-1 : ℂ)^j * ∑ ij ∈ antidiagonal j, dzPP z ij.1 * dzPP u ij.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro ij hij
    rw [choose_neg_eq, choose_neg_eq, ← mem_antidiagonal.mp hij, pow_add]
    ring
  rw [hs] at hv
  apply (mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0))) at hv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => dzPP z i * dzPP u k)] at hv
  exact hv

theorem dzAF_add (z u : ℂ) : dzAF (z + u) = dzAF z * dzAF u := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (dzAF_multiplicative _) _ ((dzAF_multiplicative _).mul (dzAF_multiplicative _))).mpr
  intro p j hp
  rw [convolution_prime_pow _ _ hp]
  simp only [dzAF_apply, dz_prime_pow _ hp]
  exact dzPP_add z u j

theorem dzAF_zero : dzAF 0 = 1 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (dzAF_multiplicative _) _ ArithmeticFunction.isMultiplicative_one).mpr
  intro p j hp
  rw [dzAF_apply, dz_prime_pow _ hp, dzPP, ascPochhammer_eval_zero,
    ArithmeticFunction.one_apply]
  cases j with
  | zero => simp
  | succ j =>
    simp [hp.ne_one]

theorem dzAF_inverse (z : ℂ) : dzAF z * dzAF (-z) = 1 := by
  rw [← dzAF_add, add_neg_cancel, dzAF_zero]


theorem dzInv : DzInv := by
  intro z n
  change (dzAF z * dzAF (-z)) n = _
  rw [dzAF_inverse, ArithmeticFunction.one_apply]


end OmegaSD1590
