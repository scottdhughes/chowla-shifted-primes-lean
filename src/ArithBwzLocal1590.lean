import ArithCore1590

namespace OmegaSD1590

open Finset OmegaSD OmegaSDPlan

theorem aAF_multiplicative (w : ℝ) (z : ℂ) : (aAF w z).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨aAF_one w z, ?_⟩
  intro m n hm hn hc
  simp only [aAF_apply, Nat.odd_mul, hw_mul w hm hn hc,
    ArithmeticFunction.cardFactors_mul hm hn, pow_add, Complex.ofReal_mul]
  by_cases ho : Odd m <;> by_cases ho' : Odd n <;> simp [ho, ho'] <;> ring

theorem bAF_multiplicative (w : ℝ) (z : ℂ) : (bAF w z).IsMultiplicative :=
  (aAF_multiplicative w z).mul (dzAF_multiplicative (-z))

theorem bAF_two_pow (w : ℝ) (z : ℂ) (j : ℕ) :
    bAF w z (2 ^ j) = dz (-z) (2 ^ j) := by
  rw [bAF, convolution_prime_pow _ _ Nat.prime_two]
  simp only [aAF_two_pow, dzAF_apply]
  rw [sum_eq_single 0]
  · simp
  · intro i hi hi0
    simp [hi0]
  · simp

theorem bAF_odd_prime_pow (w : ℝ) (z : ℂ) {q : ℕ} (hq : q.Prime)
    (ho : 2 < q) (j : ℕ) :
    bAF w z (q ^ j) = ∑ i ∈ range (j + 1),
      (hw w (q ^ i) : ℂ) * z ^ i * dz (-z) (q ^ (j - i)) := by
  rw [bAF, convolution_prime_pow _ _ hq]
  simp only [aAF_odd_prime_pow w z hq ho, dzAF_apply]

theorem bAF_odd_prime_pow_explicit (w : ℝ) (z : ℂ) {q : ℕ} (hq : q.Prime)
    (ho : 2 < q) (j : ℕ) :
    bAF w z (q ^ j) = ∑ i ∈ range (j + 1),
      ((if i = 0 then 1 else 1 + eps w q : ℝ) : ℂ) * z ^ i * dzPP (-z) (j - i) := by
  rw [bAF_odd_prime_pow w z hq ho]
  simp only [hw_prime_pow w hq ho, dz_prime_pow _ hq]


theorem bwzLocal : BwzLocal := by
  simp only [BwzLocal, bwz_eq_bAF]
  refine ⟨fun w z => (bAF_multiplicative w z).1,
    fun w z m n h => (bAF_multiplicative w z).2 h, ?_, ?_⟩
  · intro w z j
    rw [bAF_two_pow, dz_prime_pow _ Nat.prime_two]
  · intro w z q j hq ho
    rw [bAF_odd_prime_pow_explicit w z hq ho]
    apply sum_congr rfl
    intro i hi
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [if_neg hi0, eps]
      by_cases hqw : (q : ℝ) ≤ w
      · simp only [if_pos hqw, Complex.ofReal_add, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast,
          Complex.ofReal_ofNat]
        have hn : (q : ℂ) - 2 ≠ 0 := by
          have : (q : ℂ) ≠ 2 := by exact_mod_cast (show q ≠ 2 by omega)
          exact sub_ne_zero.mpr this
        field_simp
        <;> ring
      · simp [hqw]


end OmegaSD1590
