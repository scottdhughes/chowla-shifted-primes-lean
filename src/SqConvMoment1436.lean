import SqConvBasic1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436

def weight (f : ArithmeticFunction ℂ) (t : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖f n‖ * (n : ℝ) ^ t, by simp⟩

theorem weight_apply (f : ArithmeticFunction ℂ) (t : ℝ) (n : ℕ) :
    weight f t n = ‖f n‖ * (n : ℝ) ^ t := rfl

theorem weight_nonneg (f : ArithmeticFunction ℂ) (t : ℝ) (n : ℕ) :
    0 ≤ weight f t n := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weight_mult {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (t : ℝ) :
    (weight f t).IsMultiplicative := by
  refine ⟨by simp [weight_apply, hf.1], ?_⟩
  intro m n hmn
  simp only [weight_apply, hf.2 hmn, norm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem weight_conv_le (f g : ArithmeticFunction ℂ) (t : ℝ) (n : ℕ) :
    weight (f * g) t n ≤ (weight f t * weight g t) n := by
  rw [weight_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  calc
    ‖∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2‖ * (n : ℝ) ^ t
      ≤ (∑ x ∈ n.divisorsAntidiagonal, ‖f x.1 * g x.2‖) * (n : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [weight_apply, weight_apply, norm_mul, ← hprod, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring

theorem truncated_conv_le (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (f * g) n ≤ (∑ n ∈ Icc 1 N, f n) * (∑ n ∈ Icc 1 N, g n) := by
  simp_rw [ArithmeticFunction.mul_apply]
  rw [sum_sigma', sum_mul_sum, ← sum_product']
  apply sum_le_sum_of_injOn (fun z : (n : ℕ) × (ℕ × ℕ) => z.2)
  · intro a ha b hb hab
    obtain ⟨haN, haD⟩ := mem_sigma.mp ha
    obtain ⟨hbN, hbD⟩ := mem_sigma.mp hb
    have hna := (Nat.mem_divisorsAntidiagonal.mp haD).1
    have hnb := (Nat.mem_divisorsAntidiagonal.mp hbD).1
    change a.2 = b.2 at hab
    have hn : a.1 = b.1 := by rw [← hna, ← hnb, hab]
    exact Sigma.ext hn (heq_of_eq hab)
  · intro ab hab
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hab
    obtain ⟨hzN, hzD⟩ := mem_sigma.mp hz
    obtain ⟨hz1, hz2⟩ := mem_Icc.mp hzN
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hzD
    have hx : 0 < z.2.1 := by
      by_contra h; have : z.2.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hy : 0 < z.2.2 := by
      by_contra h; have : z.2.2 = 0 := by omega
      simp [this] at hprod
      omega
    apply mem_product.mpr
    constructor
    · exact mem_Icc.mpr ⟨hx, (Nat.le_mul_of_pos_right _ hy).trans (hprod.le.trans hz2)⟩
    · exact mem_Icc.mpr ⟨hy, (Nat.le_mul_of_pos_left _ hx).trans (hprod.le.trans hz2)⟩
  · intro i hi
    rfl
  · intro ab hab hnot
    exact mul_nonneg (hf _) (hg _)

theorem moment_conv_le (f g : ArithmeticFunction ℂ) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, weight (f * g) t n ≤
      (∑ n ∈ Icc 1 N, weight f t n) * (∑ n ∈ Icc 1 N, weight g t n) :=
  (sum_le_sum (fun n _ => weight_conv_le f g t n)).trans
    (truncated_conv_le _ _ (weight_nonneg f t) (weight_nonneg g t) N)

theorem truncated_le_divisors_factorial (f : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) N.factorial := by
  rw [coe_mul_zeta_apply]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,
      Nat.factorial_ne_zero _⟩
  · intro n hn hnot
    exact hf _

end SqConv1436
