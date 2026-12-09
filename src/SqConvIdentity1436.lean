import SqConvOutside1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def coefficient {r : ℕ} (M : ℕ) (BB : Finset ℕ) (D : ℕ)
    (ψ : DirichletCharacter ℂ r) (u : ℕ → ℂ) (w : ℝ) : ArithmeticFunction ℂ :=
  smoothCoeff (fun p => p ∈ BB) ψ u *
    cut (fun p => p ∉ BB) (sparse (alpha M D ψ w))

theorem coefficient_mul {r : ℕ} (M : ℕ) (BB : Finset ℕ) (D : ℕ)
    (ψ : DirichletCharacter ℂ r) (u : ℕ → ℂ) (w : ℝ) (hM : 2 ∣ M) :
    coefficient M BB D ψ u w * base ψ =
      smoothInput (fun p => p ∈ BB) ψ u * cut (fun p => p ∉ BB) (outside M D ψ w) := by
  unfold coefficient
  calc
    _ = (smoothCoeff (fun p => p ∈ BB) ψ u * cut (fun p => p ∈ BB) (base ψ)) *
        (cut (fun p => p ∉ BB) (sparse (alpha M D ψ w)) * cut (fun p => p ∉ BB) (base ψ)) := by
      conv_lhs => rw [← cut_complement_mul (fun p => p ∈ BB) (base_mult ψ)]
      ring
    _ = _ := by rw [smoothCoeff_mul, ← cut_mul, sparse_mul_base M D ψ w hM]

theorem multiplier_product (M r : ℕ) (BB : Finset ℕ) (w : ℝ) (n : ℕ) :
    (∏ p ∈ (part (fun p => p ∉ BB) n).primeFactors, multiplier M r w p) =
      ((∏ p ∈ n.primeFactors.filter
        (fun p => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ M * r),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ) : ℂ) := by
  rw [part_primeFactors]
  simp only [multiplier, ← prod_filter]
  rw [filter_filter]
  push_cast
  apply prod_congr
  · ext p
    simp only [mem_filter, active]
  · intro p hp
    push_cast
    rfl

theorem coefficient_identity {r : ℕ} (M : ℕ) (BB : Finset ℕ) (D : ℕ)
    (ψ : DirichletCharacter ℂ r) (u : ℕ → ℂ) (w : ℝ) (hM : 2 ∣ M)
    {n : ℕ} (hn : 1 ≤ n) :
    (if ∀ p ∈ n.primeFactors, p ∉ BB → ¬ p ∣ D then
      (Sq.b n : ℂ) * ψ n *
        u (∏ p ∈ n.primeFactors.filter (fun p => p ∈ BB), p ^ n.factorization p) *
        (((∏ p ∈ n.primeFactors.filter
          (fun p => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ M * r),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) : ℝ)) : ℂ)
    else 0) =
      ∑ d ∈ n.divisors, coefficient M BB D ψ u w d * ((Sq.b (n / d) : ℂ) * ψ (n / d)) := by
  have hn0 : n ≠ 0 := by omega
  have hb := (part_pos (fun p => p ∈ BB) n).ne'
  have ho := (part_pos (fun p => p ∉ BB) n).ne'
  have hbmul : base ψ n = base ψ (part (fun p => p ∈ BB) n) *
      base ψ (part (fun p => p ∉ BB) n) := by
    conv_lhs => rw [← part_mul (fun p => p ∈ BB) hn0]
    exact (base_mult ψ).2 (part_coprime _ _)
  have hval := congrArg (fun f : ArithmeticFunction ℂ => f n) (coefficient_mul M BB D ψ u w hM)
  rw [smoothInput, split_convolution _ _ _ hn0, af_apply hb, outside_apply M D ψ w ho,
    multiplier_product M r BB w n] at hval
  have hcond : (∀ p ∈ (part (fun p => p ∉ BB) n).primeFactors, ¬ p ∣ D) ↔
      (∀ p ∈ n.primeFactors, p ∉ BB → ¬ p ∣ D) := by
    simp only [part_primeFactors, mem_filter, and_imp]
  simp only [hcond] at hval
  have hsum : (coefficient M BB D ψ u w * base ψ) n =
      ∑ d ∈ n.divisors, coefficient M BB D ψ u w d * ((Sq.b (n / d) : ℂ) * ψ (n / d)) := by
    rw [conv_apply]
    apply sum_congr rfl
    intro d hd
    rw [base_apply ψ (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)).ne']
  rw [← hsum, hval]
  split_ifs with hD
  ·
    rw [← base_apply ψ hn0]
    rw [hbmul]
    simp only [part]
    ac_nf
    congr! 6
  · simp only [mul_zero]

end SqConv1436
