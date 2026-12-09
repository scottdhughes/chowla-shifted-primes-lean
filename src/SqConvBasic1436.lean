import SqModelPlan
import OwnerSqPins

noncomputable section
open Finset ArithmeticFunction
namespace SqConv1436

def af (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

@[simp] theorem af_apply {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) : af f n = f n := by
  simp [af, hn]

theorem conv_apply (f g : ArithmeticFunction ℂ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)

def fromLocal (a : ℕ → ℕ → ℂ) : ArithmeticFunction ℂ :=
  af (fun n => ∏ p ∈ n.primeFactors, a p (n.factorization p))

@[simp] theorem fromLocal_one (a : ℕ → ℕ → ℂ) : fromLocal a 1 = 1 := by
  simp [fromLocal]

theorem fromLocal_mult (a : ℕ → ℕ → ℂ) : (fromLocal a).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨fromLocal_one a, ?_⟩
  intro m n hm hn hmn
  simp only [fromLocal, af_apply hm, af_apply hn, af_apply (mul_ne_zero hm hn)]
  rw [hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_left hmn (by simpa using hp)]
  · apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_right hmn (by simpa using hp)]

theorem fromLocal_pow (a : ℕ → ℕ → ℂ) (ha : ∀ p, a p 0 = 1)
    {p k : ℕ} (hp : p.Prime) : fromLocal a (p ^ k) = a p k := by
  by_cases hk : k = 0
  · simp [hk, ha]
  simp [fromLocal, hp.ne_zero, Nat.primeFactors_prime_pow hk hp,
    hp.factorization_pow, hk]

def base {r : ℕ} (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  af (fun n => (Sq.b n : ℂ) * ψ n)

@[simp] theorem base_apply {r : ℕ} (ψ : DirichletCharacter ℂ r) {n : ℕ} (hn : n ≠ 0) :
    base ψ n = (Sq.b n : ℂ) * ψ n := af_apply hn

@[simp] theorem base_one {r : ℕ} (ψ : DirichletCharacter ℂ r) : base ψ 1 = 1 := by
  simp [base, OwnerSqPins.multPin.1]

theorem base_mult {r : ℕ} (ψ : DirichletCharacter ℂ r) : (base ψ).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨base_one ψ, ?_⟩
  intro m n hm hn hmn
  simp only [base_apply ψ hm, base_apply ψ hn, base_apply ψ (mul_ne_zero hm hn)]
  rw [OwnerSqPins.multPin.2.1 m n hmn, Nat.cast_mul, map_mul, Complex.ofReal_mul]
  ring

theorem norm_base_le {r : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r) (n : ℕ) :
    ‖base ψ n‖ ≤ 1 := by
  haveI : NeZero r := ⟨by omega⟩
  by_cases hn : n = 0
  · simp [hn]
  rw [base_apply ψ hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (OwnerSqPins.b_nonneg n)]
  exact mul_le_one₀ (OwnerSqPins.lePin n) (norm_nonneg _) (ψ.norm_le_one _)

def ell (p : ℕ) : ℕ := if p % 4 = 3 then 2 else 1

theorem ell_pos (p : ℕ) : 0 < ell p := by unfold ell; split <;> omega

theorem b_pow (p k : ℕ) (hp : p.Prime) :
    Sq.b (p ^ k) = if ell p ∣ k then 1 else 0 := by
  classical
  by_cases h3 : p % 4 = 3
  · simp only [ell, h3, ite_true]
    rw [OwnerSqPins.powPin.2.2 p k hp h3]
    simp [even_iff_two_dvd]
  · simp only [ell, h3, ite_false, one_dvd, ite_true]
    exact OwnerSqPins.b_of ((OwnerSqPins.isTwoSq_prime_pow p k hp).2 (by simp [h3]))

theorem base_pow {r : ℕ} (ψ : DirichletCharacter ℂ r) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    base ψ (p ^ k) = if ell p ∣ k then ψ p ^ k else 0 := by
  rw [base_apply ψ (pow_ne_zero _ hp.ne_zero), b_pow p k hp]
  push_cast
  split <;> simp_all

def invLocal {r : ℕ} (ψ : DirichletCharacter ℂ r) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else if k = ell p then -(ψ p ^ k) else 0

def inverse {r : ℕ} (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  fromLocal (invLocal ψ)

theorem inverse_mult {r : ℕ} (ψ : DirichletCharacter ℂ r) : (inverse ψ).IsMultiplicative :=
  fromLocal_mult _

theorem inverse_pow {r : ℕ} (ψ : DirichletCharacter ℂ r) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    inverse ψ (p ^ k) = invLocal ψ p k :=
  fromLocal_pow _ (by intro p; simp [invLocal]) hp

theorem norm_inverse_le {r : ℕ} (ψ : DirichletCharacter ℂ r) (hr : 1 ≤ r) (n : ℕ) :
    ‖inverse ψ n‖ ≤ 1 := by
  haveI : NeZero r := ⟨by omega⟩
  by_cases hn : n = 0
  · simp [hn]
  simp only [inverse, fromLocal, af_apply hn, norm_prod]
  apply prod_le_one₀
  · intro p hp; positivity
  · intro p hp
    unfold invLocal
    split_ifs <;> simp only [norm_one, norm_neg, norm_pow, norm_zero]
    · rfl
    · exact pow_le_one₀ (norm_nonneg _) (ψ.norm_le_one _)
    · exact zero_le_one

end SqConv1436
