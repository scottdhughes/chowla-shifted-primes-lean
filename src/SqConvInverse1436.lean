import SqConvBasic1436

noncomputable section
open Finset ArithmeticFunction
namespace SqConv1436

theorem prime_conv (a b : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (a * b) (p ^ k) = ∑ i ∈ range (k + 1), a (p ^ i) * b (p ^ (k - i)) := by
  rw [conv_apply, Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by have := mem_range.mp hi; omega : i ≤ k) hp.pos]

theorem inverse_mul_base {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    inverse ψ * base ψ = 1 := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((inverse_mult ψ).mul (base_mult ψ)) _ isMultiplicative_one).mpr
  intro p k hp
  by_cases hk : k = 0
  · simp [hk, inverse, fromLocal_one, OwnerSqPins.multPin.1]
  have hp1 : p ^ k ≠ 1 := by exact (Nat.one_lt_pow hk hp.one_lt).ne'
  rw [one_apply_ne hp1, prime_conv _ _ hp k]
  simp_rw [inverse_pow ψ hp]
  by_cases he : ell p ≤ k
  · have h0 : 0 ∈ range (k + 1) := by simp
    have hel : ell p ∈ range (k + 1) := by simpa using Nat.lt_succ_of_le he
    rw [sum_eq_add_of_mem 0 (ell p) h0 hel (by have := ell_pos p; omega)]
    · simp only [invLocal, ite_true, pow_zero, Nat.sub_zero, one_mul]
      have he0 : ell p ≠ 0 := (ell_pos p).ne'
      simp only [he0, ite_false, ite_true]
      rw [base_pow ψ hp, base_pow ψ hp]
      have hd : ell p ∣ k - ell p ↔ ell p ∣ k := Nat.dvd_sub_iff_left he (dvd_refl _)
      by_cases hd' : ell p ∣ k
      · simp only [hd', hd.mpr hd', ite_true]
        rw [neg_mul, ← pow_add, Nat.add_sub_of_le he]
        ring
      · simp [hd', hd]
    · intro i hi hne
      simp [invLocal, hne.1, hne.2]
  · rw [sum_eq_single 0]
    · simp only [invLocal, ite_true, pow_zero, Nat.sub_zero, one_mul]
      rw [base_pow ψ hp]
      have hnd : ¬ ell p ∣ k := fun hd => he (Nat.le_of_dvd (by omega) hd)
      simp [hnd]
    · intro i hi hi0
      have hie : i ≠ ell p := by have := mem_range.mp hi; omega
      simp [invLocal, hi0, hie]
    · simp

theorem base_mul_inverse {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    base ψ * inverse ψ = 1 := by rw [mul_comm, inverse_mul_base]

theorem solve_convolution {r : ℕ} (ψ : DirichletCharacter ℂ r) (g : ℕ → ℂ) :
    ∀ n : ℕ, 1 ≤ n →
      g n = ∑ d ∈ n.divisors, (af g * inverse ψ) d * ((Sq.b (n / d) : ℂ) * ψ (n / d)) := by
  intro n hn
  have heq : (af g * inverse ψ) * base ψ = af g := by
    rw [mul_assoc, inverse_mul_base, mul_one]
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n) heq
  rw [conv_apply, af_apply (by omega)] at h
  rw [← h]
  apply sum_congr rfl
  intro d hd
  rw [base_apply ψ (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega)
    (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)))]

end SqConv1436
