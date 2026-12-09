import SieveInstance1018
import SieveAnalytic1018

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open Finset ArithmeticFunction
namespace SieveProbe1018

theorem density_value (k n : ℕ) (hn : n ≠ 0) :
    localDensity k n = (k : ℝ) ^ ω n / (n : ℝ) := by
  simp only [localDensity, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.prodPrimeFactors_apply hn,
    Finset.prod_const, ArithmeticFunction.cardDistinctFactors_apply]
  rfl

theorem harm_value (n : ℕ) : localDensity 1 n = (n : ℝ)⁻¹ := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [density_value 1 n hn]; simp

theorem harm_pow_nonneg (k n : ℕ) : 0 ≤ ((localDensity 1) ^ k) n := by
  induction k generalizing n with
  | zero => simp [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (ih x.1) (by rw [harm_value]; positivity)

theorem harm_pow_prime (k p : ℕ) (hp : p.Prime) :
    ((localDensity 1) ^ k) p = (k : ℝ) / p := by
  induction k with
  | zero => simp [ArithmeticFunction.one_apply, hp.ne_one]
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => ((localDensity 1) ^ k) x * localDensity 1 y)]
    rw [hp.divisors]
    simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({p} : Finset ℕ) by simp [hp.ne_one.symm]), Finset.sum_singleton,
      Nat.div_one, Nat.div_self hp.pos]
    rw [(localDensity_mult 1).pow.map_one, harm_value, harm_value, ih]
    push_cast
    ring

theorem harm_pow_squarefree (k n : ℕ) (hn : Squarefree n) :
    ((localDensity 1) ^ k) n = localDensity k n := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn,
    (localDensity_mult 1).pow.map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn,
    (localDensity_mult k).map_prod_of_prime _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  apply Finset.prod_congr rfl
  intro p hp
  rw [harm_pow_prime k p (Nat.prime_of_mem_primeFactors hp),
    localDensity_prime k p (Nat.prime_of_mem_primeFactors hp)]

theorem sum_harm_pow_le (k N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, ((localDensity 1) ^ k) n) ≤
      (∑ n ∈ Finset.Ioc 0 N, localDensity 1 n) ^ k := by
  induction k with
  | zero => simp [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter, pow_succ]
    calc
      _ ≤ ∑ x ∈ Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N,
          ((localDensity 1) ^ k) x.1 * localDensity 1 x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hn
        exact mul_nonneg (harm_pow_nonneg k x.1) (by rw [harm_value]; positivity)
      _ = (∑ n ∈ Finset.Ioc 0 N, ((localDensity 1) ^ k) n) *
          (∑ n ∈ Finset.Ioc 0 N, localDensity 1 n) := by rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih
        (Finset.sum_nonneg (fun n _ => by rw [harm_value]; positivity))

theorem sum_harm_le (D : ℝ) (hD : 1 ≤ D) :
    (∑ n ∈ Finset.Ioc 0 ⌊D⌋₊, localDensity 1 n) ≤ 1 + Real.log D := by
  have h := harmonic_floor_le_one_add_log D hD
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have hi : Finset.Icc 1 ⌊D⌋₊ = Finset.Ioc 0 ⌊D⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hi] at h
  simpa only [harm_value] using h

theorem omega_remainder_bound (P k : ℕ) (hP : Squarefree P) (D : ℝ) (hD : 1 ≤ D) :
    (∑ d ∈ P.divisors, if (d : ℝ) ≤ D then (k : ℝ) ^ ω d else 0) ≤
      D * (1 + Real.log D) ^ k := by
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hweight : (∑ d ∈ P.divisors, if (d : ℝ) ≤ D then (k : ℝ) ^ ω d / d else 0) ≤
      (1 + Real.log D) ^ k := by
    calc
      _ = ∑ d ∈ (P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D)), ((localDensity 1) ^ k) d := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d hd
        rw [harm_pow_squarefree k d (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
          density_value k d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
      _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊D⌋₊, ((localDensity 1) ^ k) n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hd, hdx⟩
          exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_floor_iff hD0).mpr hdx⟩
        · exact fun n _ _ => harm_pow_nonneg k n
      _ ≤ _ := (sum_harm_pow_le k ⌊D⌋₊).trans (by
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => by rw [harm_value]; positivity)) (sum_harm_le D hD) k)
  calc
    _ ≤ D * (∑ d ∈ P.divisors, if (d : ℝ) ≤ D then (k : ℝ) ^ ω d / d else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hdx
      · have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have ht : (k : ℝ) ^ ω d = (d : ℝ) * ((k : ℝ) ^ ω d / d) := by
          field_simp
        rw [ht] at ⊢
        calc
          _ = (d : ℝ) * ((k : ℝ) ^ ω d / d) := by rw [← ht]
          _ ≤ D * ((k : ℝ) ^ ω d / d) := mul_le_mul_of_nonneg_right hdx (by positivity)
          _ = _ := by rw [← ht]
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight hD0

end SieveProbe1018
