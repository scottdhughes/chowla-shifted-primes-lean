import Mathlib

namespace MuPrice1048

open Finset ArithmeticFunction

noncomputable def smooth (r : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ∈ Nat.factoredNumbers r.primeFactors then 1 else 0, by
    simp [Nat.mem_factoredNumbers]⟩

noncomputable def roughMu (r : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Coprime r then moebius n else 0, by simp⟩

theorem factored_mul_iff (s : Finset ℕ) (a b : ℕ) :
    a * b ∈ Nat.factoredNumbers s ↔
      a ∈ Nat.factoredNumbers s ∧ b ∈ Nat.factoredNumbers s := by
  exact ⟨fun h => ⟨Nat.mem_factoredNumbers_of_dvd h (dvd_mul_right a b),
    Nat.mem_factoredNumbers_of_dvd h (dvd_mul_left b a)⟩,
    fun h => Nat.mul_mem_factoredNumbers h.1 h.2⟩

theorem smooth_mult (r : ℕ) : (smooth r).IsMultiplicative := by
  constructor
  · simp [smooth, Nat.mem_factoredNumbers]
  · intro a b hab
    change (if a * b ∈ Nat.factoredNumbers r.primeFactors then (1 : ℤ) else 0) = _
    simp only [factored_mul_iff]
    by_cases ha : a ∈ Nat.factoredNumbers r.primeFactors <;>
      by_cases hb : b ∈ Nat.factoredNumbers r.primeFactors <;> simp [smooth, ha, hb]

theorem roughMu_mult (r : ℕ) : (roughMu r).IsMultiplicative := by
  constructor
  · simp [roughMu]
  · intro a b hab
    change (if (a * b).Coprime r then moebius (a * b) else 0) =
      (if a.Coprime r then moebius a else 0) * (if b.Coprime r then moebius b else 0)
    simp only [Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime hab]
    exact (ite_zero_mul_ite_zero _ _ _ _).symm

theorem smooth_prime_pow {r p k : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hk : k ≠ 0) :
    smooth r (p ^ k) = if p ∣ r then 1 else 0 := by
  simp [smooth, ArithmeticFunction.coe_mk,
    Nat.mem_factoredNumbers_iff_primeFactors_subset, Nat.primeFactors_pow p hk,
    hp.primeFactors, singleton_subset_iff, Nat.mem_primeFactors,
    hp.ne_zero, hr, hp, true_and, and_true]

theorem zeta_roughMu_eq_smooth {r : ℕ} (hr : r ≠ 0) :
    (zeta : ArithmeticFunction ℤ) * roughMu r = smooth r := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_zeta.natCast.mul (roughMu_mult r)) _ (smooth_mult r)).mpr
  intro p k hp
  by_cases hk : k = 0
  · subst k
    rw [pow_zero, ArithmeticFunction.mul_apply_one]
    simp [smooth, roughMu, Nat.mem_factoredNumbers, ArithmeticFunction.natCoe_apply]
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, smooth_prime_pow hr hp hk]
  by_cases hpr : p ∣ r
  · rw [ite_eq_left hpr]
    have hn : ¬ p.Coprime r := by simpa only [hp.coprime_iff_not_dvd, not_not] using hpr
    have hzero (j : ℕ) : roughMu r (p ^ (j + 1)) = 0 := by
      simp [roughMu, Nat.coprime_pow_left_iff (Nat.succ_pos j), hn]
    cases k with
    | zero => contradiction
    | succ k =>
      rw [sum_range_succ']
      simp_rw [hzero]
      simp [roughMu]
  · rw [ite_eq_right hpr]
    have hpc : p.Coprime r := hp.coprime_iff_not_dvd.mpr hpr
    calc
      _ = ∑ i ∈ range (k + 1), moebius (p ^ i) := by
        apply sum_congr rfl
        intro i hi
        simp [roughMu, hpc.pow_left i]
      _ = ((zeta : ArithmeticFunction ℤ) * moebius) (p ^ k) := by
        rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      _ = 0 := by
        rw [coe_zeta_mul_moebius]
        simp [ArithmeticFunction.one_apply, hp.ne_one, hk]

theorem smooth_convolution {r : ℕ} (hr : r ≠ 0) :
    moebius * smooth r = roughMu r := by
  rw [← zeta_roughMu_eq_smooth hr, ← mul_assoc, moebius_mul_coe_zeta, one_mul]

theorem smooth_divisor_identity {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    (if n.Coprime r then moebius n else 0) =
      ∑ d ∈ n.divisors,
        if d ∈ Nat.factoredNumbers r.primeFactors then moebius (n / d) else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (smooth_convolution hr).symm
  rw [mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => smooth r a * moebius b)] at h
  simpa [roughMu, smooth] using h

end MuPrice1048
