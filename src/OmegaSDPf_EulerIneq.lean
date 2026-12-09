import Mathlib
import OmegaSDDefs
import OmegaSDPlan

/-!
# Proof of `OmegaSDPlan.EulerIneq` (node n46)

Route: truncate `f` to the integers all of whose prime exponents are `≤ n`; the truncation is
again multiplicative on coprime arguments with value `1` at `1`, its prime-power series are
finite, so Mathlib's `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum`
applies with `s = Icc 1 n`. Every `m ∈ Icc 1 n` is `s`-factored and has all exponents `< m ≤ n`,
and all terms are `≥ 0`, so the finite sum is at most the value of the series.
-/

namespace OmegaSDPf_EulerIneq

open Finset

open Classical in
/-- `f` truncated to the integers `m` with `m.factorization p ≤ n` for every `p`. -/
noncomputable def trunc (f : ℕ → ℝ) (n m : ℕ) : ℝ :=
  if ∀ p, m.factorization p ≤ n then f m else 0

theorem cond_mul {m k n : ℕ} (h : Nat.Coprime m k) :
    (∀ p, (m * k).factorization p ≤ n) ↔
      (∀ p, m.factorization p ≤ n) ∧ (∀ p, k.factorization p ≤ n) := by
  simp only [Nat.factorization_mul_apply_of_coprime h]
  constructor
  · intro H
    exact ⟨fun p => le_trans (Nat.le_add_right _ _) (H p),
      fun p => le_trans (Nat.le_add_left _ _) (H p)⟩
  · rintro ⟨H1, H2⟩ p
    rcases Nat.eq_zero_or_pos (m.factorization p) with h0 | h0
    · rw [h0, zero_add]
      exact H2 p
    · have hpm : p ∣ m := Nat.dvd_of_factorization_pos h0.ne'
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr h0.ne')
      have hk : k.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpk
        have h1 : p ∣ 1 := by
          have hg := Nat.dvd_gcd hpm hpk
          rwa [Nat.Coprime.gcd_eq_one h] at hg
        exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
      rw [hk, add_zero]
      exact H1 p

theorem trunc_mul (f : ℕ → ℝ) (n : ℕ)
    (hmul : ∀ m k : ℕ, Nat.Coprime m k → f (m * k) = f m * f k)
    {m k : ℕ} (h : Nat.Coprime m k) : trunc f n (m * k) = trunc f n m * trunc f n k := by
  unfold trunc
  have hc := cond_mul (n := n) h
  by_cases h1 : ∀ p, m.factorization p ≤ n
  · by_cases h2 : ∀ p, k.factorization p ≤ n
    · rw [if_pos (hc.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, hmul m k h]
    · rw [if_neg (fun H => h2 (hc.mp H).2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun H => h1 (hc.mp H).1), if_neg h1, zero_mul]

theorem trunc_one (f : ℕ → ℝ) (n : ℕ) (hf1 : f 1 = 1) : trunc f n 1 = 1 := by
  unfold trunc
  rw [if_pos (fun p => by simp), hf1]

theorem trunc_nonneg (f : ℕ → ℝ) (hf0 : ∀ m, 0 ≤ f m) (n m : ℕ) : 0 ≤ trunc f n m := by
  unfold trunc
  split_ifs
  · exact hf0 m
  · exact le_refl 0

theorem trunc_prime_pow (f : ℕ → ℝ) (n : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    trunc f n (p ^ j) = if j ≤ n then f (p ^ j) else 0 := by
  unfold trunc
  rw [hp.factorization_pow]
  have hiff : (∀ q, (Finsupp.single p j) q ≤ n) ↔ j ≤ n := by
    constructor
    · intro H
      simpa using H p
    · intro H q
      rw [Finsupp.single_apply]
      split_ifs
      · exact H
      · exact Nat.zero_le n
  by_cases hj : j ≤ n
  · rw [if_pos (hiff.mpr hj), if_pos hj]
  · rw [if_neg (fun H => hj (hiff.mp H)), if_neg hj]

theorem trunc_eq_of_mem (f : ℕ → ℝ) {n m : ℕ} (hm : m ∈ Icc 1 n) : trunc f n m = f m := by
  unfold trunc
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmn : m ≤ n := (mem_Icc.mp hm).2
  rw [if_pos]
  intro p
  exact le_trans (Nat.factorization_lt p (by omega)).le hmn

theorem mem_factored_of_mem {n m : ℕ} (hm : m ∈ Icc 1 n) :
    m ∈ Nat.factoredNumbers (Icc 1 n) := by
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hmn : m ≤ n := (mem_Icc.mp hm).2
  rw [Nat.mem_factoredNumbers']
  intro p hp hpm
  have hpm' : p ≤ m := Nat.le_of_dvd (by omega) hpm
  exact mem_Icc.mpr ⟨hp.one_lt.le, le_trans hpm' hmn⟩

theorem main : OmegaSDPlan.EulerIneq := by
  intro f hf0 hf1 hmul n
  classical
  have hg1 : trunc f n 1 = 1 := trunc_one f n hf1
  have hgmul : ∀ {m k : ℕ}, Nat.Coprime m k → trunc f n (m * k) = trunc f n m * trunc f n k :=
    fun h => trunc_mul f n hmul h
  have hgsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖trunc f n (p ^ j)‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := range (n + 1))
    intro j hj
    rw [mem_range, not_lt] at hj
    rw [trunc_prime_pow f n hp, if_neg (by omega), norm_zero]
  have hE := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hg1 hgmul hgsum (Icc 1 n)
  have hloc : ∀ p : ℕ, p.Prime →
      ∑' j : ℕ, trunc f n (p ^ j) = ∑ j ∈ range (n + 1), f (p ^ j) := by
    intro p hpp
    rw [tsum_eq_sum (s := range (n + 1))]
    · apply sum_congr rfl
      intro j hj
      have hj' : j < n + 1 := mem_range.mp hj
      rw [trunc_prime_pow f n hpp, if_pos (by omega)]
    · intro j hj
      rw [mem_range, not_lt] at hj
      rw [trunc_prime_pow f n hpp, if_neg (by omega)]
  have hlhs : ∑ m ∈ Icc 1 n, f m = ∑ m ∈ Icc 1 n, trunc f n m := by
    apply sum_congr rfl
    intro m hm
    rw [trunc_eq_of_mem f hm]
  have hsub : ∑ x ∈ (Icc 1 n).subtype (· ∈ Nat.factoredNumbers (Icc 1 n)), trunc f n x =
      ∑ m ∈ Icc 1 n, trunc f n m :=
    sum_subtype_of_mem (trunc f n) (fun m hm => mem_factored_of_mem hm)
  have hle := sum_le_hasSum ((Icc 1 n).subtype (· ∈ Nat.factoredNumbers (Icc 1 n)))
    (fun i _ => trunc_nonneg f hf0 n i) hE.2
  rw [hsub] at hle
  rw [hlhs]
  refine le_trans hle (le_of_eq ?_)
  apply prod_congr rfl
  intro p hp
  exact hloc p (mem_filter.mp hp).2

end OmegaSDPf_EulerIneq
