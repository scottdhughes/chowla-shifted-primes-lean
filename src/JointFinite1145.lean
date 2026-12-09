import CramerPlan

noncomputable section
open Finset
open scoped BigOperators
namespace JointFinite1145

def smallPrimes (z : ℝ) : Finset ℕ := (Icc 1 ⌊z⌋₊).filter Nat.Prime
def density (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 - 1 / (p : ℝ))

theorem small_mem (z : ℝ) (p : ℕ) :
    p ∈ smallPrimes z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  by_cases hz : 0 ≤ z
  · simp only [smallPrimes, mem_filter, mem_Icc]
    rw [Nat.le_floor_iff hz]
    exact ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩
  · have hz' : z < 0 := lt_of_not_ge hz
    have hf : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos hz'.le
    simp only [smallPrimes, hf, Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
      filter_empty, notMem_empty, false_iff, not_and]
    intro hp
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    linarith

theorem cz_pos (z : ℝ) : 0 < Rough.cZ z := by
  unfold Rough.cZ
  apply prod_pos
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  exact div_pos (by linarith) (by linarith)

theorem cz_density (z : ℝ) : Rough.cZ z * density (smallPrimes z) = 1 := by
  unfold Rough.cZ density smallPrimes
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem density_nonneg (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime) : 0 ≤ density Q := by
  apply prod_nonneg
  intro q hq'
  have hp := hq q hq'
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hp.one_le
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < q)).mpr hq1)

theorem rz_iff (z : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, z < (p : ℝ)) ↔ ∀ p ∈ smallPrimes z, ¬ p ∣ n := by
  constructor
  · intro h p hp hd
    have hp' := (small_mem z p).mp hp
    have hpf : p ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp'.1, hd⟩
    exact (not_lt_of_ge hp'.2) (h p hpf)
  · intro h p hp
    have hp' := (Nat.mem_primeFactors_of_ne_zero hn).mp hp
    by_contra hle
    exact h p ((small_mem z p).mpr ⟨hp'.1, le_of_not_gt hle⟩) hp'.2

theorem lw_count (Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (z : ℝ) (Y1 Y2 : ℕ) :
    (∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν), Cof2.Lw z n) =
      Rough.cZ z *
        (((Ioc Y1 Y2).filter (fun n : ℕ => (∀ p ∈ smallPrimes z, ¬ p ∣ n) ∧
          ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν)).card : ℝ) := by
  classical
  calc
    _ = ∑ n ∈ Ioc Y1 Y2,
        if (∀ p ∈ smallPrimes z, ¬ p ∣ n) ∧
          (∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν) then Rough.cZ z else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
      simp only [Cof2.Lw, ArcsMS.RZ, rz_iff z n hn0]
      split_ifs <;> simp_all
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

theorem model_finite (hJS : CramerPlan.JointSieve)
    (Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (z D : ℝ) (Y1 Y2 : ℕ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    (hD : 1 ≤ D)
    (hm : 4 * ((∑ p ∈ smallPrimes z, Real.log p / p) + ∑ q ∈ Q, Real.log q / q) ≤ Real.log D) :
    (∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ =>
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν), Cof2.Lw z n) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * density Q + Rough.cZ z * D * (1 + Real.log D)^6 := by
  rw [lw_count]
  have h := mul_le_mul_of_nonneg_left (hJS Q fa ν z D Y1 Y2 hq hD hm) (cz_pos z).le
  change _ ≤ _ at h
  calc
    _ ≤ Rough.cZ z * (2 * ((Y2 - Y1 : ℕ) : ℝ) * density (smallPrimes z) * density Q +
      D * (1 + Real.log D)^6) := h
    _ = _ := by
      have hi := cz_density z
      linear_combination (2 * ((Y2 - Y1 : ℕ) : ℝ) * density Q) * hi

theorem primes_sifted (Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (z : ℝ) (Y1 Y2 : ℕ)
    (hz : z ≤ (Y1 : ℝ)) :
    (Ioc Y1 Y2).filter (fun n : ℕ => n.Prime ∧
      ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν) ⊆
      (Ioc Y1 Y2).filter (fun n : ℕ => (∀ p ∈ smallPrimes z, ¬ p ∣ n) ∧
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν) := by
  intro n hn
  rcases mem_filter.mp hn with ⟨hn, hprime, hgood⟩
  refine mem_filter.mpr ⟨hn, ?_, hgood⟩
  intro p hp hd
  have hp' := (small_mem z p).mp hp
  have heq : p = n := (Nat.prime_dvd_prime_iff_eq hp'.1 hprime).mp hd
  have hny : (Y1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  rw [heq] at hp'
  linarith [hp'.2]

theorem prime_finite (hJS : CramerPlan.JointSieve)
    (Q : Finset ℕ) (fa : ℕ) (ν : ℤ) (z D U : ℝ) (Y1 Y2 : ℕ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ ¬ (q : ℤ) ∣ (fa : ℤ) * ν)
    (hD : 1 ≤ D) (hU : 1 ≤ U) (hYU : (Y2 : ℝ) ≤ U) (hz : z ≤ (Y1 : ℝ))
    (hm : 4 * ((∑ p ∈ smallPrimes z, Real.log p / p) + ∑ q ∈ Q, Real.log q / q) ≤ Real.log D) :
    (∑ n ∈ (Ioc Y1 Y2).filter (fun n : ℕ => n.Prime ∧
        ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν), Real.log n) ≤
      Real.log U * (2 * ((Y2 - Y1 : ℕ) : ℝ) * density (smallPrimes z) * density Q +
        D * (1 + Real.log D)^6) := by
  classical
  let A := (Ioc Y1 Y2).filter (fun n : ℕ => n.Prime ∧
    ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν)
  let B := (Ioc Y1 Y2).filter (fun n : ℕ => (∀ p ∈ smallPrimes z, ¬ p ∣ n) ∧
    ∀ q ∈ Q, ¬ (q : ℤ) ∣ (fa : ℤ) * n + ν)
  have hlog : 0 ≤ Real.log U := Real.log_nonneg hU
  calc
    _ ≤ ∑ _n ∈ A, Real.log U := by
      apply sum_le_sum
      intro n hn
      have hn' := mem_filter.mp hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'.2.1.pos
      exact Real.log_le_log hnpos ((show (n : ℝ) ≤ Y2 by exact_mod_cast (mem_Ioc.mp hn'.1).2).trans hYU)
    _ = Real.log U * (A.card : ℝ) := by simp [mul_comm]
    _ ≤ Real.log U * (B.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hlog
      exact_mod_cast card_le_card (primes_sifted Q fa ν z Y1 Y2 hz)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hJS Q fa ν z D Y1 Y2 hq hD hm) hlog

end JointFinite1145
