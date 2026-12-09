import TwoDiscrepancy1018

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
namespace SieveProbe1018

theorem upper_roots (h38 : SelbergPack.FundamentalTheoremSimple)
    (s : SelbergPack.SelbergSieve) (k : ℕ)
    (hD : 1 < s.level) (hX : 0 ≤ s.totalMass)
    (hlevel : 4 * (∑ p ∈ s.prodPrimes.primeFactors,
      s.nu p * Real.log (p : ℝ)) ≤ Real.log s.level)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (k : ℝ) ^ ω d) :
    s.siftedSum ≤ 2 * s.totalMass *
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) +
      s.level * (1 + Real.log s.level) ^ (3 * k) := by
  have hG : 0 < ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      2 * s.totalMass * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) := by
    calc
      _ ≤ s.totalMass / ((∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2) :=
        div_le_div_of_nonneg_left hX (by positivity) (bounding_sum_half s hD hlevel)
      _ = _ := by rw [Finset.prod_inv_distrib]; field_simp
  refine (h38 s).trans (add_le_add hmain ?_)
  refine le_trans (Finset.sum_le_sum fun d hd => ?_)
    (omega_remainder_bound s.prodPrimes (3 * k) s.prodPrimes_squarefree s.level s.one_le_level)
  split_ifs
  · rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
  · exact le_rfl

theorem sieve_two (h38 : SelbergPack.FundamentalTheoremSimple) : MobPlan.SieveTwo := by
  intro S a1 a2 b1 b2 Y1 Y2 D hprime hD hlevel
  have hs : ∀ p ∈ S, p.Prime := fun p hp => (hprime p hp).1
  by_cases he : S = ∅
  · subst S
    simp
    have herr : 0 ≤ D * (1 + Real.log D) ^ 6 := by
      have := Real.log_nonneg hD
      positivity
    have hlen : (0 : ℝ) ≤ (Y2 - Y1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hDD : 1 < D := by
    have hm := log_moment_pos S hs (Finset.nonempty_iff_ne_empty.mpr he)
    have hl : 0 < Real.log D := by linarith
    exact (Real.log_pos_iff (by linarith : 0 ≤ D)).mp hl
  let P := ∏ p ∈ S, p
  have hP : Squarefree P := squarefree_prime_product S hs
  have hfac : P.primeFactors = S := Nat.primeFactors_prod hs
  have hlocal : ∀ p : ℕ, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have hm : p ∈ P.primeFactors := (Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr ⟨hp, hd⟩
    rw [hfac] at hm
    exact (hprime p hm).2.1
  let Q : ℕ → ℕ := fun n => (((a1 : ℤ) * n + b1) * ((a2 : ℤ) * n + b2)).natAbs
  let s := fiberSieve (Finset.Ioc Y1 Y2) Q P 2 hP (by omega) hlocal D hD
  have hmass : s.totalMass = ((Y2 - Y1 : ℕ) : ℝ) := by simp [s, fiberSieve]
  have hmom : (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) =
      2 * ∑ p ∈ S, Real.log p / p := by
    change (∑ p ∈ P.primeFactors, localDensity 2 p * Real.log (p : ℝ)) = _
    rw [hfac, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [localDensity_prime 2 p (hs p hp)]
    push_cast
    ring
  have hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ (2 : ℝ) ^ ω d := by
    intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hdq : Squarefree d := hP.squarefree_of_dvd hdP
    have hgood : ∀ p ∈ d.primeFactors,
        ¬ (p : ℤ) ∣ (a1 : ℤ) * a2 * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) := by
      intro p hp
      have hm : p ∈ P.primeFactors := (Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdP⟩
      rw [hfac] at hm
      exact (hprime p hm).2.2
    change |s.multSum d - localDensity 2 d * s.totalMass| ≤ _
    rw [fiber_multSum, hmass]
    simpa only [Q, ← Int.natCast_dvd] using
      two_affine_error Y1 Y2 d a1 a2 b1 b2 hdq hgood
  have hb := upper_roots h38 s 2 hDD (by rw [hmass]; positivity)
    (by rw [hmom]; change 4 * (2 * ∑ p ∈ S, Real.log p / p) ≤ Real.log D; linarith) hrem
  rw [fiber_siftedSum, hmass] at hb
  have hprod : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) =
      ∏ p ∈ S, (1 - 2 / (p : ℝ)) := by
    change (∏ p ∈ P.primeFactors, (1 - localDensity 2 p)) = _
    rw [hfac]
    apply Finset.prod_congr rfl
    intro p hp
    rw [localDensity_prime 2 p (hs p hp)]
    norm_num
  rw [hprod] at hb
  have hcount : ((Finset.Ioc Y1 Y2).filter (fun n => Nat.Coprime P (Q n))) =
      (Finset.Ioc Y1 Y2).filter (fun n : ℕ => ∀ p ∈ S,
        ¬ (p : ℤ) ∣ (a1 : ℤ) * n + b1 ∧ ¬ (p : ℤ) ∣ (a2 : ℤ) * n + b2) := by
    apply Finset.filter_congr
    intro n hn
    simp only [P, Nat.coprime_prod_left_iff]
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    rw [(hs p hp).coprime_iff_not_dvd]
    simp only [Q, Int.natAbs_mul, (hs p hp).dvd_mul, not_or, Int.natCast_dvd]
  rw [hcount] at hb
  exact hb

end SieveProbe1018
