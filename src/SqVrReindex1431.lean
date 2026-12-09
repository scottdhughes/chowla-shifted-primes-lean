import SqVrArithmetic1431

noncomputable section
open Classical Finset ArithmeticFunction SqVrArithmetic1431
namespace SqVrReindex1431

def primes (ν : ℤ) (w : ℝ) (r N : ℕ) : Finset ℕ :=
  (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r * N)
def primorial (ν : ℤ) (w : ℝ) (r N : ℕ) : ℕ := ∏ p ∈ primes ν w r N, p

lemma prime_mem {ν : ℤ} {w : ℝ} {r N p : ℕ} (hp : p ∈ primes ν w r N) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma prod_squarefree (ν : ℤ) (w : ℝ) (r N : ℕ) : Squarefree (primorial ν w r N) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (prime_mem hp) (prime_mem hq)).mpr hpq
  · intro p hp
    exact (prime_mem hp).squarefree

lemma prod_factors (ν : ℤ) (w : ℝ) (r N : ℕ) :
    (primorial ν w r N).primeFactors = primes ν w r N :=
  Nat.primeFactors_prod (fun _ hp => prime_mem hp)

lemma dvd_prod_iff (ν : ℤ) (w : ℝ) (r N d : ℕ) :
    d ∣ primorial ν w r N ↔
      Cof2Plan.Pfr 1 ν w d ∧ Nat.Coprime d r ∧ Nat.Coprime d N := by
  constructor
  · intro hd
    have hsf := (prod_squarefree ν w r N).squarefree_of_dvd hd
    have hsub : d.primeFactors ⊆ primes ν w r N := by
      rw [← prod_factors]
      exact Nat.primeFactors_mono hd (prod_squarefree ν w r N).ne_zero
    have hc : Nat.Coprime d (Cof2Plan.M0 1 ν * r * N) := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpm
      exact (mem_filter.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsf.ne_zero⟩))).2.2 hpm
    rcases Nat.coprime_mul_iff_right.mp hc with ⟨hMr, hN⟩
    rcases Nat.coprime_mul_iff_right.mp hMr with ⟨hM, hr⟩
    refine ⟨⟨hsf, hM, ?_⟩, hr, hN⟩
    intro p hp
    have h := (mem_Icc.mp (mem_filter.mp (hsub hp)).1).2
    exact (Nat.le_floor_iff' (Nat.prime_of_mem_primeFactors hp).ne_zero).mp h
  · rintro ⟨⟨hsf, hM, hw⟩, hr, hN⟩
    have hc := (hM.mul_right hr).mul_right hN
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor (hw p hp)⟩, hpr, ?_⟩
    intro hdiv
    exact Nat.not_coprime_of_dvd_of_dvd hpr.one_lt (Nat.dvd_of_mem_primeFactors hp) hdiv hc


lemma mul_support (ν : ℤ) (w : ℝ) (r N d : ℕ)
    (hr : Cof2Plan.Pfr 1 ν w r) (hrN : Nat.Coprime r N) :
    (Cof2Plan.Pfr 1 ν w (r*d) ∧ Nat.Coprime (r*d) N) ↔ d ∣ primorial ν w r N := by
  rw [dvd_prod_iff]
  constructor
  · rintro ⟨h, hN⟩
    exact ⟨pfr_dvd (dvd_mul_left d r) h,
      (Nat.coprime_of_squarefree_mul h.1).symm,
      hN.of_dvd_left (dvd_mul_left d r)⟩
  · rintro ⟨hd, hdr, hdN⟩
    refine ⟨⟨(Nat.squarefree_mul hdr.symm).mpr ⟨hr.1, hd.1⟩,
      hr.2.1.mul_left hd.2.1, ?_⟩, hrN.mul_left hdN⟩
    intro p hp
    rw [Nat.primeFactors_mul hr.1.ne_zero hd.1.ne_zero] at hp
    rcases mem_union.mp hp with hp | hp
    · exact hr.2.2 p hp
    · exact hd.2.2 p hp

lemma reindex (ν : ℤ) (w E : ℝ) (r N : ℕ)
    (hr : Cof2Plan.Pfr 1 ν w r) (hrN : Nat.Coprime r N) :
    (∑ e ∈ (Icc 1 ⌊E⌋₊).filter
      (fun e => Cof2Plan.Pfr 1 ν w e ∧ r ∣ e ∧ Nat.Coprime e N),
      Cof2Plan.mu e / (e.totient : ℝ)) =
    (Cof2Plan.mu r / (r.totient : ℝ)) *
      ∑ d ∈ (primorial ν w r N).divisors.filter (fun d => ((r*d : ℕ) : ℝ) ≤ E),
        Cof2Plan.mu d / (d.totient : ℝ) := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun d _ => r*d)
  · intro d hd
    obtain ⟨hd, hE⟩ := mem_filter.mp hd
    have hdP := Nat.dvd_of_mem_divisors hd
    have hs := (mul_support ν w r N d hr hrN).mpr hdP
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hs.1.1.ne_zero,
      Nat.le_floor hE⟩, hs.1, dvd_mul_right r d, hs.2⟩
  · intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr.1.ne_zero) h
  · intro e he
    obtain ⟨hei, heP, hre, heN⟩ := (mem_filter.mp he)
    obtain ⟨he1, heE⟩ := mem_Icc.mp hei
    obtain ⟨d, rfl⟩ := hre
    have hdP := (mul_support ν w r N d hr hrN).mp ⟨heP, heN⟩
    refine ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdP,
      (prod_squarefree ν w r N).ne_zero⟩, ?_⟩, rfl⟩
    exact (Nat.le_floor_iff' heP.1.ne_zero).mp heE
  · intro d hd
    have hcop := ((dvd_prod_iff ν w r N d).mp (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).2.1.symm
    rw [mu_mul hcop, Nat.totient_mul hcop, Nat.cast_mul]
    ring

lemma full_sum (ν : ℤ) (w : ℝ) (r N : ℕ) :
    (∑ d ∈ (primorial ν w r N).divisors, Cof2Plan.mu d / (d.totient : ℝ)) =
      SqPlan.Gr ν w r N := by
  rw [euler_mu (prod_squarefree ν w r N), prod_factors]
  rfl

end SqVrReindex1431
