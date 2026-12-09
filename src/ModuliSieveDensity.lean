import ModuliSliceGeometry

namespace ModuliSieveDensity
open Finset ModuliPlan ModuliSieveCore ModuliSliceGeometry ModuliAuxSieve

lemma last_eq_interval {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a : ℕ}
    (hs : ModuliPlanPatch.SliceFacts ν N κ x h a)
    (hh : 0 < h) (hx : 0 ≤ x) :
    lastPrimes ν N κ x h a = intervalPrimes (y1 ν h a x) (y2 ν h a x) := by
  have hy12 := y1_le_y2 ν hs.1 hh hx
  ext p
  exact (hs.2.2.2.2.2.2.2 p).trans (mem_intervalPrimes _ _ (by linarith [hs.2.1]) p).symm

lemma last_shift_pos {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a : ℕ}
    (hx : 0 ≤ x) {p : ℕ} (hp : p ∈ lastPrimes ν N κ x h a) : 0 < shifted ν h a p := by
  have ht := (Finset.mem_filter.mp hp).2.1
  have : (0 : ℝ) < (shifted ν h a p : ℝ) := lt_of_le_of_lt hx ht
  exact_mod_cast this

lemma X_nonneg (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : 0 ≤ X ν N κ x h a := by
  apply Finset.sum_nonneg
  intro p hp
  have hpP := (ModuliAux.mem_band_iff _ _ p).mp (Finset.mem_filter.mp hp).1
  exact Real.log_nonneg (by exact_mod_cast hpP.1.one_le)

lemma siftWeight_nonneg (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a n : ℕ) :
    0 ≤ siftWeight ν N κ x h a n := by
  apply fiberWeight_nonneg
  intro p hp
  have hpP := (ModuliAux.mem_band_iff _ _ p).mp (Finset.mem_filter.mp hp).1
  exact Real.log_nonneg (by exact_mod_cast hpP.1.one_le)

lemma gm_one (h : ℕ) (ν : ℤ) : FundLemma.gm (density h ν) 1 = 1 := by
  simp [FundLemma.gm]

lemma gm_zero_of_bad {h d q : ℕ} {ν : ℤ}
    (hq : q ∈ d.primeFactors) (hbad : q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν) :
    FundLemma.gm (density h ν) d = 0 := by
  apply Finset.prod_eq_zero hq
  simp only [density, if_pos hbad]

lemma gm_good {h d : ℕ} {ν : ℤ} (hd : Squarefree d)
    (hgood : ∀ q ∈ d.primeFactors, ¬ (q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν)) :
    FundLemma.gm (density h ν) d = 1 / (d.totient : ℝ) := by
  have ht : d.totient = ∏ q ∈ d.primeFactors, (q - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  rw [density, if_neg (hgood q hq)]
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le, Nat.cast_one]
  exact one_div _

lemma good_coprime {h a d : ℕ} {ν : ℤ} (hd : d ≠ 0)
    (hgood : ∀ q ∈ d.primeFactors, ¬ (q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν))
    (ha : ∀ q ∈ d.primeFactors, ¬ q ∣ a) :
    Nat.Coprime d (a*h) ∧ Int.gcd (d : ℤ) ν = 1 := by
  have hc : Nat.Coprime d (a*h) := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqah
    have hqf := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd⟩
    exact (hq.dvd_mul.mp hqah).elim (ha q hqf) (fun he => hgood q hqf (Or.inr (Or.inl he)))
  have hn : Nat.Coprime d ν.natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqν
    have hqf := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd⟩
    exact hgood q hqf (Or.inr (Or.inr (Int.natCast_dvd.mpr hqν)))
  exact ⟨hc, by simpa only [Int.gcd, Int.natAbs_natCast] using hn.gcd_eq_one⟩

lemma Ad_one (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) :
    FundLemma.Ad (siftSet ν N κ x h a) (siftWeight ν N κ x h a) 1 = X ν N κ x h a := by
  exact Ad_one_image_fiber _ _ _

lemma Ad_zero_of_excluded {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a d q : ℕ}
    (hx : 0 ≤ x) (hqd : q ∣ d)
    (hex : ∀ p ∈ lastPrimes ν N κ x h a, ¬ (q : ℤ) ∣ shifted ν h a p) :
    FundLemma.Ad (siftSet ν N κ x h a) (siftWeight ν N κ x h a) d = 0 := by
  classical
  unfold siftSet siftWeight
  rw [Ad_image_fiber]
  apply Finset.sum_eq_zero
  intro p hp
  have hpp := Finset.mem_filter.mp hp
  have hpn := (dvd_toNat_iff d _ (last_shift_pos hx hpp.1).le).mp hpp.2
  exact (hex p hpp.1 ((Int.natCast_dvd_natCast.mpr hqd).trans hpn)).elim

/-- A generic finite support result; excluded-prime classification is supplied explicitly. -/
lemma pointwise_remainders (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) (z0 D : ℝ),
      (hs : ModuliPlanPatch.SliceFacts ν N κ x h a) →
      0 < h → 0 ≤ x → 0 < wLast N κ x →
      (∀ d ∈ FundLemma.lvl z0 D, ∀ q ∈ d.primeFactors, ¬ q ∣ a) →
      (∀ d ∈ FundLemma.lvl z0 D, ∀ p ∈ lastPrimes ν N κ x h a, ¬ p ∣ d) →
      (∀ d ∈ FundLemma.lvl z0 D, ∀ q ∈ d.primeFactors,
        q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν →
        ∀ p ∈ lastPrimes ν N κ x h a, ¬ (q : ℤ) ∣ shifted ν h a p) →
      FundLemma.Rem (siftSet ν N κ x h a) (siftWeight ν N κ x h a)
        (X ν N κ x h a) (density h ν) z0 D ≤
        (2*C*y2 ν h a x * wLast N κ x ^ (-A2)) * D^(2 : ℕ) := by
  obtain ⟨C,hC,herror⟩ := APIn_Ad_shift hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro ν N κ x h a z0 D hs hh hx hw ha hpd hex
  have hy12 := y1_le_y2 ν hs.1 hh hx
  have hy2 : 0 < y2 ν h a x := by linarith [hs.2.1]
  have heq := last_eq_interval hs hh hx
  apply Rem_le_mul_sq
  · exact mul_nonneg (mul_nonneg (by positivity) hy2.le) (Real.rpow_nonneg hw.le _)
  intro d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
  by_cases hbad : ∃ q ∈ d.primeFactors, q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν
  · obtain ⟨q,hq,hbadq⟩ := hbad
    rw [gm_zero_of_bad hq hbadq, Ad_zero_of_excluded hx (Nat.dvd_of_mem_primeFactors hq) (hex d hd q hq hbadq)]
    simp only [mul_zero, sub_zero, abs_zero]
    positivity
  · have hgood : ∀ q ∈ d.primeFactors, ¬ (q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν) := by
      intro q hq hb; exact hbad ⟨q,hq,hb⟩
    obtain ⟨hcop,hν⟩ := good_coprime hsq.ne_zero hgood (ha d hd)
    rw [gm_good hsq hgood, ← div_eq_mul_one_div]
    have hlog2 : wLast N κ x ≤ Real.log (y2 ν h a x) :=
      hs.2.2.1.trans (Real.log_le_log (by linarith [hs.2.1]) hy12)
    have hherr := herror a h d ν (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) hcop hν
      _ _ _ hs.2.1 hy12 hw hs.2.2.1 hlog2
      (by rw [← heq]; exact fun p hp => (last_shift_pos hx hp).le)
      (by rw [← heq]; exact hpd d hd)
    rw [← heq] at hherr
    change |FundLemma.Ad (siftSet ν N κ x h a)
      (fun n => ∑ p ∈ lastPrimes ν N κ x h a,
        if (shifted ν h a p).toNat = n then Real.log (p : ℝ) else 0) d -
      X ν N κ x h a / (d.totient : ℝ)| ≤ _
    simpa only [siftSet, X, shifted, mul_assoc, mul_left_comm, mul_comm] using hherr

end ModuliSieveDensity
