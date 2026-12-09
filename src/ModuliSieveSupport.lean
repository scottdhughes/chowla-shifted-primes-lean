import ModuliSieveDensity
import ModuliSieveLimits

namespace ModuliSieveSupport
open Finset ModuliPlan ModuliSieveCore ModuliSliceGeometry ModuliSieveDensity ModuliSieveLimits ModuliAuxSieve

lemma band_gt {N : ℕ} {κ x : ℝ} (hL : 0 ≤ Real.log x)
    {i : Fin (N+1)} {p : ℕ} (hp : p ∈ Moduli.band 2 (w N κ x i)) :
    p.Prime ∧ Real.exp (Real.log x ^ k κ) < (p : ℝ) := by
  have hb := (ModuliAux.mem_band_iff _ _ p).mp hp
  have ht : 0 ≤ Real.log x ^ k κ := Real.rpow_nonneg hL _
  have he : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  have hw : Real.log x ^ k κ ≤ w N κ x i := by unfold w; nlinarith
  exact ⟨hb.1, (Real.exp_le_exp.mpr hw).trans_lt hb.2.1⟩

lemma small_not_dvd_large_prime {p q : ℕ} {z0 : ℝ}
    (hq : q.Prime) (hp : p.Prime) (hqz : (q : ℝ) < z0) (hpz : z0 < (p : ℝ)) : ¬ q ∣ p := by
  intro he
  have heq : q = p := (Nat.dvd_prime_two_le hp hq.two_le).mp he
  subst q
  linarith

lemma prefix_avoid {N : ℕ} {κ x : ℝ} (a : Prefix N κ x)
    (hL : 0 ≤ Real.log x) {q : ℕ} (hq : q.Prime)
    (hqz : (q : ℝ) < Real.exp (Real.log x ^ k κ)) : ¬ q ∣ prefixProd N κ x a := by
  apply hq.coprime_iff_not_dvd.mp
  apply Nat.Coprime.prod_right
  intro i _
  have hp := band_gt hL (a i).property
  exact hq.coprime_iff_not_dvd.mpr (small_not_dvd_large_prime hq hp.1 hqz hp.2)

lemma last_gt {ν : ℤ} {N : ℕ} {κ x : ℝ} {h a p : ℕ}
    (hL : 0 ≤ Real.log x) (hp : p ∈ lastPrimes ν N κ x h a) :
    p.Prime ∧ Real.exp (Real.log x ^ k κ) < (p : ℝ) :=
  band_gt hL (Finset.mem_filter.mp hp).1

lemma shifted_odd_of_odd (ν : ℤ) (h a p : ℕ)
    (hpar : Odd ((h : ℤ)+ν)) (ha : Odd (a : ℤ)) (hp : Odd (p : ℤ)) :
    Odd (shifted ν h a p) := by
  have hap : Odd ((a : ℤ)*(p : ℤ)) := ha.mul hp
  obtain ⟨t,ht⟩ := hap
  obtain ⟨u,hu⟩ := hpar
  refine ⟨t*(h : ℤ)+u-ν,?_⟩
  simp only [shifted, Nat.cast_mul]
  nlinarith

lemma excluded_prime {ν : ℤ} {N : ℕ} {κ x : ℝ} {h : ℕ}
    (a : Prefix N κ x) (hh : h ∈ moduli ν N κ x)
    (hL : 0 ≤ Real.log x) (hsmall : (2 : ℝ) < Real.exp (Real.log x ^ k κ))
    {q : ℕ} (hq : q.Prime) (hqsmall : (q : ℝ) < Real.exp (Real.log x ^ k κ))
    (hbad : q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν) :
    ∀ p ∈ lastPrimes ν N κ x h (prefixProd N κ x a),
      ¬ (q : ℤ) ∣ shifted ν h (prefixProd N κ x a) p := by
  intro p hp
  have hm := mem_moduli hh
  have hpa := prefix_avoid a hL hq hqsmall
  have hpp := last_gt hL hp
  have hqp := small_not_dvd_large_prime hq hpp.1 hqsmall hpp.2
  rcases hbad with he | hqh | hqn
  · subst q
    have ha2 : ¬ 2 ∣ prefixProd N κ x a := prefix_avoid a hL Nat.prime_two hsmall
    have hp2 : ¬ 2 ∣ p := small_not_dvd_large_prime Nat.prime_two hpp.1 hsmall hpp.2
    have haodd : Odd ((prefixProd N κ x a : ℕ) : ℤ) := by
      rw [Int.odd_iff]
      have han := Nat.mod_two_eq_zero_or_one (prefixProd N κ x a)
      have hn : prefixProd N κ x a % 2 ≠ 0 := fun he => ha2 (Nat.dvd_of_mod_eq_zero he)
      have hmod : prefixProd N κ x a % 2 = 1 := by omega
      exact_mod_cast hmod
    have hpodd : Odd (p : ℤ) := by
      rw [Int.odd_iff]
      have hpn := Nat.mod_two_eq_zero_or_one p
      have hn : p % 2 ≠ 0 := fun he => hp2 (Nat.dvd_of_mod_eq_zero he)
      have hmod : p % 2 = 1 := by omega
      exact_mod_cast hmod
    have ho := shifted_odd_of_odd ν h (prefixProd N κ x a) p hm.2.2.2.2 haodd hpodd
    rw [Int.odd_iff] at ho
    intro hd
    have : shifted ν h (prefixProd N κ x a) p % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  · exact not_dvd_shift_of_dvd_h _ _ _ _ ν hm.2.2.2.1 hqh hq.ne_one
  · by_cases hqh : q ∣ h
    · exact not_dvd_shift_of_dvd_h _ _ _ _ ν hm.2.2.2.1 hqh hq.ne_one
    · apply not_dvd_shift_of_dvd_nu _ _ _ _ ν hq hqn hqh
      exact fun he => (hq.dvd_mul.mp he).elim hpa hqp

lemma remainder_bound (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : ℤ) (N : ℕ) (κ x : ℝ) (h : ℕ)
      (a : Prefix N κ x) (B D : ℝ),
      h ∈ moduli ν N κ x →
      ModuliPlanPatch.SliceFacts ν N κ x h (prefixProd N κ x a) →
      0 ≤ x → 0 ≤ Real.log x → 0 < wLast N κ x →
      max (z B x : ℝ) 2 < Real.exp (Real.log x ^ k κ) →
      FundLemma.Rem (siftSet ν N κ x h (prefixProd N κ x a))
        (siftWeight ν N κ x h (prefixProd N κ x a))
        (X ν N κ x h (prefixProd N κ x a)) (density h ν) (z B x) D ≤
        (2*C*y2 ν h (prefixProd N κ x a) x * wLast N κ x ^ (-A2)) * D^(2 : ℕ) := by
  obtain ⟨C,hC,he⟩ := pointwise_remainders hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro ν N κ x h a B D hh hs hx hL hw hz
  have hqsmall : ∀ d ∈ FundLemma.lvl (z B x) D, ∀ q ∈ d.primeFactors,
      q.Prime ∧ (q : ℝ) < Real.exp (Real.log x ^ k κ) := by
    intro d hd q hq
    have hqd := (Finset.mem_filter.mp hd).2.2 q hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, hqd.trans (max_lt_iff.mp hz).1⟩
  apply he ν N κ x h _ (z B x) D hs (by have := (mem_moduli hh).1; omega) hx hw
  · intro d hd q hq
    exact prefix_avoid a hL (hqsmall d hd q hq).1 (hqsmall d hd q hq).2
  · intro d hd p hp hpd
    have hpf := Nat.mem_primeFactors.mpr ⟨(last_gt hL hp).1, hpd,
      (Finset.mem_filter.mp hd).2.1.ne_zero⟩
    have hhq := hqsmall d hd p hpf
    linarith [(last_gt hL hp).2]
  · intro d hd q hq hbad
    exact excluded_prime a hh hL (max_lt_iff.mp hz).2
      (hqsmall d hd q hq).1 (hqsmall d hd q hq).2 hbad

end ModuliSieveSupport
