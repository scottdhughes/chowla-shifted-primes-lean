import MobPins
/-! Local check (not a submission): MobPins.MobTypeMultD is provable as frozen. The sPart/rPart lemmas are those
of Cofactor CofPart954/CofRough954 (proved there), inlined in a fresh namespace. -/
namespace LocalMT
open Finset ArithmeticFunction

lemma sPart_mul_rough (Z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ArcsAL.sPart Z n *
      (∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p) = n := by
  unfold ArcsAL.sPart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma sPart_pos (Z : ℝ) (n : ℕ) : 0 < ArcsAL.sPart Z n := by
  unfold ArcsAL.sPart
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

lemma rPart_eq (Z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ArcsAL.rPart Z n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z), p ^ n.factorization p := by
  unfold ArcsAL.rPart
  exact Nat.div_eq_of_eq_mul_right (sPart_pos Z n) (sPart_mul_rough Z hn).symm

lemma srPart (Z : ℝ) (n : ℕ) (hn0 : n ≠ 0) :
    ArcsAL.sPart Z n * ArcsAL.rPart Z n = n ∧ Nat.Coprime (ArcsAL.sPart Z n) (ArcsAL.rPart Z n) := by
  refine ⟨?_, ?_⟩
  · rw [rPart_eq Z hn0]; exact sPart_mul_rough Z hn0
  · rw [rPart_eq Z hn0]
    unfold ArcsAL.sPart
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp' := Finset.mem_filter.1 hp
    have hq' := Finset.mem_filter.1 hq
    have hpq : p ≠ q := by
      rintro rfl
      exact hq'.2 hp'.2
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp'.1)
      (Nat.prime_of_mem_primeFactors hq'.1) hpq

lemma rough_prime (Z : ℝ) (n p : ℕ) (hn0 : n ≠ 0) (hp : p.Prime) (hr : p ∣ ArcsAL.rPart Z n) :
    Z < (p : ℝ) := by
  by_contra h
  have hpZ : (p : ℝ) ≤ Z := le_of_not_gt h
  obtain ⟨hprod, hcop⟩ := srPart Z n hn0
  have hpn : p ∣ n := hprod ▸ dvd_mul_of_dvd_right hr (ArcsAL.sPart Z n)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hfac : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn0 hpn).ne'
  have hpow : p ∣ p ^ n.factorization p := dvd_pow_self p hfac
  have hs : p ∣ ArcsAL.sPart Z n := by
    exact dvd_trans hpow (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q)
      (Finset.mem_filter.mpr ⟨hmem, hpZ⟩))
  have hd : p ∣ 1 := by
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hs hr
  exact hp.not_dvd_one hd

/-- A `MultD` function on a product of distinct primes is the product of its prime values. -/
lemma multD_prod (f : ℕ → ℂ) (hf : Mob.MultD f) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using hf.1
  | insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes (hs a (Finset.mem_insert_self a s))
        (hs q (Finset.mem_insert_of_mem hq))).2 (fun h => ha (h ▸ hq))
    rw [hf.2.1 _ _ hcop, ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]

theorem mobTypeMultD (hmu : Mob.MultD (fun n : ℕ => ((moebius n : ℤ) : ℂ))) : MobPins.MobTypeMultD := by
  intro x κ g hg hp
  refine ⟨hg.2.2, hg.2.2, ?_⟩
  intro n hn hsq
  set Z := Real.exp (Real.log x ^ (1 - κ)) with hZ
  have hn0 : n ≠ 0 := by omega
  obtain ⟨h1, hcop⟩ := srPart Z n hn0
  have hmul : g n = g (ArcsAL.sPart Z n) * g (ArcsAL.rPart Z n) := by
    conv_lhs => rw [← h1]
    exact hg.2.1 _ _ hcop
  rw [hmul]
  congr 1
  set r := ArcsAL.rPart Z n
  have hr : r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hprimes : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hr, multD_prod g hg _ hprimes, multD_prod _ hmu _ hprimes]
  apply Finset.prod_congr rfl
  intro p hpm
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors hpm
  rw [hp p hpp (rough_prime Z n p hn0 hpp hpd), moebius_apply_prime hpp]
  simp

end LocalMT
