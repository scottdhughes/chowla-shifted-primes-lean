import SqMarkedArith1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma k_split (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a h : ℕ)
    (ha : a.Prime) (haBB : a ∈ BB) (hh : h ≠ 0) :
    k ν w r (a*h) = kap BB ν w r a (part BB h) * ko BB ν w r h := by
  have hin : ((a*h).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r)).filter
        (fun p => p ∈ BB) =
      (a*part BB h).primeFactors.filter (fun p : ℕ => p ∈ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r) := by
    rw [Nat.primeFactors_mul ha.ne_zero hh, Nat.primeFactors_mul ha.ne_zero (part_pos BB h).ne', part_primeFactors BB hh]
    ext p
    simp only [mem_filter, mem_union]
    tauto
  have hout : ((a*h).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r)).filter
        (fun p => p ∉ BB) =
      h.primeFactors.filter (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r) := by
    rw [Nat.primeFactors_mul ha.ne_zero hh, ha.primeFactors]
    ext p
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨⟨heq | hpf, hw⟩, hnot⟩
      · subst p; exact (hnot haBB).elim
      · exact ⟨hpf,hnot,hw⟩
    · rintro ⟨hpf,hnot,hw⟩
      exact ⟨⟨Or.inr hpf,hw⟩,hnot⟩
  unfold k kap ko
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ∈ BB), hin, hout]

lemma normalized_identity {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a h : ℕ)
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ∈ BB)
    (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p) (ha : a.Prime) (haBB : a ∈ BB) (hh : h ≠ 0) :
    ((R bands T h : ℝ) : ℂ) * ((k ν w r (a*h) : ℝ) : ℂ) =
      ((U BB : ℝ) : ℂ) * u bands T BB ν w r a (part BB h) * ((ko BB ν w r h : ℝ) : ℂ) := by
  have hU : U BB ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (U_one_le BB hBB))
  rw [k_split BB ν w r a h ha haBB hh]
  simp only [u, rho_part bands T BB hbands hh, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  field_simp [hU]
  <;> ring

lemma guard_iff (BB : Finset ℕ) (D : ℕ) (hBB : ∀ p ∈ BB, p.Prime → ¬ p ∣ D)
    {h : ℕ} (hh : h ≠ 0) :
    Nat.Coprime h D ↔ (∀ p ∈ h.primeFactors, p ∉ BB → ¬ p ∣ D) := by
  constructor
  · intro hc p hp _ hd
    exact (Nat.prime_of_mem_primeFactors hp).ne_one
      (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mem_primeFactors hp) hd)
  · intro hg
    by_contra hn
    obtain ⟨p,hp,hdh,hdD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    by_cases hb : p ∈ BB
    · exact hBB p hb hp hdD
    · exact hg p (Nat.mem_primeFactors.mpr ⟨hp,hdh,hh⟩) hb hdD

lemma rho_two_mul {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ≠ 2) (m : ℕ) :
    R bands T (2*m) = R bands T m := by
  have homega : ∀ i, Amp.omega bands i (2*m) = Amp.omega bands i m := by
    intro i
    unfold Amp.omega
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hpb,hd⟩
      have hp := (hbands i p hpb).1
      have hp2 : ¬ p ∣ 2 := fun hd => (hbands i p hpb).2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      exact ⟨hpb,(hp.dvd_mul.mp hd).resolve_left hp2⟩
    · rintro ⟨hpb,hd⟩
      exact ⟨hpb,dvd_mul_of_dvd_right hd 2⟩
  simp only [R,Amp.rho,homega]

lemma k_two_mul (ν : ℤ) (w : ℝ) (r m : ℕ) : k ν w r (2*m) = k ν w r m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  have heq : (2*m).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r) =
      m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r) := by
    rw [Nat.primeFactors_mul (by norm_num) hm.ne', Nat.prime_two.primeFactors]
    ext p
    simp only [mem_filter,mem_union,mem_singleton]
    have h2 : 2 ∣ Cof2Plan.M0 1 ν * r := by
      change 2 ∣ (2*ν.natAbs)*r
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) r
    constructor
    · rintro ⟨heq | hpf,hw,hnot⟩
      · subst p; exact (hnot h2).elim
      · exact ⟨hpf,hw,hnot⟩
    · rintro ⟨hpf,hw,hnot⟩; exact ⟨Or.inr hpf,hw,hnot⟩
  exact congrArg (fun s : Finset ℕ => ∏ p ∈ s, (((p : ℝ)-1)/((p : ℝ)-2))) heq

end SqMarked1434
