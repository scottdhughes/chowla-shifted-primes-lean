import SqModelPlan
import OwnerSqPins

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

noncomputable def part (BB : Finset ℕ) (h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors.filter (fun p => p ∈ BB), p ^ h.factorization p
noncomputable def k (ν : ℤ) (w : ℝ) (r h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
    (((p : ℝ)-1)/((p : ℝ)-2))
noncomputable def kap (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a m : ℕ) : ℝ :=
  ∏ p ∈ (a*m).primeFactors.filter (fun p : ℕ => p ∈ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
    (((p : ℝ)-1)/((p : ℝ)-2))
noncomputable def ko (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (fun p : ℕ => p ∉ BB ∧ (p : ℝ) ≤ w ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r),
    (((p : ℝ)-1)/((p : ℝ)-2))
noncomputable def U (BB : Finset ℕ) : ℝ := ∏ p ∈ BB, (((p : ℝ)-1)/((p : ℝ)-2))
noncomputable def R {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (h : ℕ) : ℝ :=
  (Amp.rho bands T h : ℚ)
noncomputable def u {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a m : ℕ) : ℂ :=
  ((R bands T m * kap BB ν w r a m / U BB : ℝ) : ℂ)

lemma factorization_pos {h p : ℕ} (hp : p ∈ h.primeFactors) : 0 < h.factorization p := by
  have : p ∈ h.factorization.support := by simpa only [Nat.support_factorization] using hp
  exact Nat.pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp this)

lemma part_pos (BB : Finset ℕ) (h : ℕ) : 0 < part BB h := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

lemma prime_dvd_part (BB : Finset ℕ) {h p : ℕ} (hh : h ≠ 0) (hp : p.Prime) :
    p ∣ part BB h ↔ p ∣ h ∧ p ∈ BB := by
  constructor
  · intro hd
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q ^ h.factorization q)).mp hd
    have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hdq)
    subst q
    exact ⟨Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  · rintro ⟨hd, hb⟩
    have hpf := Nat.mem_primeFactors.mpr ⟨hp, hd, hh⟩
    exact dvd_trans (dvd_pow_self p (factorization_pos hpf).ne')
      (dvd_prod_of_mem (fun p => p ^ h.factorization p) (mem_filter.mpr ⟨hpf,hb⟩))

lemma part_primeFactors (BB : Finset ℕ) {h : ℕ} (hh : h ≠ 0) :
    (part BB h).primeFactors = h.primeFactors.filter (fun p => p ∈ BB) := by
  ext p
  constructor
  · intro hpf
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    obtain ⟨hdh,hBB⟩ := (prime_dvd_part BB hh hp).mp hd
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdh,hh⟩,hBB⟩
  · intro hpf
    obtain ⟨hph,hBB⟩ := mem_filter.mp hpf
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hph
    exact Nat.mem_primeFactors.mpr ⟨hp,(prime_dvd_part BB hh hp).mpr ⟨hd,hBB⟩,(part_pos BB h).ne'⟩

lemma rho_bounds {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (h : ℕ) :
    0 ≤ R bands T h ∧ R bands T h ≤ 1 := by
  have hf : ∀ i : Fin N, 0 ≤ (1 + (Amp.omega bands i h : ℚ))⁻¹ ∧
      (1 + (Amp.omega bands i h : ℚ))⁻¹ ≤ 1 := by
    intro i
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℚ) (Amp.omega bands i h); linarith)
  have hg : ∀ j : Fin N, 0 ≤ (if Amp.omega bands j h = 0 then (1 : ℚ) else 0) ∧
      (if Amp.omega bands j h = 0 then (1 : ℚ) else 0) ≤ 1 := by intro j; split_ifs <;> norm_num
  have h1 : 0 ≤ Amp.rho bands T h := mul_nonneg
    (prod_nonneg (fun i _ => (hf i).1)) (prod_nonneg (fun j _ => (hg j).1))
  have h2 : Amp.rho bands T h ≤ 1 := by
    exact mul_le_one₀ (prod_le_one₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2))
      (prod_nonneg (fun j _ => (hg j).1)) (prod_le_one₀ (fun j _ => (hg j).1) (fun j _ => (hg j).2))
  dsimp only [R]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma rho_part {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N)) (BB : Finset ℕ)
    (hbands : ∀ i p, p ∈ bands i → p.Prime ∧ p ∈ BB) {h : ℕ} (hh : h ≠ 0) :
    R bands T (part BB h) = R bands T h := by
  have homega : ∀ i, Amp.omega bands i (part BB h) = Amp.omega bands i h := by
    intro i
    unfold Amp.omega
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hpb, hd⟩
      exact ⟨hpb, ((prime_dvd_part BB hh (hbands i p hpb).1).mp hd).1⟩
    · rintro ⟨hpb, hd⟩
      exact ⟨hpb, (prime_dvd_part BB hh (hbands i p hpb).1).mpr ⟨hd, (hbands i p hpb).2⟩⟩
  simp only [R, Amp.rho, homega]

lemma ratio_one_le {p : ℕ} (hp : (3 : ℝ) ≤ p) : 1 ≤ ((p : ℝ)-1)/((p : ℝ)-2) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma U_one_le (BB : Finset ℕ) (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p) : 1 ≤ U BB :=
  one_le_prod₀ (fun p hp => ratio_one_le (hBB p hp))

lemma kap_bounds (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a m : ℕ)
    (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p) : 1 ≤ kap BB ν w r a m ∧ kap BB ν w r a m ≤ U BB := by
  constructor
  · apply one_le_prod₀
    intro p hp
    exact ratio_one_le (hBB p (mem_filter.mp hp).2.1)
  · apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp; exact (mem_filter.mp hp).2.1
    · intro p hp; exact zero_le_one.trans (ratio_one_le (hBB p (mem_filter.mp hp).2.1))
    · intro p hp _; exact ratio_one_le (hBB p hp)

lemma u_bound {N : ℕ} (bands : Fin N → Finset ℕ) (T : Finset (Fin N))
    (BB : Finset ℕ) (ν : ℤ) (w : ℝ) (r a : ℕ) (hBB : ∀ p ∈ BB, (3 : ℝ) ≤ p) :
    ∀ m : ℕ, ‖u bands T BB ν w r a m‖ ≤ 1 := by
  intro m
  have hR := rho_bounds bands T m
  have hK := kap_bounds BB ν w r a m hBB
  have hU : 0 < U BB := lt_of_lt_of_le zero_lt_one (U_one_le BB hBB)
  simp only [u, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hR.1 (zero_le_one.trans hK.1)) hU.le)]
  rw [div_le_one hU]
  exact (mul_le_of_le_one_left (zero_le_one.trans hK.1) hR.2).trans hK.2

lemma gr_bounds (ν : ℤ) (w : ℝ) (r : ℕ) : 0 ≤ SqPlan.Gr ν w r 1 ∧ SqPlan.Gr ν w r 1 ≤ 1 := by
  have hf : ∀ p ∈ (Icc 1 ⌊w⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Cof2Plan.M0 1 ν * r * 1),
      0 ≤ (1 - 1/((p : ℝ)-1)) ∧ (1 - 1/((p : ℝ)-1)) ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
    have hr : 1/((p : ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hr0 : 0 ≤ 1/((p : ℝ)-1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by linarith, by linarith⟩
  exact ⟨prod_nonneg (fun p hp => (hf p hp).1), prod_le_one₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)⟩

lemma admissible {ν : ℤ} {w : ℝ} {r : ℕ} (hr : 2 ≤ r) (hP : Cof2Plan.Pfr 1 ν w r)
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) : Sq.Admissible ψ := by
  have h2 : ¬ 2 ∣ r := by
    intro hd
    have heq := Nat.eq_one_of_dvd_coprimes hP.2.1 hd (show 2 ∣ Cof2Plan.M0 1 ν by simp [Cof2Plan.M0])
    norm_num at heq
  change ψ.conductor ≠ 1 ∧ ψ.conductor ≠ 4
  change ψ.conductor = r at hψ
  rw [hψ]
  constructor
  · omega
  · intro h; subst r; norm_num at h2

lemma b_two_mul (m : ℕ) : Sq.b (2*m) = Sq.b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  have hiff : Sq.IsTwoSq (2*m) ↔ Sq.IsTwoSq m := by
    rw [OwnerSqPins.isTwoSq_iff, OwnerSqPins.isTwoSq_iff]
    have hm0 : m ≠ 0 := hm.ne'
    constructor
    · intro H q hq h3
      have hqp := Nat.prime_of_mem_primeFactors hq
      haveI : Fact q.Prime := ⟨hqp⟩
      have hq2 : ¬ q ∣ 2 := by
        intro hd
        have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd
        omega
      have hq' : q ∈ (2*m).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hqp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2, by positivity⟩
      have he := H q hq' h3
      simpa only [padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) hm0, padicValNat.eq_zero_of_not_dvd hq2, zero_add] using he
    · intro H q hq h3
      have hqp := Nat.prime_of_mem_primeFactors hq
      haveI : Fact q.Prime := ⟨hqp⟩
      have hq2 : ¬ q ∣ 2 := by
        intro hd
        have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd
        omega
      have hqm : q ∣ m := (hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)).resolve_left hq2
      have he := H q (Nat.mem_primeFactors.mpr ⟨hqp,hqm,hm0⟩) h3
      simpa only [padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) hm0, padicValNat.eq_zero_of_not_dvd hq2, zero_add] using he
  simp only [Sq.b, hiff]

end SqMarked1434
