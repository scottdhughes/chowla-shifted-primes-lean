import Par2Square1565

namespace Par2SmallSquare1565
open Finset Filter Par2Square1565

def Good (ν : ℤ) (d : ℕ) : Prop := ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν

lemma lvl_facts {z D : ℝ} {d : ℕ} (hd : d ∈ FundLemma.lvl z D) :
    Squarefree d ∧ (d : ℝ) < D ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z := by
  exact ⟨(mem_filter.mp hd).2.1,
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2.2⟩

lemma lvl_coprime {Z D : ℝ} (hZ : 0 ≤ Z) {d q : ℕ}
    (hd : d ∈ FundLemma.lvl (ModuliAux.cutoff Z) D) (hq : q.Prime) (hqZ : Z < q) :
    Nat.Coprime d q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hqd
  have hh := (lvl_facts hd).2.2 q
    (Nat.mem_primeFactors.mpr ⟨hq,hqd,(lvl_facts hd).1.ne_zero⟩)
  have hqf : q < ⌊Z⌋₊+1 := by
    dsimp only [ModuliAux.cutoff] at hh
    exact_mod_cast hh
  have hqfloor : (q : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast (by omega : q ≤ ⌊Z⌋₊)
  have hqle : (q : ℝ) ≤ Z := hqfloor.trans (Nat.floor_le hZ)
  exact (not_le_of_gt hqZ) hqle

lemma bad_term {ν : ℤ} (hν : ν ≠ 0) (x : ℝ) (q d : ℕ) (hbad : ¬ Good ν d) :
    FundLemma.Ad (squareA ν x q) (squareW ν x q) d = 0 ∧
      FundLemma.gm (density ν) d = 0 := by
  classical
  obtain ⟨p,hpd,hpn⟩ : ∃ p ∈ d.primeFactors, (p : ℤ) ∣ ν := by
    simpa only [Good, not_forall, not_not, exists_prop] using hbad
  have hgm : FundLemma.gm (density ν) d = 0 := by
    apply prod_eq_zero hpd
    simp [density,hpn]
  refine ⟨?_,hgm⟩
  rw [squareAd_raw]
  have hempty : (squarePrimes ν x q).filter (fun a => d ∣ shift ν a) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro a ha hda
    exact excluded_prime hν (mem_filter.mp ha).1 (Nat.prime_of_mem_primeFactors hpd) hpn
      ((Nat.dvd_of_mem_primeFactors hpd).trans hda)
  rw [hempty]
  simp

/-- The total of all small-square sieve remainders uses BV exactly once. -/
theorem total_remainder (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ ν : ℤ, ν ≠ 0 → ∀ x : ℝ, 2 ≤ x → (ν.natAbs : ℝ) ≤ x →
    ∀ Z D H : ℝ, 0 ≤ Z → 0 ≤ D → 0 ≤ H →
      D*H^2 ≤ Real.sqrt x / Real.log x^B →
    ∀ S : Finset ℕ,
      (∀ q ∈ S, q.Prime ∧ Z < (q : ℝ) ∧ (q : ℝ) ≤ H ∧ ¬ (q : ℤ) ∣ ν) →
    (∑ q ∈ S, FundLemma.Rem (squareA ν x q) (squareW ν x q)
      ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z) D) ≤
        2*K*x / Real.log x^(3 : ℝ) := by
  classical
  obtain ⟨B,hB,K,hK,hbv⟩ := bv_square_moduli hBV
  refine ⟨B,hB,K,hK,?_⟩
  intro ν hν x hx hnx Z D H hZ hD hH hlev S hS
  let T := (FundLemma.lvl (ModuliAux.cutoff Z) D).filter (Good ν)
  let U := (S.product T).image (fun a : ℕ × ℕ => a.2*a.1^2)
  have hT : ∀ d ∈ T, Squarefree d ∧ (d : ℝ) < D := by
    intro d hd
    have hh := lvl_facts (mem_filter.mp hd).1
    exact ⟨hh.1,hh.2.1⟩
  have hcop : ∀ m ∈ U, 0 < m ∧ Nat.Coprime m (-ν).natAbs := by
    intro m hm
    obtain ⟨⟨q,d⟩,hqd,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,hd⟩ := mem_product.mp hqd
    have hqprime := (hS q hq).1
    have hdpos := Nat.pos_of_ne_zero (hT d hd).1.ne_zero
    refine ⟨mul_pos hdpos (pow_pos hqprime.pos 2),?_⟩
    rw [Int.natAbs_neg]
    exact (good_coprime (hT d hd).1.ne_zero (mem_filter.mp hd).2).mul_left
      (SharpSquare1552.square_coprime hqprime (hS q hq).2.2.2)
  obtain ⟨r,hr⟩ := SharpSquare1552.shift_residues (-ν) U hcop
  have hmem : ∀ q ∈ S, ∀ d ∈ T, d*q^2 ∈ U := by
    intro q hq d hd
    exact mem_image.mpr ⟨(q,d),mem_product.mpr ⟨hq,hd⟩,rfl⟩
  have hterm : ∀ q ∈ S, FundLemma.Rem (squareA ν x q) (squareW ν x q)
      ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z) D =
      ∑ d ∈ T, |(BV.piAP (d*q^2) (r (d*q^2)) x -
        BV.piAP (d*q^2) (r (d*q^2)) (ν.natAbs : ℝ)) -
        (BV.piAP 1 1 x - BV.piAP 1 1 (ν.natAbs : ℝ))/((d*q^2).totient : ℝ)| := by
    intro q hq
    unfold FundLemma.Rem
    dsimp only [T]
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases hg : Good ν d
    · rw [if_pos hg]
      apply congrArg abs
      apply square_remainder_term hnx (hS q hq).1 (lvl_facts hd).1
        (lvl_coprime hZ hd (hS q hq).1 (hS q hq).2.1) hg
      intro p
      simpa only [sub_neg_eq_add] using (hr (d*q^2) (hmem q hq d (mem_filter.mpr ⟨hd,hg⟩))).2 p
    · rw [if_neg hg,(bad_term hν x q d hg).1,(bad_term hν x q d hg).2]
      simp
  have heq := sum_congr rfl hterm
  rw [heq]
  have hb := hbv x hx D H hD hH hlev S T
    (fun q hq => ⟨(hS q hq).1,(hS q hq).2.2.1⟩) hT r
    (fun q hq d hd => (hr (d*q^2) (hmem q hq d hd)).1)
    (ν.natAbs : ℝ) (Nat.cast_nonneg _) hnx
  simpa only [Int.natAbs_neg] using hb

open Classical in
noncomputable def squareRough (ν : ℤ) (x Z : ℝ) (q : ℕ) : Finset ℕ :=
  (squarePrimes ν x q).filter fun p => Par2.Rough Z (shift ν p)

lemma rough_iff (Z : ℝ) (hZ : 0 ≤ Z) (n : ℕ) (hn : n ≠ 0) :
    Par2.Rough Z n ↔ ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff Z), ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hh := (ModuliAux.mem_primesLT_cutoff Z hZ p).mp hp
    exact not_lt_of_ge hh.2 (h p (Nat.mem_primeFactors.mpr ⟨hh.1,hpn,hn⟩))
  · intro h p hp
    have hh := Nat.mem_primeFactors.mp hp
    by_contra he
    exact h p ((ModuliAux.mem_primesLT_cutoff Z hZ p).mpr
      ⟨hh.1,le_of_not_gt he⟩) hh.2.1

lemma squareS_eq (ν : ℤ) (x Z : ℝ) (hZ : 0 ≤ Z) (q : ℕ) :
    FundLemma.S (squareA ν x q) (squareW ν x q) (ModuliAux.cutoff Z) =
      ((squareRough ν x Z q).card : ℝ) := by
  classical
  have hh := ModuliAuxSieve.S_image_fiber (squarePrimes ν x q) (shift ν)
    (fun _ => (1 : ℝ)) (ModuliAux.cutoff Z)
  unfold squareA squareW
  rw [hh]
  have hf : (squarePrimes ν x q).filter
      (fun p => ∀ r ∈ FundLemma.primesLT (ModuliAux.cutoff Z), ¬ r ∣ shift ν p) =
      squareRough ν x Z q := by
    apply filter_congr
    intro p hp
    exact (rough_iff Z hZ _ (by
      have hh := (shift_bounds (mem_filter.mp hp).1).1
      omega)).symm
  rw [hf]
  simp

/-- A finite assembly: any bound on the total remainder can be consumed. -/
theorem finite_small (hUpper : FundLemma.Upper) {ν : ℤ} (he : Even ν)
    {x Z Ks E : ℝ} (hZ : 2 ≤ Z) (hKs : 1 ≤ Ks)
    (hdim : FundLemma.Dim (density ν) 1 Ks (ModuliAux.cutoff Z))
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ Z < (q : ℝ))
    (hRem : (∑ q ∈ S, FundLemma.Rem (squareA ν x q) (squareW ν x q)
      ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z)
      (ModuliAux.cutoff Z^(11+10*Real.log Ks))) ≤ E) :
    (∑ q ∈ S, ((squareRough ν x Z q).card : ℝ)) ≤
      (5/12 : ℝ)*(1+Real.exp (-2))*(PP ν x).card*
        FundLemma.V (density ν) (ModuliAux.cutoff Z) + E := by
  classical
  have hZ0 : 0 ≤ Z := by linarith
  have hz : 2 ≤ ModuliAux.cutoff Z := by
    have := Nat.lt_floor_add_one Z
    have ht : Z < ModuliAux.cutoff Z := by
      simpa only [ModuliAux.cutoff, Nat.cast_add, Nat.cast_one] using this
    exact hZ.trans ht.le
  have hg : ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff Z),
      0 ≤ density ν p ∧ density ν p < 1 := by
    intro p hp
    exact density_admissible he (mem_filter.mp hp).2
  have hV : 0 ≤ FundLemma.V (density ν) (ModuliAux.cutoff Z) :=
    prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le
  have hq3 : ∀ q ∈ S, 3 ≤ q := by
    intro q hq
    have hh : (2 : ℝ) < q := hZ.trans_lt (hS q hq).2
    have : 2 < q := by exact_mod_cast hh
    omega
  have hb : ∀ q ∈ S, ((squareRough ν x Z q).card : ℝ) ≤
      ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) *
        FundLemma.V (density ν) (ModuliAux.cutoff Z)*(1+Real.exp (-2)) +
      FundLemma.Rem (squareA ν x q) (squareW ν x q)
        ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z)
        (ModuliAux.cutoff Z^(11+10*Real.log Ks)) := by
    intro q hq
    rw [← squareS_eq ν x Z hZ0 q]
    apply upper_sieve hUpper hKs hz (density ν) hg hdim
      (squareA ν x q) (squareW ν x q) _ (fun n _ => squareW_nonneg ν x q n)
    apply div_nonneg (Nat.cast_nonneg _)
    have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3 q hq
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hr := odd_prime_reciprocal_le S (fun q hq => ⟨(hS q hq).1,hq3 q hq⟩)
  have hfactor : 0 ≤ (PP ν x).card *
      FundLemma.V (density ν) (ModuliAux.cutoff Z)*(1+Real.exp (-2)) := by positivity
  calc
    _ ≤ ∑ q ∈ S, (((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) *
        FundLemma.V (density ν) (ModuliAux.cutoff Z)*(1+Real.exp (-2)) +
      FundLemma.Rem (squareA ν x q) (squareW ν x q)
        ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z)
        (ModuliAux.cutoff Z^(11+10*Real.log Ks))) := sum_le_sum hb
    _ = (PP ν x).card*FundLemma.V (density ν) (ModuliAux.cutoff Z)*(1+Real.exp (-2)) *
        (∑ q ∈ S, (1 : ℝ)/((q : ℝ)*((q : ℝ)-1))) +
      ∑ q ∈ S, FundLemma.Rem (squareA ν x q) (squareW ν x q)
        ((PP ν x).card / ((q : ℝ)*((q : ℝ)-1))) (density ν) (ModuliAux.cutoff Z)
        (ModuliAux.cutoff Z^(11+10*Real.log Ks)) := by
      rw [sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hr hfactor
      nlinarith

end Par2SmallSquare1565
