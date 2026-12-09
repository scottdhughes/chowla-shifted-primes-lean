import SieveL1543Geom
import ModuliSieveCore
import ModuliSieveCombine

/-! unit, part 2: the sieve for ONE `(h, a')` (steps (4), (6), (7)), weight one, remainder by the
two-height Bombieri-Vinogradov sum. Finite statements only; every analytic input is a hypothesis.
Patterns from the pack's `ModuliSieveCore/Density/Support/Proof` (old start, weight `log p`, `APIn`). -/

namespace SieveL1543Core
open Finset Filter ModuliPlan ModuliLowPlan SieveL1543Geom

/-- The primes `p ∈ (P, P']` with `p ≡ r (mod d)`: a difference of two `piAP`. -/
lemma count_class (d r : ℕ) {P P' : ℝ} (hP : 0 ≤ P) (hPP : P ≤ P') :
    ((((ModuliAuxSieve.intervalPrimes P P').filter (fun p => p % d = r % d)).card : ℝ)) =
      BV.piAP d r P' - BV.piAP d r P := by
  have hs := ModuliAuxSieve.interval_sum_sub (fun p : ℕ => p.Prime ∧ p % d = r % d)
    (fun _ => (1 : ℝ)) P P' hP hPP
  simpa only [BV.piAP, ModuliAuxSieve.intervalPrimes, Finset.filter_filter,
    and_assoc, and_left_comm, and_comm, Finset.sum_const, nsmul_eq_mul, mul_one] using hs

lemma card_interval {P P' : ℝ} (hP : 0 ≤ P) (hPP : P ≤ P') :
    (((ModuliAuxSieve.intervalPrimes P P').card : ℝ)) = BV.piAP 1 1 P' - BV.piAP 1 1 P := by
  have h := count_class 1 1 hP hPP
  rwa [Finset.filter_true_of_mem (fun p _ => by rw [Nat.mod_one, Nat.mod_one])] at h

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

lemma shifted_odd_of_odd (ν : ℤ) (h a p : ℕ)
    (hpar : Odd ((h : ℤ)+ν)) (ha : Odd (a : ℤ)) (hp : Odd (p : ℤ)) :
    Odd (shifted ν h a p) := by
  have hap : Odd ((a : ℤ)*(p : ℤ)) := ha.mul hp
  obtain ⟨t,ht⟩ := hap
  obtain ⟨u,hu⟩ := hpar
  refine ⟨t*(h : ℤ)+u-ν,?_⟩
  simp only [shifted, Nat.cast_mul]
  nlinarith

lemma odd_of_not_two_dvd {n : ℕ} (hn : ¬ 2 ∣ n) : Odd (n : ℤ) := by
  rw [Int.odd_iff]
  have h0 := Nat.mod_two_eq_zero_or_one n
  have h1 : n % 2 ≠ 0 := fun he => hn (Nat.dvd_of_mod_eq_zero he)
  have hmod : n % 2 = 1 := by omega
  exact_mod_cast hmod

/-- A prime of zero density divides no element of the sifted set. -/
lemma excluded_prime {ν : ℤ} {h a p q : ℕ}
    (hcop : Nat.Coprime h ν.natAbs) (hpar : Odd ((h : ℤ) + ν))
    (hq : q.Prime) (hqa : ¬ q ∣ a) (hqp : ¬ q ∣ p)
    (hbad : q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν) :
    ¬ (q : ℤ) ∣ shifted ν h a p := by
  rcases hbad with he | hqh | hqn
  · subst he
    have ho := shifted_odd_of_odd ν h a p hpar (odd_of_not_two_dvd hqa) (odd_of_not_two_dvd hqp)
    rw [Int.odd_iff] at ho
    intro hd
    have : shifted ν h a p % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  · exact ModuliAuxSieve.not_dvd_shift_of_dvd_h _ _ _ _ ν hcop hqh hq.ne_one
  · by_cases hqh : q ∣ h
    · exact ModuliAuxSieve.not_dvd_shift_of_dvd_h _ _ _ _ ν hcop hqh hq.ne_one
    · exact ModuliAuxSieve.not_dvd_shift_of_dvd_nu _ _ _ _ ν hq hqn hqh
        (fun he => (hq.dvd_mul.mp he).elim hqa hqp)

lemma last_shift_pos {ν : ℤ} {N : ℕ} {F x : ℝ} {h a p : ℕ}
    (hx : 0 ≤ x) (hp : p ∈ lastPrimesL ν N F x h a) : 0 < shifted ν h a p := by
  have ht := (Finset.mem_filter.mp hp).2.1
  have : (0 : ℝ) < (shifted ν h a p : ℝ) := lt_of_le_of_lt hx ht
  exact_mod_cast this

/-- The sifted set: the integers `a' p h - ν`, `p ∈ lastPrimesL`. -/
noncomputable def siftA (ν : ℤ) (N : ℕ) (F x : ℝ) (h a : ℕ) : Finset ℕ :=
  (lastPrimesL ν N F x h a).image fun p => (shifted ν h a p).toNat

/-- Weight one on each `p` (summed over the fiber, so no injectivity is needed). -/
noncomputable def siftW (ν : ℤ) (N : ℕ) (F x : ℝ) (h a : ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ lastPrimesL ν N F x h a, if (shifted ν h a p).toNat = n then (1 : ℝ) else 0

lemma siftW_nonneg (ν : ℤ) (N : ℕ) (F x : ℝ) (h a n : ℕ) : 0 ≤ siftW ν N F x h a n :=
  ModuliAuxSieve.fiberWeight_nonneg _ _ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) n

lemma Ad_eq (ν : ℤ) (N : ℕ) (F x : ℝ) (h a d : ℕ) :
    FundLemma.Ad (siftA ν N F x h a) (siftW ν N F x h a) d =
      (((lastPrimesL ν N F x h a).filter (fun p => d ∣ (shifted ν h a p).toNat)).card : ℝ) := by
  have he := ModuliAuxSieve.Ad_image_fiber (lastPrimesL ν N F x h a)
    (fun p => (shifted ν h a p).toNat) (fun _ => (1 : ℝ)) d
  unfold siftA siftW
  rw [he]
  simp

/-- The model count is `c_W` times the sifted count. -/
lemma sliceModel_eq (ν : ℤ) (N : ℕ) (B F x : ℝ) (h a : ℕ) (hW : 0 ≤ W B x)
    (hpos : ∀ p ∈ lastPrimesL ν N F x h a, 0 < shifted ν h a p) :
    sliceModelL ν N B F x h a =
      cW B x * FundLemma.S (siftA ν N F x h a) (siftW ν N F x h a) (z B x) := by
  classical
  have he := ModuliAuxSieve.S_image_fiber (lastPrimesL ν N F x h a)
    (fun p => (shifted ν h a p).toNat) (fun _ => (1 : ℝ)) (z B x)
  unfold siftA siftW
  rw [he, Finset.sum_filter, Finset.mul_sum]
  unfold sliceModelL
  apply Finset.sum_congr rfl
  intro p hp
  have hn : (shifted ν h a p).toNat ≠ 0 := by
    have ht := hpos p hp
    omega
  have hr := ModuliSieveCore.rough_iff B x hW _ hn
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ) / ((q : ℝ) - 1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [hr]

/-- The good moduli: no prime factor of zero density. -/
def goodD (h : ℕ) (ν : ℤ) (d : ℕ) : Prop := ∀ q ∈ d.primeFactors, ¬ (q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν)

/-- The remainder of the sieve for one `(h, a')`, from the two-height Bombieri-Vinogradov bound at the height
`P' = y2` (as a hypothesis, in the form of n16's `BVIn_two_heights_level`). -/
theorem rem_bound {B2 K2 : ℝ}
    (hBV : ∀ x : ℝ, 2 ≤ x → ∀ D : ℝ, D ≤ Real.sqrt x / Real.log x ^ B2 →
      ∀ S : Finset ℕ, (∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) < D) →
      ∀ r : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (r q) q) →
      ∀ P : ℝ, 0 ≤ P → P ≤ x →
      ∑ q ∈ S, |(BV.piAP q (r q) x - BV.piAP q (r q) P) -
        (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ)| ≤
          2*K2*x / Real.log x ^ (3 : ℝ))
    {ν : ℤ} {N : ℕ} {F x : ℝ} {h a : ℕ} {zz D : ℝ}
    (hs : SliceL ν N F x h a) (hh : 0 < h)
    (hcop : Nat.Coprime h ν.natAbs) (hpar : Odd ((h : ℤ) + ν)) (hx : 0 ≤ x)
    (ha_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < zz → ¬ q ∣ a)
    (hp_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < zz → ∀ p ∈ lastPrimesL ν N F x h a, ¬ q ∣ p)
    (hlev : D ≤ Real.sqrt (y2 ν h a x) / Real.log (y2 ν h a x) ^ B2) :
    FundLemma.Rem (siftA ν N F x h a) (siftW ν N F x h a)
        ((lastPrimesL ν N F x h a).card : ℝ) (density h ν) zz D ≤
      2 * K2 * y2 ν h a x / Real.log (y2 ν h a x) ^ (3 : ℝ) := by
  classical
  obtain ⟨ha, hy1, -, -, -, -, -, hmem⟩ := hs
  have hy12 : y1 ν h a x ≤ y2 ν h a x := y1_le_y2 ν ha hh hx
  have hy1' : 0 ≤ y1 ν h a x := by linarith
  have hy2 : 2 ≤ y2 ν h a x := hy1.trans hy12
  have hP : lastPrimesL ν N F x h a =
      ModuliAuxSieve.intervalPrimes (y1 ν h a x) (y2 ν h a x) := by
    ext p
    rw [hmem p, ModuliAuxSieve.mem_intervalPrimes _ _ (by linarith) p]
  have hXeq : (((lastPrimesL ν N F x h a).card : ℝ)) =
      BV.piAP 1 1 (y2 ν h a x) - BV.piAP 1 1 (y1 ν h a x) := by
    rw [hP]; exact card_interval hy1' hy12
  have hlvl : ∀ d ∈ FundLemma.lvl zz D,
      Squarefree d ∧ (d : ℝ) < D ∧ ∀ q ∈ d.primeFactors, (q : ℝ) < zz := by
    intro d hd
    have h1 := Finset.mem_filter.mp hd
    exact ⟨h1.2.1, Nat.lt_ceil.mp (Finset.mem_range.mp h1.1), h1.2.2⟩
  let S : Finset ℕ := (FundLemma.lvl zz D).filter (goodD h ν)
  have hcls : ∀ d : ℕ, ∃ r : ℕ, d ∈ S → (Nat.Coprime r d ∧
      FundLemma.Ad (siftA ν N F x h a) (siftW ν N F x h a) d =
        BV.piAP d r (y2 ν h a x) - BV.piAP d r (y1 ν h a x)) := by
    intro d
    by_cases hd : d ∈ S
    · have hd' := Finset.mem_filter.mp hd
      obtain ⟨hsq, -, hqz⟩ := hlvl d hd'.1
      have hd0 : d ≠ 0 := hsq.ne_zero
      obtain ⟨hc1, hc2⟩ := good_coprime hd0 hd'.2
        (fun q hq => ha_avoid q (Nat.prime_of_mem_primeFactors hq) (hqz q hq))
      obtain ⟨r, -, hrc, hres⟩ :=
        ModuliAuxSieve.exists_residue a h d ν (Nat.pos_of_ne_zero hd0) hc1 hc2
      refine ⟨r, fun _ => ⟨hrc, ?_⟩⟩
      have hf : (lastPrimesL ν N F x h a).filter (fun p => d ∣ (shifted ν h a p).toNat) =
          (lastPrimesL ν N F x h a).filter (fun p => p % d = r % d) := by
        apply Finset.filter_congr
        intro p hp
        rw [ModuliAuxSieve.dvd_toNat_iff d _ (last_shift_pos hx hp).le]
        exact hres p
      rw [Ad_eq, hf, hP]
      exact count_class d r hy1' hy12
    · exact ⟨1, fun h' => absurd h' hd⟩
  choose r hr using hcls
  have hterm : ∀ d ∈ FundLemma.lvl zz D,
      |FundLemma.Ad (siftA ν N F x h a) (siftW ν N F x h a) d -
        (((lastPrimesL ν N F x h a).card : ℝ)) * FundLemma.gm (density h ν) d| ≤
      if goodD h ν d then
        |(BV.piAP d (r d) (y2 ν h a x) - BV.piAP d (r d) (y1 ν h a x)) -
          (BV.piAP 1 1 (y2 ν h a x) - BV.piAP 1 1 (y1 ν h a x)) / (d.totient : ℝ)|
      else 0 := by
    intro d hd
    obtain ⟨hsq, -, hqz⟩ := hlvl d hd
    by_cases hg : goodD h ν d
    · rw [if_pos hg]
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, hg⟩
      obtain ⟨-, hAd⟩ := hr d hdS
      rw [hAd, gm_good hsq hg, hXeq, mul_one_div]
    · rw [if_neg hg]
      have hb : ∃ q ∈ d.primeFactors, (q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν) := by
        by_contra hne
        exact hg (fun q hq hbq => hne ⟨q, hq, hbq⟩)
      obtain ⟨q, hq, hbad⟩ := hb
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqzz := hqz q hq
      rw [gm_zero_of_bad hq hbad, Ad_eq]
      have hempty : (lastPrimesL ν N F x h a).filter
          (fun p => d ∣ (shifted ν h a p).toNat) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp hdp
        have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
        have hzd : (d : ℤ) ∣ shifted ν h a p :=
          (ModuliAuxSieve.dvd_toNat_iff d _ (last_shift_pos hx hp).le).mp hdp
        exact excluded_prime hcop hpar hqprime (ha_avoid q hqprime hqzz)
          (hp_avoid q hqprime hqzz p hp) hbad ((Int.natCast_dvd_natCast.mpr hqd).trans hzd)
      rw [hempty]
      simp
  have hSlev : ∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) < D := by
    intro q hq
    obtain ⟨hsq, hqD, -⟩ := hlvl q (Finset.mem_filter.mp hq).1
    exact ⟨Nat.one_le_iff_ne_zero.mpr hsq.ne_zero, hqD⟩
  have hrc : ∀ q ∈ S, Nat.Coprime (r q) q := fun q hq => (hr q hq).1
  unfold FundLemma.Rem
  calc _ ≤ ∑ d ∈ FundLemma.lvl zz D, (if goodD h ν d then
        |(BV.piAP d (r d) (y2 ν h a x) - BV.piAP d (r d) (y1 ν h a x)) -
          (BV.piAP 1 1 (y2 ν h a x) - BV.piAP 1 1 (y1 ν h a x)) / (d.totient : ℝ)|
      else 0) := Finset.sum_le_sum hterm
    _ = ∑ d ∈ S, |(BV.piAP d (r d) (y2 ν h a x) - BV.piAP d (r d) (y1 ν h a x)) -
          (BV.piAP 1 1 (y2 ν h a x) - BV.piAP 1 1 (y1 ν h a x)) / (d.totient : ℝ)| := by
      rw [Finset.sum_filter]
    _ ≤ _ := hBV (y2 ν h a x) hy2 D hlev S hSlev r hrc (y1 ν h a x) hy1' hy12

/-- The sieve for one `(h, a')`: the lower bound of the fundamental lemma at level `z^s`, the remainder by the
two-height Bombieri-Vinogradov bound, and `c_W V(z) ≥ 1`. -/
theorem sieve_one (hLower : FundLemma.Lower) {Ks : ℝ} (hKs : 1 ≤ Ks)
    (hDim : ∀ (h : ℕ) (ν : ℤ) (z0 : ℝ), 2 ≤ z0 → FundLemma.Dim (density h ν) 1 Ks z0)
    {B2 K2 : ℝ}
    (hBV : ∀ x : ℝ, 2 ≤ x → ∀ D : ℝ, D ≤ Real.sqrt x / Real.log x ^ B2 →
      ∀ S : Finset ℕ, (∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) < D) →
      ∀ r : ℕ → ℕ, (∀ q ∈ S, Nat.Coprime (r q) q) →
      ∀ P : ℝ, 0 ≤ P → P ≤ x →
      ∑ q ∈ S, |(BV.piAP q (r q) x - BV.piAP q (r q) P) -
        (BV.piAP 1 1 x - BV.piAP 1 1 P) / (q.totient : ℝ)| ≤
          2*K2*x / Real.log x ^ (3 : ℝ))
    {ν : ℤ} {N : ℕ} {B F x : ℝ} {h a : ℕ}
    (hs : SliceL ν N F x h a) (hh : 0 < h)
    (hcop : Nat.Coprime h ν.natAbs) (hpar : Odd ((h : ℤ) + ν)) (hx : 0 ≤ x)
    (hW : 2 ≤ W B x)
    (ha_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < (z B x : ℝ) → ¬ q ∣ a)
    (hp_avoid : ∀ q : ℕ, q.Prime → (q : ℝ) < (z B x : ℝ) →
      ∀ p ∈ lastPrimesL ν N F x h a, ¬ q ∣ p)
    (hlev : sieveD Ks B x ≤ Real.sqrt (y2 ν h a x) / Real.log (y2 ν h a x) ^ B2) :
    ((lastPrimesL ν N F x h a).card : ℝ) / 2 -
        (2 * K2) * cW B x * y2 ν h a x / Real.log (y2 ν h a x) ^ 3 ≤
      sliceModelL ν N B F x h a := by
  have hz : 2 ≤ (z B x : ℝ) := by
    have h1 := Nat.lt_floor_add_one (W B x)
    unfold z; push_cast; linarith
  have hX : 0 ≤ (((lastPrimesL ν N F x h a).card : ℝ)) := Nat.cast_nonneg _
  have hRem := rem_bound (zz := (z B x : ℝ)) (D := sieveD Ks B x) hBV hs hh hcop hpar hx
    ha_avoid hp_avoid hlev
  have hLow := ModuliSieveCore.lower_half hLower hKs hz (density h ν)
    (fun q hq => ModuliSieveCore.density_admissible h ν ((ModuliAux.mem_primesLT_iff _ q).mp hq).1)
    (hDim h ν (z B x) hz) (siftA ν N F x h a) (siftW ν N F x h a)
    (((lastPrimesL ν N F x h a).card : ℝ))
    (fun n _ => siftW_nonneg ν N F x h a n) hX
  have hmodel := sliceModel_eq ν N B F x h a (by linarith) (fun p hp => last_shift_pos hx hp)
  have hc := ModuliSieveCore.cW_nonneg B x
  have hV := ModuliSieveCore.cW_mul_V B x hW h ν
  have hfinal := ModuliSieveCombine.combine _ _ _ _ _ _ hc hX hV hLow hRem
  have h3 : Real.log (y2 ν h a x) ^ (3 : ℝ) = Real.log (y2 ν h a x) ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (y2 ν h a x)) 3
  rw [h3] at hfinal
  rw [hmodel]
  calc _ = ((lastPrimesL ν N F x h a).card : ℝ) / 2 -
        cW B x * (2 * K2 * y2 ν h a x / Real.log (y2 ν h a x) ^ 3) := by ring
    _ ≤ _ := hfinal

end SieveL1543Core
