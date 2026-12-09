import SharpSquare1552
import SharpRough1554Cert
import ModuliAuxClassical
import ModuliAuxDimension
import ModuliSieveCombine
import ModuliModelAnalytic1506

/-! Plan-free sieve half of intermediate (iii), unit. -/
namespace SharpRough1554
open Finset Filter SharpSquare1552

noncomputable def density (ν : ℤ) (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ ν then 0 else 1 / ((p : ℝ)-1)

noncomputable def rough (ν : ℤ) (x w : ℝ) : Finset ℕ :=
  (Q ν x).filter fun q => ∀ p ∈ (shift ν q).primeFactors, w < (p : ℝ)

noncomputable def siftA (ν : ℤ) (x : ℝ) : Finset ℕ := (Q ν x).image (shift ν)
noncomputable def siftW (ν : ℤ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q ν x, if shift ν q = n then (1 : ℝ) else 0

lemma density_two {ν : ℤ} (he : Even ν) : density ν 2 = 0 := by
  have hd : (2 : ℤ) ∣ ν := even_iff_two_dvd.mp he
  simp [density, hd]

lemma density_le (ν : ℤ) {p : ℕ} (hp : 3 ≤ p) :
    density ν p ≤ 1 / ((p : ℝ)-1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold density
  split_ifs
  · exact div_nonneg zero_le_one (by linarith)
  · exact le_rfl

lemma density_admissible {ν : ℤ} (he : Even ν) {p : ℕ} (hp : p.Prime) :
    0 ≤ density ν p ∧ density ν p < 1 := by
  by_cases hp2 : p = 2
  · subst p; rw [density_two he]; norm_num
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  constructor
  · unfold density; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
  · exact (density_le ν hp3).trans_lt ((div_lt_one (by linarith)).mpr (by linarith))

lemma gm_good {ν : ℤ} {d : ℕ} (hd : Squarefree d)
    (hg : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν) :
    FundLemma.gm (density ν) d = 1 / (d.totient : ℝ) := by
  have ht : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [density, ite_eq_right (hg p hp)]
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  exact one_div _

lemma good_coprime {ν : ℤ} {d : ℕ} (hd : d ≠ 0)
    (hg : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν) : Nat.Coprime d ν.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpν
  exact hg p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) (Int.natCast_dvd.mpr hpν)

lemma siftW_nonneg (ν : ℤ) (x : ℝ) (n : ℕ) : 0 ≤ siftW ν x n :=
  ModuliAuxSieve.fiberWeight_nonneg _ _ (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) n

/-- The fiber weights are exactly one on the positive, injectively shifted set. -/
lemma siftW_one {ν : ℤ} {x : ℝ} (hlarge : (ν.natAbs : ℝ) < x/2)
    {n : ℕ} (hn : n ∈ siftA ν x) : siftW ν x n = 1 := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
  exact ModuliAuxSieve.fiberWeight_eq_of_injOn (Q ν x) (shift ν) (fun _ => (1 : ℝ))
    (shift_injective (fun q hq => (shift_bounds hlarge hq).1.le)) q hq

lemma Ad_eq (ν : ℤ) (x : ℝ) (d : ℕ) :
    FundLemma.Ad (siftA ν x) (siftW ν x) d =
      (((Q ν x).filter fun q => d ∣ shift ν q).card : ℝ) := by
  have hh := ModuliAuxSieve.Ad_image_fiber (Q ν x) (shift ν) (fun _ => (1 : ℝ)) d
  unfold siftA siftW
  rw [hh]
  simp

lemma rough_iff (w : ℝ) (hw : 0 ≤ w) (n : ℕ) (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, w < (p : ℝ)) ↔
      ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff w), ¬ p ∣ n := by
  constructor
  · intro h p hp hpn
    have hh := (ModuliAux.mem_primesLT_cutoff w hw p).mp hp
    exact not_lt_of_ge hh.2 (h p (Nat.mem_primeFactors.mpr ⟨hh.1, hpn, hn⟩))
  · intro h p hp
    have hh := Nat.mem_primeFactors.mp hp
    by_contra he
    exact h p ((ModuliAux.mem_primesLT_cutoff w hw p).mpr ⟨hh.1, le_of_not_gt he⟩) hh.2.1

lemma S_eq {ν : ℤ} {x w : ℝ} (hw : 0 ≤ w) (hlarge : (ν.natAbs : ℝ) < x/2) :
    FundLemma.S (siftA ν x) (siftW ν x) (ModuliAux.cutoff w) = (rough ν x w).card := by
  classical
  have hh := ModuliAuxSieve.S_image_fiber (Q ν x) (shift ν) (fun _ => (1 : ℝ))
    (ModuliAux.cutoff w)
  unfold siftA siftW
  rw [hh]
  have hf : (Q ν x).filter (fun n => ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff w), ¬p ∣ shift ν n) =
      rough ν x w := by
    apply filter_congr
    intro q hq
    exact (rough_iff w hw _ (by have := (shift_bounds hlarge hq).2.1; omega)).symm
  rw [hf]
  simp

/-- Exact remainder, with zero terms for moduli sharing a prime factor with the shift. -/
theorem remainder (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℤ, ν ≠ 0 → ∀ x z D : ℝ,
      (ν.natAbs : ℝ) < x/2 → 2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ) →
      0 ≤ x/2 → x/2 ≤ (⌊x⌋₊ : ℝ)+(ν : ℝ) →
      D ≤ Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B →
      FundLemma.Rem (siftA ν x) (siftW ν x) ((Q ν x).card : ℝ) (density ν) z D ≤
        2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ))/Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℝ) := by
  classical
  obtain ⟨B, hB, K, hK, hb⟩ := ModuliLowAux1533.BVIn_two_heights_level hBV
  refine ⟨B,hB,K,hK,?_⟩
  intro ν hν x z D hlarge hy hP hPy hlev
  let goodD : ℕ → Prop := fun d => ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ ν
  let T := (FundLemma.lvl z D).filter goodD
  have hlvl : ∀ d ∈ FundLemma.lvl z D, Squarefree d ∧ (d : ℝ) < D := by
    intro d hd
    exact ⟨(mem_filter.mp hd).2.1, Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hd).1)⟩
  have hT : ∀ d ∈ T, 0 < d ∧ Nat.Coprime d ν.natAbs := by
    intro d hd
    have hs := (hlvl d (mem_filter.mp hd).1).1
    exact ⟨Nat.pos_of_ne_zero hs.ne_zero, good_coprime hs.ne_zero (mem_filter.mp hd).2⟩
  obtain ⟨r, hr⟩ := shift_residues ν T hT
  have hterm : ∀ d ∈ FundLemma.lvl z D,
      |FundLemma.Ad (siftA ν x) (siftW ν x) d - (Q ν x).card * FundLemma.gm (density ν) d| =
      if goodD d then
        |(BV.piAP d (r d) ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP d (r d) (x/2)) -
          (BV.piAP 1 1 ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP 1 1 (x/2))/(d.totient : ℝ)|
      else 0 := by
    intro d hd
    by_cases hg : goodD d
    · rw [ite_eq_left hg, Ad_eq, class_count ν x d (r d)
        (fun q hq => (shift_bounds hlarge hq).1.le) hPy (hr d (mem_filter.mpr ⟨hd,hg⟩)).2,
        gm_good (hlvl d hd).1 hg, Q_card ν x hPy, mul_one_div]
    · rw [ite_eq_right hg]
      obtain ⟨p,hp,hpν⟩ : ∃ p ∈ d.primeFactors, (p : ℤ) ∣ ν := by
        simpa only [goodD, not_forall, not_not, exists_prop] using hg
      have hgm : FundLemma.gm (density ν) d = 0 := by
        apply prod_eq_zero hp
        simp [density, hpν]
      have hempty : (Q ν x).filter (fun q => d ∣ shift ν q) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro q hq hdq
        have hqd := (mem_Q ν x q).mp hq
        have habs : ν.natAbs < q := by exact_mod_cast hlarge.trans hqd.2.1
        have hpq : p ∣ shift ν q := (Nat.dvd_of_mem_primeFactors hp).trans hdq
        exact excluded_prime hν (Nat.prime_of_mem_primeFactors hp) hqd.1 habs hpν
          ((ModuliAuxSieve.dvd_toNat_iff p _ (shift_bounds hlarge hq).1.le).mp hpq)
      rw [hgm, Ad_eq, hempty]
      simp
  unfold FundLemma.Rem
  calc
    _ = ∑ d ∈ T, |(BV.piAP d (r d) ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP d (r d) (x/2)) -
        (BV.piAP 1 1 ((⌊x⌋₊ : ℝ)+(ν : ℝ)) - BV.piAP 1 1 (x/2))/(d.totient : ℝ)| := by
      rw [sum_filter]
      exact sum_congr rfl hterm
    _ ≤ _ := hb _ hy D hlev T (fun d hd => ⟨(hT d hd).1, (hlvl d (mem_filter.mp hd).1).2⟩)
      r (fun d hd => (hr d hd).1) (x/2) hP hPy

/-- Lower with a free real cutoff; the level exponent is chosen before x and w. -/
lemma lower_half (hLower : FundLemma.Lower) {K z : ℝ} (hK : 1 ≤ K) (hz : 2 ≤ z)
    (g : ℕ → ℝ) (hg : ∀ p ∈ FundLemma.primesLT z, 0 ≤ g p ∧ g p < 1)
    (hdim : FundLemma.Dim g 1 K z) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ)
    (ha : ∀ n ∈ A, 0 ≤ a n) (hX : 0 ≤ X) :
    X*FundLemma.V g z/2 - FundLemma.Rem A a X g z (z^(11+10*Real.log K)) ≤
      FundLemma.S A a z := by
  have hK0 : 0 < K := by linarith
  have hz0 : 0 < z := by linarith
  have hlz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hD : z^(9*(1 : ℝ)+1) ≤ z^(11+10*Real.log K) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have := Real.log_nonneg hK
    linarith
  have hf : Real.exp (9-Real.log (z^(11+10*Real.log K))/Real.log z)*K^(10 : ℕ) = Real.exp (-2) := by
    rw [Real.log_rpow hz0, mul_div_cancel_right₀ _ hlz]
    have he : Real.exp (10*Real.log K) = K^(10 : ℕ) := by
      simpa [Real.exp_log hK0] using Real.exp_nat_mul (Real.log K) 10
    rw [←he, ←Real.exp_add]
    congr 1
    ring
  have hb := hLower 1 K z (z^(11+10*Real.log K)) (by norm_num) hK hz hD g hg hdim A a X ha hX
  norm_num only [mul_one] at hb
  rw [hf] at hb
  have he : Real.exp (-2) < (1/2 : ℝ) := by
    have ht := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ)<2)
      (by linarith : (2 : ℝ)<Real.exp 2)
  have hV : 0 ≤ FundLemma.V g z := prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le
  nlinarith [mul_nonneg hX hV]

lemma log_window {w t : ℝ} (hw : 2 ≤ w) (ht : 0 ≤ t) (hwt : w ≤ Real.exp t) :
    Real.log (w+1) ≤ t+1 ∧ 2 ≤ ModuliAux.cutoff w ∧ Real.log (ModuliAux.cutoff w) ≤ t+1 := by
  have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hw2 : w+1 ≤ 2*Real.exp t := by linarith
  have hlog := Real.log_le_log (show (0 : ℝ)<w+1 by linarith) hw2
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero t), Real.log_exp] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hcut : ModuliAux.cutoff w ≤ w+1 := by
    have := Nat.floor_le (show 0 ≤ w by linarith)
    dsimp [ModuliAux.cutoff]
    push_cast
    linarith
  have hz : 2 ≤ ModuliAux.cutoff w := by
    have := Nat.lt_floor_add_one w
    dsimp [ModuliAux.cutoff]
    push_cast
    linarith
  exact ⟨by linarith, hz,
    (Real.log_le_log (by linarith : 0 < ModuliAux.cutoff w) hcut).trans (by linarith)⟩

/-- A subexponential level fits the BV level uniformly through the included upper endpoint. -/
theorem uniform_level (ν : ℤ) (B s : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, 2 ≤ w → w ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ModuliAux.cutoff w ^ s ≤
        Real.sqrt ((⌊x⌋₊ : ℝ)+(ν : ℝ)) / Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)) ^ B := by
  filter_upwards [eventually_geometry ν,
    Real.tendsto_log_atTop.eventually
      (ModuliAuxScale.eventually_mul_log_le_rpow (show (0 : ℝ)<1/2 by norm_num) B),
    Real.tendsto_log_atTop.eventually
      (ModuliAuxScale.eventually_add_mul_rpow_le (show (1/2 : ℝ)<1 by norm_num)
        (show (0 : ℝ)<1 by norm_num) (s+1) (s+B) (show (0 : ℝ)<1/4 by norm_num))]
    with x hg hlog hsmall w hw hwt
  obtain ⟨hx4, hy2, hP, hPy, hyhi, hloglo, hloghi, hlarge, hL⟩ := hg
  let L := Real.log x
  let y := (⌊x⌋₊ : ℝ)+(ν : ℝ)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hly0 : 0 < Real.log y := Real.log_pos (by dsimp [y]; linarith)
  have ht : 0 ≤ L^(1/2 : ℝ) := Real.rpow_nonneg hL0.le _
  obtain ⟨_, hz, hlz⟩ := log_window hw ht hwt
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hlogly : Real.log (Real.log y) ≤ 1+Real.log L := by
    have hh := Real.log_le_log hly0 hloghi
    rw [Real.log_mul (by norm_num) hL0.ne'] at hh
    linarith
  have hb := mul_le_mul_of_nonneg_left hlogly hB
  have hs' := mul_le_mul_of_nonneg_left hlz hs
  rw [Real.rpow_one] at hsmall
  have hexp : s*Real.log (ModuliAux.cutoff w) + B*Real.log (Real.log y) ≤ Real.log y/2 := by
    dsimp [L, y] at *
    nlinarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hly0 B)).mpr
  calc
    _ = Real.exp (s*Real.log (ModuliAux.cutoff w) + B*Real.log (Real.log y)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < ModuliAux.cutoff w),
        Real.rpow_def_of_pos hly0, ←Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log y/2) := Real.exp_le_exp.mpr hexp
    _ = Real.sqrt y := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by dsimp [y]; linarith)]
      congr 1
      ring

lemma finite_sieve (hLower : FundLemma.Lower) {ν : ℤ} (he : Even ν) {x w Ks T : ℝ}
    (hKs : 1 ≤ Ks) (hw : 2 ≤ w) (hlarge : (ν.natAbs : ℝ) < x/2)
    (hdim : FundLemma.Dim (density ν) 1 Ks (ModuliAux.cutoff w))
    (hrem : FundLemma.Rem (siftA ν x) (siftW ν x) ((Q ν x).card : ℝ) (density ν)
      (ModuliAux.cutoff w) (ModuliAux.cutoff w^(11+10*Real.log Ks)) ≤ T) :
    ((Q ν x).card : ℝ)/2 - Moduli.Lw w 1*T ≤ Moduli.Lw w 1*(rough ν x w).card := by
  have hz : 2 ≤ ModuliAux.cutoff w := by
    have := Nat.lt_floor_add_one w
    dsimp [ModuliAux.cutoff]
    push_cast
    linarith
  have hlower := lower_half hLower hKs hz (density ν)
    (fun p hp => density_admissible he ((ModuliAux.mem_primesLT_iff _ p).mp hp).1)
    hdim (siftA ν x) (siftW ν x) (Q ν x).card (fun n _ => siftW_nonneg ν x n)
    (Nat.cast_nonneg _)
  have hV := ModuliAux.Lw_one_mul_V_ge_one w hw (density ν) (density_two he)
    (fun p _ hp => density_le ν hp)
  have hh := ModuliSieveCombine.combine _ _ _ _ _ _
    (ModuliModelAnalytic1506.Lw_one_pos w).le (Nat.cast_nonneg (Q ν x).card) hV hlower hrem
  rwa [S_eq (by linarith : 0 ≤ w) hlarge] at hh

/-- Explicit O(x/L^(5/2)) bound before its eventual absorption. -/
lemma weighted_error {ν : ℤ} {x w C K : ℝ} (hK : 0 ≤ K)
    (hx : 0 < x) (hL : 0 < Real.log x)
    (hyhi : (⌊x⌋₊ : ℝ)+(ν : ℝ) ≤ 2*x)
    (hloglo : Real.log x/2 ≤ Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ)))
    (hcw : Moduli.Lw w 1 ≤ C*(Real.log x^(1/2 : ℝ)+1)) :
    Moduli.Lw w 1 * (2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ)) /
      Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℝ)) ≤
      (32*K*C)*(Real.log x^(1/2 : ℝ)+1)*x/Real.log x^3 := by
  have hcw0 := (ModuliModelAnalytic1506.Lw_one_pos w).le
  have herr : 2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ)) /
      Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℝ) ≤ 32*K*x/Real.log x^3 := by
    rw [show Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℝ) =
      Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℕ) from Real.rpow_natCast _ 3]
    calc
      _ ≤ (2*K*(2*x))/((Real.log x/2)^3) := by
        apply div_le_div₀
        · positivity
        · nlinarith
        · positivity
        · exact pow_le_pow_left₀ (by positivity) hloglo 3
      _ = _ := by ring
  calc
    _ ≤ Moduli.Lw w 1*(32*K*x/Real.log x^3) := mul_le_mul_of_nonneg_left herr hcw0
    _ ≤ (C*(Real.log x^(1/2 : ℝ)+1))*(32*K*x/Real.log x^3) :=
      mul_le_mul_of_nonneg_right hcw (by positivity)
    _ = _ := by ring

/-- Sieve half of (iii); all witnesses precede x and w. -/
theorem rough_shifted_primes (hBV : BV.BVIn) (hLower : FundLemma.Lower)
    (hD : Moduli.DyadicIn) (hBand : Moduli.BandEst) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x3 : ℝ, 0 < c ∧ ∀ x : ℝ, x3 ≤ x →
      ∀ w : ℝ, 2 ≤ w → w ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
        c*x/Real.log x ≤ Moduli.Lw w 1*((rough ν x w).card : ℝ) := by
  obtain ⟨B, hB, K, hK, hrem⟩ := remainder hBV
  obtain ⟨Ks, hKs, hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨c0, hc0, hQ⟩ := dyadic_Q_lower hD
  obtain ⟨CB, hCB, hb⟩ := hBand
  let C := Real.exp (CB/Real.log 2+3)/Real.log 2
  have hC : 0 < C := div_pos (Real.exp_pos _) ModuliAux.log_two_pos
  have hs : 0 ≤ 11+10*Real.log Ks := by have := Real.log_nonneg hKs; linarith
  intro ν hν he
  have hevent : ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, 2 ≤ w →
      w ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      (c0/16)*x/Real.log x ≤ Moduli.Lw w 1*((rough ν x w).card : ℝ) := by
    filter_upwards [eventually_geometry ν, uniform_level ν B (11+10*Real.log Ks) hB.le hs,
      hQ ν, Real.tendsto_log_atTop.eventually
        (ModuliAuxScale.eventually_add_mul_rpow_le (show (1/2 : ℝ)<2 by norm_num)
          (show (0 : ℝ)<2 by norm_num) (32*K*C) (32*K*C)
          (show (0 : ℝ)<c0/16 by positivity))]
      with x hg hlevel hmass hsmall w hw hwt
    obtain ⟨hx4, hy2, hP, hPy, hyhi, hloglo, hloghi, hlarge, hL⟩ := hg
    have hx0 : 0 < x := by linarith
    have hL0 : 0 < Real.log x := by linarith
    have ht : 0 ≤ Real.log x^(1/2 : ℝ) := Real.rpow_nonneg hL0.le _
    obtain ⟨hwlog,hz,_⟩ := log_window hw ht hwt
    have hcw : Moduli.Lw w 1 ≤ C*(Real.log x^(1/2 : ℝ)+1) :=
      (ModuliModelAnalytic1506.cW_upper CB hCB hb hw).trans
        (mul_le_mul_of_nonneg_left hwlog hC.le)
    have herr := hrem ν hν x (ModuliAux.cutoff w)
      (ModuliAux.cutoff w^(11+10*Real.log Ks)) hlarge hy2 hP hPy (hlevel w hw hwt)
    have hsift := finite_sieve hLower he hKs hw hlarge
      (hdim (density ν) (density_two he) (fun p _ hp => density_le ν hp) _ hz) herr
    have hweighted := weighted_error hK hx0 hL0 hyhi hloglo hcw
    have habsorb : (32*K*C)*(Real.log x^(1/2 : ℝ)+1)*x/Real.log x^3 ≤
        (c0/16)*x/Real.log x := by
      have hsmall' : (32*K*C)*(Real.log x^(1/2 : ℝ)+1) ≤ (c0/16)*Real.log x^2 := by
        rw [show Real.log x^(2 : ℝ) = Real.log x^(2 : ℕ) from Real.rpow_natCast _ 2] at hsmall
        nlinarith
      calc
        _ ≤ ((c0/16)*Real.log x^2)*x/Real.log x^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall' hx0.le) (by positivity)
        _ = _ := by field_simp
    have hE : Moduli.Lw w 1 * (2*K*((⌊x⌋₊ : ℝ)+(ν : ℝ)) /
        Real.log ((⌊x⌋₊ : ℝ)+(ν : ℝ))^(3 : ℝ)) ≤ (c0*x/(4*Real.log x))/4 := by
      calc
        _ ≤ (c0/16)*x/Real.log x := hweighted.trans habsorb
        _ = _ := by ring
    have hh := SharpRough1554Cert.budget _ _ _ _ hmass hE hsift
    convert hh using 1 <;> ring
  obtain ⟨x3,hx3⟩ := eventually_atTop.mp hevent
  exact ⟨c0/16,x3,by positivity,hx3⟩

lemma rough_eq_explicit (ν : ℤ) (x w : ℝ) :
    rough ν x w = (Icc 1 ((⌊x⌋₊ : ℤ)+ν).toNat).filter fun q : ℕ =>
      q.Prime ∧ x/2 < (q : ℝ) ∧ ∀ p ∈ (((q : ℤ)-ν).toNat).primeFactors, w < (p : ℝ) := by
  classical
  ext q
  rw [rough, mem_filter, mem_filter, mem_Q, mem_Icc]
  simp only [shift]
  constructor
  · rintro ⟨⟨hp,hlo,hhi⟩,hr⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ)+ν := by exact_mod_cast hhi
    exact ⟨⟨hp.one_le,by omega⟩,hp,hlo,hr⟩
  · rintro ⟨⟨hq1,hqhi⟩,hp,hlo,hr⟩
    have hz : (q : ℤ) ≤ (⌊x⌋₊ : ℤ)+ν := by omega
    exact ⟨⟨hp,hlo,by exact_mod_cast hz⟩,hr⟩

/-- Exact requested explicit statement. -/
theorem rough_shifted_primes_explicit (hBV : BV.BVIn) (hLower : FundLemma.Lower)
    (hD : Moduli.DyadicIn) (hBand : Moduli.BandEst) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ c x3 : ℝ, 0 < c ∧ ∀ x : ℝ, x3 ≤ x →
      ∀ w : ℝ, 2 ≤ w → w ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) →
        c * x / Real.log x ≤ Moduli.Lw w 1 *
          (((Icc 1 ((⌊x⌋₊ : ℤ) + ν).toNat).filter fun q : ℕ =>
            q.Prime ∧ x / 2 < (q : ℝ) ∧
              ∀ p ∈ (((q : ℤ) - ν).toNat).primeFactors, w < (p : ℝ)).card : ℝ) := by
  simpa only [rough_eq_explicit] using rough_shifted_primes hBV hLower hD hBand

end SharpRough1554
