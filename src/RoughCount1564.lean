import Par2Defs
import ModuliLowAux1533
import ModuliAuxSieve
import ModuliAuxClassical
import ModuliAuxDimension

/-! unit, plan-free two-sided rough count. Unchanged pack imports.
Helper proofs copied and adapted from SharpRough1554 and SharpSquare1552;
growth helpers copied from ModuliAuxScale, all under a fresh namespace.
The signed shift is ((p : Int) + nu).toNat, positive on PP.
-/
namespace RoughCount1564
open Finset Filter Asymptotics

noncomputable def PP (ν : ℤ) (x : ℝ) : Finset ℕ :=
  ModuliLowAux1533.apInterval 1 1 (ν.natAbs : ℝ) x

def shift (ν : ℤ) (p : ℕ) : ℕ := ((p : ℤ) + ν).toNat

lemma mem_PP (ν : ℤ) (x : ℝ) (p : ℕ) :
    p ∈ PP ν x ↔ p.Prime ∧ (ν.natAbs : ℝ) < p ∧ (p : ℝ) ≤ x := by
  simp only [PP, ModuliLowAux1533.mem_apInterval, Nat.mod_one, and_true]

lemma PP_explicit (ν : ℤ) (x : ℝ) :
    PP ν x = (Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ ν.natAbs < p) := by
  classical
  ext p
  simp only [PP, ModuliLowAux1533.apInterval, mem_filter, Nat.mod_one, and_true]
  norm_cast
  simp

lemma shift_pos {ν : ℤ} {x : ℝ} {p : ℕ} (hp : p ∈ PP ν x) :
    0 < (p : ℤ) + ν := by
  have hlarge : ν.natAbs < p := by exact_mod_cast (mem_PP ν x p).mp hp |>.2.1
  have habs : -ν ≤ ((-ν).natAbs : ℤ) := Int.le_natAbs
  simp only [Int.natAbs_neg] at habs
  omega

lemma shift_ne_zero {ν : ℤ} {x : ℝ} {p : ℕ} (hp : p ∈ PP ν x) :
    shift ν p ≠ 0 := by
  have := shift_pos hp
  simp only [shift]
  omega

lemma shift_injective (ν : ℤ) (x : ℝ) : Set.InjOn (shift ν) (PP ν x) := by
  intro p hp q hq he
  have hp' := shift_pos hp
  have hq' := shift_pos hq
  simp only [shift] at he
  omega

noncomputable def density (ν : ℤ) (p : ℕ) : ℝ :=
  if (p : ℤ) ∣ ν then 0 else 1 / ((p : ℝ)-1)

open Classical in
noncomputable def rough (ν : ℤ) (x w : ℝ) : Finset ℕ :=
  (PP ν x).filter fun q => Par2.Rough w (shift ν q)

noncomputable def siftA (ν : ℤ) (x : ℝ) : Finset ℕ := (PP ν x).image (shift ν)
noncomputable def siftW (ν : ℤ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ PP ν x, if shift ν q = n then (1 : ℝ) else 0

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

lemma siftW_one {ν : ℤ} {x : ℝ} {n : ℕ} (hn : n ∈ siftA ν x) : siftW ν x n = 1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  exact ModuliAuxSieve.fiberWeight_eq_of_injOn (PP ν x) (shift ν) (fun _ => (1 : ℝ))
    (shift_injective ν x) p hp

lemma Ad_eq (ν : ℤ) (x : ℝ) (d : ℕ) :
    FundLemma.Ad (siftA ν x) (siftW ν x) d =
      (((PP ν x).filter fun q => d ∣ shift ν q).card : ℝ) := by
  have hh := ModuliAuxSieve.Ad_image_fiber (PP ν x) (shift ν) (fun _ => (1 : ℝ)) d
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

lemma S_eq {ν : ℤ} {x w : ℝ} (hw : 0 ≤ w) :
    FundLemma.S (siftA ν x) (siftW ν x) (ModuliAux.cutoff w) = (rough ν x w).card := by
  classical
  have hh := ModuliAuxSieve.S_image_fiber (PP ν x) (shift ν) (fun _ => (1 : ℝ))
    (ModuliAux.cutoff w)
  unfold siftA siftW
  rw [hh]
  have hf : (PP ν x).filter (fun n => ∀ p ∈ FundLemma.primesLT (ModuliAux.cutoff w), ¬p ∣ shift ν n) =
      rough ν x w := by
    apply filter_congr
    intro q hq
    exact (rough_iff w hw _ (shift_ne_zero hq)).symm
  rw [hf]
  simp

theorem excluded_prime {ν : ℤ} {p q : ℕ} (hν : ν ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hlarge : ν.natAbs < q) (hpν : (p : ℤ) ∣ ν) : ¬ (p : ℤ) ∣ (q : ℤ)+ν := by
  intro hd
  have hpd : (p : ℤ) ∣ (q : ℤ) := by convert dvd_sub hd hpν using 1; ring
  have hpn : p ∣ q := by exact_mod_cast hpd
  have hpq : p = q := (hq.eq_one_or_self_of_dvd p hpn).resolve_left hp.ne_one
  subst p
  have hνn : q ∣ ν.natAbs := Int.natCast_dvd.mp hpν
  have habs : ν.natAbs ≠ 0 := by simpa using hν
  exact (not_le_of_gt hlarge) (Nat.le_of_dvd (Nat.pos_of_ne_zero habs) hνn)

lemma shift_residues (ν : ℤ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d ∧ Nat.Coprime d ν.natAbs) :
    ∃ r : ℕ → ℕ, ∀ d ∈ S, Nat.Coprime (r d) d ∧ ∀ q : ℕ,
      (d : ℤ) ∣ (q : ℤ)+ν ↔ q % d = r d % d := by
  classical
  have hex : ∀ d ∈ S, ∃ r : ℕ, Nat.Coprime r d ∧ ∀ q : ℕ,
      (d : ℤ) ∣ (q : ℤ)+ν ↔ q % d = r % d := by
    intro d hd
    have hcop : Int.gcd (d : ℤ) (-ν) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast, Int.natAbs_neg] using (hS d hd).2.gcd_eq_one
    obtain ⟨r, _, hr, hmod⟩ := ModuliAuxSieve.exists_residue 1 1 d (-ν) (hS d hd).1
      (by simp) hcop
    exact ⟨r, hr, by simpa only [one_mul, mul_one, sub_neg_eq_add] using hmod⟩
  let r : ℕ → ℕ := fun d => if hd : d ∈ S then Classical.choose (hex d hd) else 1
  refine ⟨r, ?_⟩
  intro d hd
  simpa only [r, dite_eq_left hd] using Classical.choose_spec (hex d hd)

lemma class_count (ν : ℤ) (x : ℝ) (d r : ℕ)
    (hpos : ∀ q ∈ PP ν x, 0 ≤ (q : ℤ)+ν)
    (hPP : (ν.natAbs : ℝ) ≤ x)
    (hr : ∀ q : ℕ, (d : ℤ) ∣ (q : ℤ)+ν ↔ q % d = r % d) :
    (((PP ν x).filter fun q => d ∣ shift ν q).card : ℝ) =
      BV.piAP d r x - BV.piAP d r ((ν.natAbs : ℝ)) := by
  classical
  rw [ModuliLowAux1533.piAP_sub d r hPP]
  congr 1
  apply congrArg Finset.card
  ext q
  rw [mem_filter, ModuliLowAux1533.mem_apInterval]
  constructor
  · rintro ⟨hq, hd⟩
    obtain ⟨hp, hlo, hhi⟩ := (mem_PP ν x q).mp hq
    exact ⟨hp, hlo, hhi, (hr q).mp
      ((ModuliAuxSieve.dvd_toNat_iff d _ (hpos q hq)).mp hd)⟩
  · rintro ⟨hp, hlo, hhi, hm⟩
    have hq := (mem_PP ν x q).mpr ⟨hp, hlo, hhi⟩
    exact ⟨hq, (ModuliAuxSieve.dvd_toNat_iff d _ (hpos q hq)).mpr ((hr q).mpr hm)⟩

lemma PP_card (ν : ℤ) (x : ℝ) (hPP : (ν.natAbs : ℝ) ≤ x) :
    ((PP ν x).card : ℝ) = BV.piAP 1 1 x - BV.piAP 1 1 ((ν.natAbs : ℝ)) := by
  exact (ModuliLowAux1533.piAP_sub 1 1 hPP).symm

/-- Exact remainder, with zero terms for moduli sharing a prime factor with the shift. -/
theorem remainder (hBV : BV.BVIn) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℤ, ν ≠ 0 → ∀ x z D : ℝ,
      2 ≤ x → (ν.natAbs : ℝ) ≤ x →
      D ≤ Real.sqrt x / Real.log x ^ B →
      FundLemma.Rem (siftA ν x) (siftW ν x) ((PP ν x).card : ℝ) (density ν) z D ≤
        2*K*x/Real.log x^(3 : ℝ) := by
  classical
  obtain ⟨B, hB, K, hK, hb⟩ := ModuliLowAux1533.BVIn_two_heights_level hBV
  refine ⟨B,hB,K,hK,?_⟩
  intro ν hν x z D hy hPy hlev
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
      |FundLemma.Ad (siftA ν x) (siftW ν x) d - (PP ν x).card * FundLemma.gm (density ν) d| =
      if goodD d then
        |(BV.piAP d (r d) x - BV.piAP d (r d) (ν.natAbs : ℝ)) -
          (BV.piAP 1 1 x - BV.piAP 1 1 (ν.natAbs : ℝ))/(d.totient : ℝ)|
      else 0 := by
    intro d hd
    by_cases hg : goodD d
    · rw [ite_eq_left hg, Ad_eq, class_count ν x d (r d)
        (fun q hq => (shift_pos hq).le) hPy (hr d (mem_filter.mpr ⟨hd,hg⟩)).2,
        gm_good (hlvl d hd).1 hg, PP_card ν x hPy, mul_one_div]
    · rw [ite_eq_right hg]
      obtain ⟨p,hp,hpν⟩ : ∃ p ∈ d.primeFactors, (p : ℤ) ∣ ν := by
        simpa only [goodD, not_forall, not_not, exists_prop] using hg
      have hgm : FundLemma.gm (density ν) d = 0 := by
        apply prod_eq_zero hp
        simp [density, hpν]
      have hempty : (PP ν x).filter (fun q => d ∣ shift ν q) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro q hq hdq
        have hqd := (mem_PP ν x q).mp hq
        have habs : ν.natAbs < q := by exact_mod_cast hqd.2.1
        have hpq : p ∣ shift ν q := (Nat.dvd_of_mem_primeFactors hp).trans hdq
        exact excluded_prime hν (Nat.prime_of_mem_primeFactors hp) hqd.1 habs hpν
          ((ModuliAuxSieve.dvd_toNat_iff p _ (shift_pos hq).le).mp hpq)
      rw [hgm, Ad_eq, hempty]
      simp
  unfold FundLemma.Rem
  calc
    _ = ∑ d ∈ T, |(BV.piAP d (r d) x - BV.piAP d (r d) (ν.natAbs : ℝ)) -
        (BV.piAP 1 1 x - BV.piAP 1 1 (ν.natAbs : ℝ))/(d.totient : ℝ)| := by
      rw [sum_filter]
      exact sum_congr rfl hterm
    _ ≤ _ := hb _ hy D hlev T (fun d hd => ⟨(hT d hd).1, (hlvl d (mem_filter.mp hd).1).2⟩)
      r (fun d hd => (hr d hd).1) (ν.natAbs : ℝ) (Nat.cast_nonneg _) hPy


lemma two_sided (hLower : FundLemma.Lower) (hUpper : FundLemma.Upper) {K z : ℝ} (hK : 1 ≤ K) (hz : 2 ≤ z)
    (g : ℕ → ℝ) (hg : ∀ p ∈ FundLemma.primesLT z, 0 ≤ g p ∧ g p < 1)
    (hdim : FundLemma.Dim g 1 K z) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ)
    (ha : ∀ n ∈ A, 0 ≤ a n) (hX : 0 ≤ X) :
    X*FundLemma.V g z*(1-Real.exp (-2)) - FundLemma.Rem A a X g z (z^(11+10*Real.log K)) ≤
      FundLemma.S A a z ∧
    FundLemma.S A a z ≤ X*FundLemma.V g z*(1+Real.exp (-2)) +
      FundLemma.Rem A a X g z (z^(11+10*Real.log K)) := by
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
  have hDu : z^(9*(1 : ℝ)+2) ≤ z^(11+10*Real.log K) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have := Real.log_nonneg hK
    linarith
  have hu := hUpper 1 K z (z^(11+10*Real.log K)) (by norm_num) hK hz hDu g hg hdim A a X ha hX
  norm_num only [mul_one] at hu
  rw [hf] at hu
  exact ⟨hb,hu⟩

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

lemma eventually_mul_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t^a ≤ t^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C), eventually_gt_atTop (0 : ℝ)] with t hC ht
  calc
    C * t^a ≤ t^(b-a) * t^a := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)
    _ = t^b := by rw [← Real.rpow_add ht]; congr 1; ring

lemma eventually_mul_log_le_rpow {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * Real.log t ≤ t^a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg ht0 a)] using
    le_trans (le_abs_self (C * Real.log t)) ht

lemma eventually_mul_rpow_le_mul {a b : ℝ} (hab : a < b) (C : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le hab (C/D)] with t ht
  calc
    C*t^a = D*((C/D)*t^a) := by field_simp
    _ ≤ D*t^b := mul_le_mul_of_nonneg_left ht hD.le

lemma eventually_add_mul_rpow_le {a b : ℝ} (hab : a < b) (hb : 0 < b) (C E : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, E+C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le_mul hab C (half_pos hD),
    eventually_mul_rpow_le_mul hb E (half_pos hD)] with t hc he
  rw [Real.rpow_zero, mul_one] at he
  linarith

/-- Uniform in the entire closed real cutoff range, with B and s fixed first. -/
theorem uniform_level (B s : ℝ) (hs : 0 ≤ s) :
    ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ModuliAux.cutoff Z ^ s ≤ Real.sqrt x / Real.log x ^ B := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually
      (eventually_mul_log_le_rpow (show (0 : ℝ)<1/2 by norm_num) B),
    Real.tendsto_log_atTop.eventually
      (eventually_add_mul_rpow_le (show (1/2 : ℝ)<1 by norm_num)
        (show (0 : ℝ)<1 by norm_num) (s+1) s (show (0 : ℝ)<1/2 by norm_num))]
    with x hx hlog hsmall Z hZ hZhi
  have hL : 0 < Real.log x := Real.log_pos hx
  obtain ⟨_, hz, hlz⟩ := log_window hZ (Real.rpow_nonneg hL.le _) hZhi
  have hs' := mul_le_mul_of_nonneg_left hlz hs
  rw [Real.rpow_one] at hsmall
  have hexp : s*Real.log (ModuliAux.cutoff Z) + B*Real.log (Real.log x) ≤ Real.log x/2 := by
    nlinarith
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL B)).mpr
  calc
    _ = Real.exp (s*Real.log (ModuliAux.cutoff Z) + B*Real.log (Real.log x)) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < ModuliAux.cutoff Z),
        Real.rpow_def_of_pos hL, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log x/2) := Real.exp_le_exp.mpr hexp
    _ = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < x)]
      congr 1
      ring

/-- Intermediate (i) before a plan exists. Constants are chosen before x and Z. -/
theorem rough_count (hBV : BV.BVIn) (hLower : FundLemma.Lower)
    (hUpper : FundLemma.Upper) (hBand : Moduli.BandEst) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x1 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x1 ≤ x →
      ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      (PP ν x).card * FundLemma.V (density ν) (ModuliAux.cutoff Z) * (1-Real.exp (-2)) -
        C*x/Real.log x^3 ≤ ((rough ν x Z).card : ℝ) ∧
      ((rough ν x Z).card : ℝ) ≤
        (PP ν x).card * FundLemma.V (density ν) (ModuliAux.cutoff Z) * (1+Real.exp (-2)) +
        C*x/Real.log x^3 := by
  obtain ⟨B,hB,K,hK,hrem⟩ := remainder hBV
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  have hs : 0 ≤ 11+10*Real.log Ks := by have := Real.log_nonneg hKs; linarith
  intro ν hν he
  have hall : ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 2 ≤ Z →
      Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      (PP ν x).card * FundLemma.V (density ν) (ModuliAux.cutoff Z) * (1-Real.exp (-2)) -
        (2*K)*x/Real.log x^3 ≤ ((rough ν x Z).card : ℝ) ∧
      ((rough ν x Z).card : ℝ) ≤
        (PP ν x).card * FundLemma.V (density ν) (ModuliAux.cutoff Z) * (1+Real.exp (-2)) +
        (2*K)*x/Real.log x^3 := by
    filter_upwards [eventually_ge_atTop (max 2 (ν.natAbs : ℝ)),
      uniform_level B (11+10*Real.log Ks) hs] with x hx hlev Z hZ hZhi
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxν : (ν.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hz : 2 ≤ ModuliAux.cutoff Z := by
      have := Nat.lt_floor_add_one Z
      dsimp [ModuliAux.cutoff]
      push_cast
      linarith
    have hb := two_sided hLower hUpper hKs hz (density ν)
      (fun p hp => density_admissible he ((ModuliAux.mem_primesLT_iff _ p).mp hp).1)
      (hdim (density ν) (density_two he) (fun p _ hp => density_le ν hp) _ hz)
      (siftA ν x) (siftW ν x) (PP ν x).card
      (fun n _ => siftW_nonneg ν x n) (Nat.cast_nonneg _)
    have hr := hrem ν hν x (ModuliAux.cutoff Z)
      (ModuliAux.cutoff Z^(11+10*Real.log Ks)) hx2 hxν (hlev Z hZ hZhi)
    rw [show Real.log x^(3 : ℝ) = Real.log x^(3 : ℕ) from Real.rpow_natCast _ 3] at hr
    rw [S_eq (by linarith : 0 ≤ Z)] at hb
    constructor <;> linarith [hb.1, hb.2]
  obtain ⟨x1,hx1⟩ := eventually_atTop.mp hall
  exact ⟨2*K,x1,by positivity,hx1⟩

end RoughCount1564
