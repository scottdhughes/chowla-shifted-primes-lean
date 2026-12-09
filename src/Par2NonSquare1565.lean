import Par2SmallSquare1565
import SquareBudgetCertificate1565

namespace Par2NonSquare1565
open Finset Filter Asymptotics Par2Square1565 Par2SmallSquare1565

open Classical in
noncomputable def smallSet (ν : ℤ) (Z : ℝ) (H : ℕ) : Finset ℕ :=
  (Icc 2 H).filter fun q => q.Prime ∧ Z < (q : ℝ) ∧ ¬ (q : ℤ) ∣ ν

theorem bad_cover {ν : ℤ} (hν : ν ≠ 0) (x Z : ℝ) (H : ℕ) :
    bad ν x Z ⊆
      ((smallSet ν Z H).biUnion fun q => squareRough ν x Z q) ∪
      ((Icc (H+1) (⌊x⌋₊+ν.natAbs)).biUnion
        fun q => (PP ν x).filter fun p => q^2 ∣ shift ν p) := by
  classical
  intro p hp
  obtain ⟨q,hq,hqZ,hqν,hqd,hqN⟩ := bad_witness hν hp
  obtain ⟨hpP,hpr,hpb⟩ := mem_filter.mp hp
  by_cases hqH : q ≤ H
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hqH⟩,hq,hqZ,hqν⟩,?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpP,hqd⟩,hpr⟩
  · apply mem_union_right
    apply mem_biUnion.mpr
    have hqle : q ≤ ⌊x⌋₊+ν.natAbs := (by nlinarith [hq.two_le] : q ≤ q^2).trans hqN
    exact ⟨q,mem_Icc.mpr ⟨by omega,hqle⟩,mem_filter.mpr ⟨hpP,hqd⟩⟩

theorem bad_count_le {ν : ℤ} (hν : ν ≠ 0) (x Z : ℝ) (H : ℕ) (hH : 1 ≤ H) :
    ((bad ν x Z).card : ℝ) ≤
      (∑ q ∈ smallSet ν Z H, ((squareRough ν x Z q).card : ℝ)) +
        ((⌊x⌋₊+ν.natAbs : ℕ) : ℝ)/H := by
  classical
  have hc := card_le_card (bad_cover hν x Z H)
  have hu := card_union_le
    ((smallSet ν Z H).biUnion fun q => squareRough ν x Z q)
    ((Icc (H+1) (⌊x⌋₊+ν.natAbs)).biUnion
      fun q => (PP ν x).filter fun p => q^2 ∣ shift ν p)
  have hs := card_biUnion_le (s := smallSet ν Z H) (t := fun q => squareRough ν x Z q)
  have ht := tail_union ν x (Icc (H+1) (⌊x⌋₊+ν.natAbs)) H hH
    (fun q hq => by have := (mem_Icc.mp hq).1; omega)
  have hcR : ((bad ν x Z).card : ℝ) ≤
      (((smallSet ν Z H).biUnion fun q => squareRough ν x Z q).card : ℝ) +
      (((Icc (H+1) (⌊x⌋₊+ν.natAbs)).biUnion
        fun q => (PP ν x).filter fun p => q^2 ∣ shift ν p).card : ℝ) := by
    exact_mod_cast hc.trans hu
  have hsR : (((smallSet ν Z H).biUnion fun q => squareRough ν x Z q).card : ℝ) ≤
      ∑ q ∈ smallSet ν Z H, ((squareRough ν x Z q).card : ℝ) := by
    exact_mod_cast hs
  linarith

/- Growth helpers adapted from recorded n11 and n16, under this fresh namespace. -/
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


/-- The same level estimate absorbs any fixed logarithmic power, in particular L^4. -/
theorem uniform_level_log_power (B s T : ℝ) (hs : 0 ≤ s) :
    ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ModuliAux.cutoff Z ^ s * Real.log x^T ≤ Real.sqrt x / Real.log x ^ B := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), uniform_level (B+T) s hs]
    with x hx hZ Z hZlo hZhi
  have hL : 0 < Real.log x := Real.log_pos hx
  have h := hZ Z hZlo hZhi
  rw [Real.rpow_add hL] at h
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL B)).mpr
  have h' := (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hL B)
    (Real.rpow_pos_of_pos hL T))).mp h
  nlinarith only [h']


lemma tail_budget (ν : ℤ) {x : ℝ} (hx0 : 0 ≤ x) (hxν : (ν.natAbs : ℝ) ≤ x)
    (hL : 2 ≤ Real.log x) :
    ((⌊x⌋₊+ν.natAbs : ℕ) : ℝ) / (⌊Real.log x^2⌋₊ : ℝ) ≤ 4*x/Real.log x^2 := by
  have hfloor := Nat.lt_floor_add_one (Real.log x^2)
  have hhalf : Real.log x^2/2 ≤ (⌊Real.log x^2⌋₊ : ℝ) := by nlinarith
  have hnum : ((⌊x⌋₊+ν.natAbs : ℕ) : ℝ) ≤ 2*x := by
    rw [Nat.cast_add]
    have := Nat.floor_le hx0
    linarith
  calc
    _ ≤ (2*x)/(⌊Real.log x^2⌋₊ : ℝ) :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ ≤ (2*x)/(Real.log x^2/2) :=
      div_le_div_of_nonneg_left (by positivity) (by nlinarith) hhalf
    _ = 4*x/Real.log x^2 := by field_simp; ring

/-- Full plan-free intermediate (iii), with all constants before x and Z. -/
theorem non_squarefree (hBV : BV.BVIn) (hUpper : FundLemma.Upper) (hBand : Moduli.BandEst) :
    ∀ ν : ℤ, ν ≠ 0 → Even ν → ∃ C x2 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x2 ≤ x →
      ∀ Z : ℝ, 2 ≤ Z → Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ((bad ν x Z).card : ℝ) ≤
        (5/12 : ℝ)*(1+Real.exp (-2))*(PP ν x).card*
          FundLemma.V (density ν) (ModuliAux.cutoff Z) + C*x/Real.log x^2 := by
  classical
  obtain ⟨B,hB,K,hK,hrem⟩ := total_remainder hBV
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  have hs : 0 ≤ 11+10*Real.log Ks := by have := Real.log_nonneg hKs; linarith
  intro ν hν he
  have hall : ∀ᶠ x : ℝ in atTop, ∀ Z : ℝ, 2 ≤ Z →
      Z ≤ Real.exp (Real.log x^(1/2 : ℝ)) →
      ((bad ν x Z).card : ℝ) ≤
        (5/12 : ℝ)*(1+Real.exp (-2))*(PP ν x).card*
          FundLemma.V (density ν) (ModuliAux.cutoff Z) + (2*K+4)*x/Real.log x^2 := by
    filter_upwards [eventually_ge_atTop (max 2 (ν.natAbs : ℝ)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      uniform_level_log_power B (11+10*Real.log Ks) 4 hs]
      with x hx hL hlev Z hZ hZhi
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxν : (ν.natAbs : ℝ) ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 ≤ x := by linarith
    have hZ0 : 0 ≤ Z := by linarith
    have hlog0 : 0 < Real.log x := by linarith
    let H := ⌊Real.log x^2⌋₊
    let D := ModuliAux.cutoff Z^(11+10*Real.log Ks)
    have hH : 1 ≤ H := by
      apply (Nat.le_floor_iff (sq_nonneg (Real.log x))).mpr
      norm_num only [Nat.cast_one]
      nlinarith
    have hz : 2 ≤ ModuliAux.cutoff Z := by
      have hh := Nat.lt_floor_add_one Z
      dsimp [ModuliAux.cutoff]
      push_cast
      linarith
    have hlevel : D*(Real.log x^2)^2 ≤ Real.sqrt x/Real.log x^B := by
      have hh := hlev Z hZ hZhi
      rw [show Real.log x^(4 : ℝ) = Real.log x^(4 : ℕ) from Real.rpow_natCast _ 4] at hh
      convert hh using 1 <;> dsimp only [D] <;> ring
    have hS : ∀ q ∈ smallSet ν Z H,
        q.Prime ∧ Z < (q : ℝ) ∧ (q : ℝ) ≤ Real.log x^2 ∧ ¬ (q : ℤ) ∣ ν := by
      intro q hq
      obtain ⟨hqI,hqp,hqZ,hqν⟩ := mem_filter.mp hq
      have hqH : (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast (mem_Icc.mp hqI).2
      exact ⟨hqp,hqZ,hqH.trans (Nat.floor_le (sq_nonneg _)),hqν⟩
    have hr := hrem ν hν x hx2 hxν Z D (Real.log x^2) hZ0
      (Real.rpow_nonneg (by linarith : 0 ≤ ModuliAux.cutoff Z) _)
      (sq_nonneg _) hlevel (smallSet ν Z H) hS
    rw [show Real.log x^(3 : ℝ) = Real.log x^(3 : ℕ) from Real.rpow_natCast _ 3] at hr
    have hsmall := finite_small hUpper he hZ hKs
      (hdim (density ν) (density_two he) (fun p _ hp => density_le ν hp) _ hz)
      (smallSet ν Z H) (fun q hq => ⟨(hS q hq).1,(hS q hq).2.1⟩) hr
    have hcover := bad_count_le hν x Z H hH
    have htail := tail_budget ν hx0 hxν hL
    have herr : 2*K*x/Real.log x^3 ≤ 2*K*x/Real.log x^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg (Real.log x)]
    dsimp only [H] at hcover hsmall
    calc
      _ ≤ ((5/12 : ℝ)*(1+Real.exp (-2))*(PP ν x).card*
          FundLemma.V (density ν) (ModuliAux.cutoff Z) + 2*K*x/Real.log x^3) +
          4*x/Real.log x^2 := hcover.trans (add_le_add hsmall htail)
      _ ≤ ((5/12 : ℝ)*(1+Real.exp (-2))*(PP ν x).card*
          FundLemma.V (density ν) (ModuliAux.cutoff Z) + 2*K*x/Real.log x^2) +
          4*x/Real.log x^2 := add_le_add (add_le_add le_rfl herr) le_rfl
      _ = _ := by rw [add_assoc, SquareBudgetCertificate1565.error_identity]
  obtain ⟨x2,hx2⟩ := eventually_atTop.mp hall
  exact ⟨2*K+4,x2,by positivity,hx2⟩

theorem target : Par2Square1565.Target := by
  intro hBV hUpper hBand ν hν he
  obtain ⟨C,x2,hC,h⟩ := non_squarefree hBV hUpper hBand ν hν he
  exact ⟨C,x2,h⟩

end Par2NonSquare1565
