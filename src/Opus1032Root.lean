import Opus1032Glue
import Opus1032Params
import Opus1032Asymp
import Opus1032Geom
import Opus1032Split
import Opus1032Sieve3

/-!
# MobPlan.RootChowla (n108): the assembly of thm:chowla from the seven frozen intermediates

S = S1 + S2 + S3 on each dyadic range (`split_identity`); S1 and every signed S2 term by
`Opus1032Glue.high_marked_bound` (AmpBridge (i)-(iv), FormsReduction) with MarkedTerm at two thresholds
`K1` (dilation `dil a2 a1`, shift `Delta a1 a2 b1 b2`) and `K2` (dilation `dil a1 a2`, shift
`Delta a2 a1 b2 b1`); S3 by `s3_bound` (MarkedSplit (b), (c), SieveTwo, BandProduct); the ranges by DyadicSum.
-/

open Finset Filter

namespace Opus1032

lemma root_numT (R Le a C A D y Lm2 lam ek eθ h12 Yd : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ Le)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hA0 : 0 ≤ A) (hA : A ≤ D * y) (hD : 0 ≤ D) (hy : 0 ≤ y)
    (hLm2 : 0 ≤ Lm2) (hLe2 : Le * Lm2 ≤ lam) (hek0 : 0 ≤ ek) (hek : Le * ek ≤ lam)
    (heθ0 : 0 ≤ eθ) (heθ : 2 * (Le * eθ) ≤ h12 * lam) (h12y : h12 ≤ 2 * y)
    (hYd0 : 0 ≤ Yd) (hYd : Yd ≤ 2 * y) (hlam : 0 ≤ lam) :
    R * (a * (C * A * Lm2) + 2 * (2 * Yd * ek + eθ)) ≤ (a * C * D + 10) * y * lam := by
  have hLe0 : 0 ≤ Le := hR0.trans hR
  have e1 : 0 ≤ (Le - R) * (a * (C * A * Lm2)) :=
    mul_nonneg (sub_nonneg.2 hR) (mul_nonneg ha (mul_nonneg (mul_nonneg hC hA0) hLm2))
  have e2 : 0 ≤ (D * y - A) * (Le * a * C * Lm2) :=
    mul_nonneg (sub_nonneg.2 hA) (mul_nonneg (mul_nonneg (mul_nonneg hLe0 ha) hC) hLm2)
  have e3 : 0 ≤ (lam - Le * Lm2) * (a * C * D * y) :=
    mul_nonneg (sub_nonneg.2 hLe2) (mul_nonneg (mul_nonneg (mul_nonneg ha hC) hD) hy)
  have e4 : 0 ≤ (Le - R) * (4 * Yd * ek) :=
    mul_nonneg (sub_nonneg.2 hR) (mul_nonneg (mul_nonneg (by norm_num) hYd0) hek0)
  have e5 : 0 ≤ (2 * y - Yd) * (4 * Le * ek) :=
    mul_nonneg (sub_nonneg.2 hYd) (mul_nonneg (mul_nonneg (by norm_num) hLe0) hek0)
  have e6 : 0 ≤ (lam - Le * ek) * (8 * y) := mul_nonneg (sub_nonneg.2 hek) (by linarith)
  have e7 : 0 ≤ (Le - R) * (2 * eθ) := mul_nonneg (sub_nonneg.2 hR) (by linarith)
  have e8 : 0 ≤ (2 * y - h12) * lam := mul_nonneg (sub_nonneg.2 h12y) hlam
  nlinarith [e1, e2, e3, e4, e5, e6, e7, e8, heθ]

lemma root_numS3 (R Le Yd y Bc Lg lam Dd q h12 : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ Le)
    (hYd0 : 0 ≤ Yd) (hYd : Yd ≤ 2 * y) (hBc : 0 ≤ Bc) (hLg0 : 0 ≤ Lg) (hLeg : Le * Lg ≤ lam)
    (hDq0 : 0 ≤ Dd * q) (hF3 : 2 * (Le * (Dd * q)) ≤ h12 * lam) (h12y : h12 ≤ 2 * y)
    (hlam : 0 ≤ lam) (hy : 0 ≤ y) :
    R * (2 * Yd * (Bc * Lg) + Dd * q) ≤ (4 * Bc + 1) * y * lam := by
  have hLe0 : 0 ≤ Le := hR0.trans hR
  have e1 : 0 ≤ (Le - R) * (2 * Yd * Bc * Lg) :=
    mul_nonneg (sub_nonneg.2 hR) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hYd0) hBc) hLg0)
  have e2 : 0 ≤ (2 * y - Yd) * (2 * Le * Bc * Lg) :=
    mul_nonneg (sub_nonneg.2 hYd) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLe0) hBc) hLg0)
  have e3 : 0 ≤ (lam - Le * Lg) * (4 * Bc * y) :=
    mul_nonneg (sub_nonneg.2 hLeg) (mul_nonneg (mul_nonneg (by norm_num) hBc) hy)
  have e4 : 0 ≤ (Le - R) * (Dd * q) := mul_nonneg (sub_nonneg.2 hR) hDq0
  have e5 : 0 ≤ (2 * y - h12) * lam := mul_nonneg (sub_nonneg.2 h12y) hlam
  nlinarith [e1, e2, e3, e4, e5, hF3]

lemma root_signed_sum {ι τ : Type*} (I : Finset ι) (J : ι → Finset τ) (s : ι → τ → ℕ)
    (Z : ι → τ → ℂ) (B : ℝ) (_hB : 0 ≤ B) (hZ : ∀ i ∈ I, ∀ j ∈ J i, ‖Z i j‖ ≤ B) :
    ‖∑ i ∈ I, ∑ j ∈ J i, ((-1 : ℂ) ^ (s i j)) * Z i j‖ ≤ (∑ i ∈ I, ((J i).card : ℝ)) * B := by
  calc ‖∑ i ∈ I, ∑ j ∈ J i, ((-1 : ℂ) ^ (s i j)) * Z i j‖
      ≤ ∑ i ∈ I, ‖∑ j ∈ J i, ((-1 : ℂ) ^ (s i j)) * Z i j‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ J i, ‖((-1 : ℂ) ^ (s i j)) * Z i j‖ :=
        sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ J i, B := sum_le_sum fun i hi => sum_le_sum fun j hj => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hZ i hi j hj
    _ = (∑ i ∈ I, ((J i).card : ℝ)) * B := by
        simp only [sum_const, nsmul_eq_mul]; rw [sum_mul]

lemma root_atInt_disc (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (z : ℤ) : ‖Mob.atInt f z‖ ≤ 1 :=
  Opus1032Glue.atInt_disc f hf z

set_option maxHeartbeats 4000000 in
theorem rootChowla : MobPlan.RootChowla := by
  intro hAmp hForms hMarked hSieve hBand hDyadic hSplit hCof hV
  intro η a1 a2 b1 b2 hη0 hη1 ha1 ha2 hdet
  obtain ⟨c, κ, θ, θ', β, ε, hc2, hκ, hθ, hθθ', hθ'κ, hβ, hκθ, hθ1, hε, hβη, hβθ, hε2, hγ⟩ :=
    params η hη0 hη1
  have hs : 0 < 1 - η := by linarith
  have hc1 : (1 : ℝ) ≤ c := by linarith
  -- the reduced forms
  have hu : MobPlan.dil a1 a2 * Nat.gcd a1 a2 = a1 := Nat.div_mul_cancel (Nat.gcd_dvd_left a1 a2)
  have hv : MobPlan.dil a2 a1 * Nat.gcd a1 a2 = a2 := by
    unfold MobPlan.dil; rw [Nat.gcd_comm a1 a2]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left a2 a1)
  have hfa1 : 1 ≤ MobPlan.dil a2 a1 := by
    rcases Nat.eq_zero_or_pos (MobPlan.dil a2 a1) with h | h
    · rw [h, zero_mul] at hv; omega
    · exact h
  have hfa2 : 1 ≤ MobPlan.dil a1 a2 := by
    rcases Nat.eq_zero_or_pos (MobPlan.dil a1 a2) with h | h
    · rw [h, zero_mul] at hu; omega
    · exact h
  have hkey : ((Nat.gcd a1 a2 : ℕ) : ℤ) * MobPlan.Delta a1 a2 b1 b2 = (a2 : ℤ) * b1 - (a1 : ℤ) * b2 := by
    unfold MobPlan.Delta
    have h1 : ((MobPlan.dil a1 a2 : ℕ) : ℤ) * ((Nat.gcd a1 a2 : ℕ) : ℤ) = (a1 : ℤ) := by exact_mod_cast hu
    have h2 : ((MobPlan.dil a2 a1 : ℕ) : ℤ) * ((Nat.gcd a1 a2 : ℕ) : ℤ) = (a2 : ℤ) := by exact_mod_cast hv
    rw [← h1, ← h2]; ring
  have hΔ : MobPlan.Delta a1 a2 b1 b2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hkey; apply hdet; linarith
  have hΔ' : MobPlan.Delta a2 a1 b2 b1 ≠ 0 := by
    have : MobPlan.Delta a2 a1 b2 b1 = -MobPlan.Delta a1 a2 b1 b2 := by unfold MobPlan.Delta; ring
    rw [this]; exact neg_ne_zero.mpr hΔ
  -- the two applications of MarkedTerm, BandProduct, AmpBridge (iv)
  obtain ⟨K1, hK1, hMT1⟩ := hMarked hCof c κ θ θ' β 2 (MobPlan.dil a2 a1) hc2 hκ hθ hθθ' hθ'κ hβ
    (by norm_num) hfa1
  obtain ⟨C1, X1, hC1⟩ := hMT1 (MobPlan.Delta a1 a2 b1 b2) (a1 + b1.natAbs) hΔ
  obtain ⟨K2, hK2, hMT2⟩ := hMarked hCof c κ θ θ' β 2 (MobPlan.dil a1 a2) hc2 hκ hθ hθθ' hθ'κ hβ
    (by norm_num) hfa2
  obtain ⟨C2, X2, hC2⟩ := hMT2 (MobPlan.Delta a2 a1 b2 b1) (a2 + b2.natAbs) hΔ'
  obtain ⟨CB, XB, hCB⟩ := hBand hV c κ θ hc2 hκ hκθ (K1 + K2) ε hε
  obtain ⟨Q1, hQ1⟩ := hAmp.2.2.2.1 a1 b1 κ θ c ha1 hκ hc1
  obtain ⟨Q2, hQ2⟩ := hAmp.2.2.2.1 a2 b2 κ θ c ha2 hκ hc1
  -- constants
  set Jz : ℤ := (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) with hJz
  have hJz0 : Jz ≠ 0 := by
    have h1 : (a1 : ℤ) ≠ 0 := by exact_mod_cast (show a1 ≠ 0 by omega)
    have h2 : (a2 : ℤ) ≠ 0 := by exact_mod_cast (show a2 ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero h1 h2) (sub_ne_zero.mpr hdet)
  set Bc : ℝ := max CB 1 with hBc
  set C1' : ℝ := max C1 1 with hC1'
  set C2' : ℝ := max C2 1 with hC2'
  set D1 : ℕ := a1 + b1.natAbs with hD1
  set D2 : ℕ := a2 + b2.natAbs with hD2
  have hBc0 : 0 ≤ Bc := le_trans zero_le_one (le_max_right _ _)
  have hC1'0 : 0 ≤ C1' := le_trans zero_le_one (le_max_right _ _)
  have hC2'0 : 0 ≤ C2' := le_trans zero_le_one (le_max_right _ _)
  have hev := (asymp κ θ ε (1 - η) Bc (4 * (1 + |(b1 : ℝ)| + |(b2 : ℝ)|)) ((Jz.natAbs : ℝ) + 2)
    hκ hθ hθ1 hε hs).and
    ((eventually_ge_atTop (max (max X1 X2) (max XB (max Q1 Q2)))).and (eventually_gt_atTop (1 : ℝ)))
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hev
  set Cloc : ℝ := ((a2 : ℝ) * C1' * (D1 : ℝ) + 10) + 2 ^ K1 * ((a1 : ℝ) * C2' * (D2 : ℝ) + 10) +
    (4 * Bc + 1) with hCloc
  refine ⟨Cloc + 1, x0, ?_⟩
  intro x hx f g hf hg hfg
  obtain ⟨⟨hL1, h13, hHc, hJ, hlev, hF1, hF2, hF3, hF4⟩, hxmax, hx1⟩ := hx0 x hx
  have hxX1 : X1 ≤ x := le_trans (le_max_of_le_left (le_max_left _ _)) hxmax
  have hxX2 : X2 ≤ x := le_trans (le_max_of_le_left (le_max_right _ _)) hxmax
  have hxXB : XB ≤ x := le_trans (le_max_of_le_right (le_max_left _ _)) hxmax
  have hxQ1 : Q1 ≤ x := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hxmax
  have hxQ2 : Q2 ≤ x := le_trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hxmax
  set L : ℝ := Real.log x with hL
  have hLpos : 0 < L := by linarith
  set lam : ℝ := L ^ (-(1 - η)) with hlam
  have hlam0 : 0 ≤ lam := Real.rpow_nonneg hLpos.le _
  -- band facts at this x
  obtain ⟨hbandp, -, -, -⟩ := hAmp.2.2.2.2 x κ θ c hx1 hκ hc1
  have hbig : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, Jz.natAbs + 2 < p := by
    intro p hp
    have h := (hbandp univ p hp).2.1
    have : (Jz.natAbs : ℝ) + 2 < p := lt_of_le_of_lt hJ h
    exact_mod_cast this
  have hnd : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ (p : ℤ) ∣ Jz := by
    intro p hp hdvd
    have h1 : p ∣ Jz.natAbs := Int.natCast_dvd.mp hdvd
    have h2 : p ≤ Jz.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hJz0) h1
    have := hbig p hp
    omega
  have hprime3 : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ,
      2 < p ∧ ¬ (p : ℤ) ∣ (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) :=
    fun p hp => ⟨by have := hbig p hp; omega, hnd p hp⟩
  have hcop2 : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a2 := by
    intro p hp h
    apply hnd p hp
    have h' : (p : ℤ) ∣ (a2 : ℤ) := by exact_mod_cast h
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h' _) _
  have hcop1 : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, ¬ p ∣ a1 := by
    intro p hp h
    apply hnd p hp
    have h' : (p : ℤ) ∣ (a1 : ℤ) := by exact_mod_cast h
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _
  -- prime conditions
  have hβ1 : Real.exp (L ^ (1 - η)) ≤ Real.exp (L ^ β) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 hβη)
  have hβ2 : Real.exp (L ^ θ) ≤ Real.exp (L ^ β) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 hβθ)
  have hgprime : ∀ p : ℕ, p.Prime → Real.exp (L ^ β) < (p : ℝ) → g p = -1 :=
    fun p hp hlt => (hfg p hp (lt_of_le_of_lt hβ1 hlt)).2
  have hfprime : ∀ p : ℕ, p.Prime → Real.exp (L ^ β) < (p : ℝ) → f p = -1 :=
    fun p hp hlt => (hfg p hp (lt_of_le_of_lt hβ1 hlt)).1
  have hWfacts : ∀ W : Finset (Fin (MobPlan.Nstar x κ θ c)),
      Mob.MultD (MobPlan.gW f (MobPlan.PiW x κ θ c W)) ∧
      ∀ p : ℕ, p.Prime → Real.exp (L ^ β) < (p : ℝ) → MobPlan.gW f (MobPlan.PiW x κ θ c W) p = -1 := by
    intro W
    obtain ⟨hWm, hWp⟩ := hSplit.2.2.2 x κ θ c W f hx1 hκ hc1 hf
    refine ⟨hWm, fun p hp hlt => ?_⟩
    rw [hWp p hp (lt_of_le_of_lt hβ2 hlt)]
    exact hfprime p hp hlt
  -- BandProduct at this x
  obtain ⟨hprod, hsum, hcnt, -⟩ := hCB x hxXB
  set P : ℝ := (MobPlan.Nstar x κ θ c : ℝ) + 1 with hP
  have hP1 : 1 ≤ P := by simp [hP]
  have hPP : P ^ K1 * P ^ K2 ≤ L ^ ε := by rw [← pow_add]; exact hcnt
  have hPK1 : P ^ K1 ≤ L ^ ε :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP1)) hPP
  have hPK2 : P ^ K2 ≤ L ^ ε :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)) hPP
  have hLe2 : L ^ ε * L ^ (-(2 : ℝ)) ≤ lam := by
    rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLeg : L ^ ε * L ^ (-(2 * MobPlan.gam0 c κ θ) + ε) ≤ lam := by
    rw [← Real.rpow_add hLpos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hcount1 : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K1).card : ℝ) ≤ P ^ K1 := by
    have h := (hSplit.2.2.1 x κ θ c K1).2.1
    have h' : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K1).card : ℝ) ≤
        ((MobPlan.Nstar x κ θ c + 1 : ℕ) : ℝ) ^ K1 := by exact_mod_cast h
    simpa [hP] using h'
  have hcount2 : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K2).card : ℝ) ≤ P ^ K2 := by
    have h := (hSplit.2.2.1 x κ θ c K2).2.1
    have h' : (((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powersetCard K2).card : ℝ) ≤
        ((MobPlan.Nstar x κ θ c + 1 : ℕ) : ℝ) ^ K2 := by exact_mod_cast h
    simpa [hP] using h'
  -- the term function
  have ht : ∀ n : ℕ, ‖Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤ 1 := by
    intro n
    rw [norm_mul]
    exact (mul_le_mul (root_atInt_disc g hg.2.2 _) (root_atInt_disc f hf.2.2 _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  -- the bound on one dyadic range
  have hloc : ∀ y : ℝ, x ^ (1 / 2 : ℝ) / 2 ≤ y → 2 * y ≤ x →
      ‖∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
        Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)‖ ≤
        (Cloc * lam) * y := by
    intro y hy1 hy2
    have hsq0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hy0 : 0 ≤ y := by linarith
    have h12y : x ^ (1 / 2 : ℝ) ≤ 2 * y := by linarith
    have hy3 : x ^ (1 / 3 : ℝ) ≤ y / 2 := by linarith
    have hb1 : 0 ≤ |(b1 : ℝ)| := abs_nonneg _
    have hb2 : 0 ≤ |(b2 : ℝ)| := abs_nonneg _
    have hyb1 : 2 * (1 + |(b1 : ℝ)|) ≤ y := by linarith
    have hyb2 : 2 * (1 + |(b2 : ℝ)|) ≤ y := by linarith
    obtain ⟨gA1lo, gA1hi, gA1y, gB1a, gB1b, gA1nn, gpos1, gY12, gYd⟩ :=
      geom a1 b1 ha1 x y hx1.le hy3 hyb1 hy2
    obtain ⟨gA2lo, gA2hi, gA2y, gB2a, gB2b, gA2nn, gpos2, -, -⟩ :=
      geom a2 b2 ha2 x y hx1.le hy3 hyb2 hy2
    set Y1 : ℕ := ⌊y⌋₊ with hY1
    set Y2 : ℕ := ⌊2 * y⌋₊ with hY2
    set A1 : ℤ := (a1 : ℤ) * (Y1 : ℤ) + b1 with hA1
    set A2 : ℤ := (a2 : ℤ) * (Y1 : ℤ) + b2 with hA2
    set Yd : ℝ := ((Y2 - Y1 : ℕ) : ℝ) with hYd
    have hYd0 : 0 ≤ Yd := Nat.cast_nonneg _
    have hA1R : (0 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast gA1nn
    have hA2R : (0 : ℝ) ≤ (A2 : ℝ) := by exact_mod_cast gA2nn
    have hpos : ∀ n ∈ Ioc Y1 Y2, 0 < (a1 : ℤ) * (n : ℤ) + b1 ∧ 0 < (a2 : ℤ) * (n : ℤ) + b2 :=
      fun n hn => ⟨gpos1 n hn, gpos2 n hn⟩
    rw [split_identity hSplit x κ θ c K1 K2 a1 a2 b1 b2 (Ioc Y1 Y2) f g hpos]
    set Lm2 : ℝ := L ^ (-(2 : ℝ)) with hLm2
    have hLm20 : 0 ≤ Lm2 := Real.rpow_nonneg hLpos.le _
    set ek : ℝ := Real.exp (-(L ^ κ)) with hek
    set eθ : ℝ := Real.exp (L ^ θ) with heθ
    -- S1
    set U1 : ℝ := C1' * (A1 : ℝ) * Lm2 with hU1
    set E2 : ℝ := 2 * Yd * ek + eθ with hE2
    have hU10 : 0 ≤ U1 := mul_nonneg (mul_nonneg hC1'0 hA1R) hLm20
    have hE20 : 0 ≤ E2 := by positivity
    have hbound1 : ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
        T.card = K1 → MobPlan.TData x κ θ c T X →
        ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a2),
        ‖∑ N ∈ Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1),
          Mob.atInt g N *
            TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi f ψ))
              (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f))
              (((MobPlan.dil a2 a1 : ℤ) * N - MobPlan.Delta a1 a2 b1 b2).toNat)‖ ≤ U1 := by
      intro T X hTc hX r ψ
      have hT1 : 1 ≤ T.card := hTc ▸ hK1
      have hγT := (hAmp.2.2.1 x κ θ c hx1.le hc1 T X hT1 hX f hf.2.2).2.2
      have h := hC1 x hxX1 A1 ((a1 : ℤ) * (Y2 : ℤ) + b1) gA1lo gA1hi gB1a gB1b T X hTc hX
        (MobPlan.xiPsi f ψ) (MobPlan.gamR (MobPlan.dil a1 a2) a2 b2 r (MobPlan.gamT x κ θ c T f)) g
        (Opus1032Glue.xiPsi_disc f hf.2.2 ψ) (Opus1032Glue.gamR_disc _ _ _ _ _ hγT) hg hgprime
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA1R) hLm20
    have hS1 := Opus1032Glue.high_marked_bound hAmp hForms x κ θ c hx1 hκ hc1 a1 a2 b1 b2 ha1 ha2
      Y1 Y2 K1 hK1 gA2nn hcop2 f g hf hg.2.2 U1 E2 (P ^ K1) hU10 hE20 hcount1
      (fun T => hQ2 x hxQ2 T Y1 Y2 gA2nn) hbound1
    have hS1' : (P ^ K1) * ((a2 : ℝ) * U1 + 2 * E2) ≤ ((a2 : ℝ) * C1' * (D1 : ℝ) + 10) * y * lam :=
      root_numT (P ^ K1) (L ^ ε) (a2 : ℝ) C1' (A1 : ℝ) (D1 : ℝ) y Lm2 lam ek eθ (x ^ (1 / 2 : ℝ)) Yd
        (by positivity) hPK1 (Nat.cast_nonneg _) hC1'0 hA1R gA1y (Nat.cast_nonneg _) hy0 hLm20 hLe2
        (Real.exp_pos _).le hF1 (Real.exp_pos _).le hF2 h12y hYd0 gYd hlam0
    -- S2
    set U2 : ℝ := C2' * (A2 : ℝ) * Lm2 with hU2
    set E1 : ℝ := 2 * Yd * ek + eθ with hE1
    have hU20 : 0 ≤ U2 := mul_nonneg (mul_nonneg hC2'0 hA2R) hLm20
    have hE10 : 0 ≤ E1 := by positivity
    have hbound2 : ∀ h : ℕ → ℂ, Mob.MultD h →
        (∀ p : ℕ, p.Prime → Real.exp (L ^ β) < (p : ℝ) → h p = -1) →
        ∀ (T : Finset (Fin (MobPlan.Nstar x κ θ c))) (X : Dirty.Data),
        T.card = K2 → MobPlan.TData x κ θ c T X →
        ∀ (r : ℕ) (ψ : DirichletCharacter ℂ a1),
        ‖∑ N ∈ Ioc ((a2 : ℤ) * (Y1 : ℤ) + b2) ((a2 : ℤ) * (Y2 : ℤ) + b2),
          Mob.atInt h N *
            TypeI.Fb X (EngineEnd.sig (MobPlan.xiPsi g ψ))
              (MobPlan.gamR (MobPlan.dil a2 a1) a1 b1 r (MobPlan.gamT x κ θ c T g))
              (((MobPlan.dil a1 a2 : ℤ) * N - MobPlan.Delta a2 a1 b2 b1).toNat)‖ ≤ U2 := by
      intro h hm hp T X hTc hX r ψ
      have hT1 : 1 ≤ T.card := hTc ▸ hK2
      have hγT := (hAmp.2.2.1 x κ θ c hx1.le hc1 T X hT1 hX g hg.2.2).2.2
      have h' := hC2 x hxX2 A2 ((a2 : ℤ) * (Y2 : ℤ) + b2) gA2lo gA2hi gB2a gB2b T X hTc hX
        (MobPlan.xiPsi g ψ) (MobPlan.gamR (MobPlan.dil a2 a1) a1 b1 r (MobPlan.gamT x κ θ c T g)) h
        (Opus1032Glue.xiPsi_disc g hg.2.2 ψ) (Opus1032Glue.gamR_disc _ _ _ _ _ hγT) hm hp
      refine h'.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA2R) hLm20
    set B2 : ℝ := P ^ K2 * ((a1 : ℝ) * U2 + 2 * E1) with hB2
    have hB20 : 0 ≤ B2 := by positivity
    have hZ : ∀ T' ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K1),
        ∀ U ∈ T'.powerset,
        ‖∑ n ∈ Ioc Y1 Y2, if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)
            then Mob.atInt (MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))))
                ((a2 : ℤ) * (n : ℤ) + b2) * g (((a1 : ℤ) * (n : ℤ) + b1).toNat) else 0‖ ≤ B2 := by
      intro T' _ U _
      obtain ⟨hWm, hWp⟩ := hWfacts (U ∪ (univ \ T'))
      exact Opus1032Glue.high_marked_bound hAmp hForms x κ θ c hx1 hκ hc1 a2 a1 b2 b1 ha2 ha1
        Y1 Y2 K2 hK2 gA1nn hcop1 g (MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))))
        hg hWm.2.2 U2 E1 (P ^ K2) hU20 hE10 hcount2
        (fun T => hQ1 x hxQ1 T Y1 Y2 gA1nn) (hbound2 _ hWm hWp)
    have hS2 : ‖∑ T' ∈ (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K1),
        ∑ U ∈ T'.powerset, ((-1 : ℂ) ^ U.card) *
          ∑ n ∈ Ioc Y1 Y2, if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)
            then Mob.atInt (MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))))
                ((a2 : ℤ) * (n : ℤ) + b2) * g (((a1 : ℤ) * (n : ℤ) + b1).toNat) else 0‖ ≤
        ((2 * MobPlan.Nstar x κ θ c + 2 : ℕ) : ℝ) ^ K1 * B2 := by
      have key := root_signed_sum
        ((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K1))
        (fun T' => T'.powerset) (fun _ U => U.card)
        (fun T' U => ∑ n ∈ Ioc Y1 Y2,
          if K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)
            then Mob.atInt (MobPlan.gW f (MobPlan.PiW x κ θ c (U ∪ (univ \ T'))))
                ((a2 : ℤ) * (n : ℤ) + b2) * g (((a1 : ℤ) * (n : ℤ) + b1).toNat) else 0) B2 hB20 hZ
      refine key.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hB20
      have h := (hSplit.2.2.1 x κ θ c K1).2.2
      exact_mod_cast h
    have hS2' : ((2 * MobPlan.Nstar x κ θ c + 2 : ℕ) : ℝ) ^ K1 * B2 ≤
        2 ^ K1 * (((a1 : ℝ) * C2' * (D2 : ℝ) + 10) * y * lam) := by
      have h2P : ((2 * MobPlan.Nstar x κ θ c + 2 : ℕ) : ℝ) = 2 * P := by push_cast [hP]; ring
      rw [h2P, mul_pow, hB2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_assoc]
      exact root_numT (P ^ K1 * P ^ K2) (L ^ ε) (a1 : ℝ) C2' (A2 : ℝ) (D2 : ℝ) y Lm2 lam ek eθ
        (x ^ (1 / 2 : ℝ)) Yd (by positivity) hPP (Nat.cast_nonneg _) hC2'0 hA2R gA2y (Nat.cast_nonneg _)
        hy0 hLm20 hLe2 (Real.exp_pos _).le hF1 (Real.exp_pos _).le hF2 h12y hYd0 gYd hlam0
    -- S3
    have hD1' : (1 : ℝ) ≤ Real.exp (L / 4) := Real.one_le_exp (by positivity)
    have hPb0 : 0 ≤ Bc * L ^ (-(2 * MobPlan.gam0 c κ θ) + ε) :=
      mul_nonneg hBc0 (Real.rpow_nonneg hLpos.le _)
    have hlevel : 8 * ∑ p ∈ MobPlan.bandPrimes x κ θ c univ, Real.log p / p ≤
        Real.log (Real.exp (L / 4)) := by
      rw [Real.log_exp]
      have h1 : CB * L ^ θ ≤ Bc * L ^ θ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hLpos.le _)
      linarith
    have hPb : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card ≤ K1 + K2 →
        ∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), (1 - 2 / (p : ℝ)) ≤
          Bc * L ^ (-(2 * MobPlan.gam0 c κ θ) + ε) :=
      fun T' h => (hprod T' h).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hLpos.le _))
    have hS3 := s3_bound hAmp hSplit hSieve x κ θ c hx1 hκ hc1 K1 K2 a1 a2 b1 b2 Y1 Y2
      (Real.exp (L / 4)) (Bc * L ^ (-(2 * MobPlan.gam0 c κ θ) + ε)) hD1' hPb0 hlevel hprime3 hpos hPb
      (fun n => Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2)) ht
    rw [Real.log_exp] at hS3
    have hS3' : P ^ K1 * P ^ K2 *
        (2 * Yd * (Bc * L ^ (-(2 * MobPlan.gam0 c κ θ) + ε)) + Real.exp (L / 4) * (1 + L / 4) ^ 6) ≤
        (4 * Bc + 1) * y * lam :=
      root_numS3 (P ^ K1 * P ^ K2) (L ^ ε) Yd y Bc (L ^ (-(2 * MobPlan.gam0 c κ θ) + ε)) lam
        (Real.exp (L / 4)) ((1 + L / 4) ^ 6) (x ^ (1 / 2 : ℝ)) (by positivity) hPP hYd0 gYd hBc0
        (Real.rpow_nonneg hLpos.le _) hLeg (by positivity) hF3 h12y hlam0 hy0
    -- total
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have e1 := hS1.trans hS1'
    have e2 := hS2.trans hS2'
    have e3 := hS3.trans hS3'
    beta_reduce at e3
    have : (Cloc * lam) * y = ((a2 : ℝ) * C1' * (D1 : ℝ) + 10) * y * lam +
        2 ^ K1 * (((a1 : ℝ) * C2' * (D2 : ℝ) + 10) * y * lam) + (4 * Bc + 1) * y * lam := by
      rw [hCloc]; ring
    rw [this]
    linarith
  -- DyadicSum and the final constant
  have hfin := hDyadic
    (fun n => Mob.atInt g ((a1 : ℤ) * (n : ℤ) + b1) * Mob.atInt f ((a2 : ℤ) * (n : ℤ) + b2))
    x (Cloc * lam) hx1.le ht hloc
  have hexp : -(1 : ℝ) + η = -(1 - η) := by ring
  rw [hexp]
  calc _ ≤ x ^ (1 / 2 : ℝ) + Cloc * lam * x := hfin
    _ ≤ x * lam + Cloc * lam * x := by linarith
    _ = (Cloc + 1) * x * lam := by ring

end Opus1032
