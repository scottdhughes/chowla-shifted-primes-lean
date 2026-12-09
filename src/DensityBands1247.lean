import WeightedPlan
import MobBands1017
import BandProductCount1030

namespace Sol1247Bands
open Finset

theorem nstar_count (x c κ θ : ℝ) (hc : 1 < c) (hL : 1 ≤ Real.log x) :
    MobPlan.Nstar x κ θ c = BandPort1030.count c κ θ (Real.log x) := by
  unfold MobPlan.Nstar
  have hs : {i : ℕ | c * MobPlan.bw x κ c i ≤ Real.log x ^ θ} =
      (↑(Finset.range (BandPort1030.count c κ θ (Real.log x))) : Set ℕ) := by
    ext i
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range,
      MobPlan.bw, BandPort1030.width] using
      (BandPort1030.CountLocal.count_index c κ θ (Real.log x) hc hL i).symm
  rw [hs, Set.ncard_coe_finset, Finset.card_range]

theorem count_error (x c κ θ : ℝ) (hc : 1 < c) (hκθ : κ < θ)
    (hL : 1 ≤ Real.log x) :
    |(MobPlan.Nstar x κ θ c : ℝ) -
      (θ - κ) * Real.log (Real.log x) / Real.log (8*c)| ≤ 1 := by
  rw [nstar_count x c κ θ hc hL]
  have hb := BandPort1030.CountLocal.count_bounds c κ θ (Real.log x) hc hκθ hL
  have hr := BandPort1030.CountLocal.rho_lt_one c hc
  have hr0 : 0 ≤ BandPort1030.rho c :=
    div_nonneg (Real.log_pos hc).le (BandPort1030.CountLocal.log_ratio_pos c hc).le
  change |(BandPort1030.count c κ θ (Real.log x) : ℝ) -
    BandPort1030.t c κ θ (Real.log x)| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem band_density (x c κ θ E0 δ : ℝ) (F : ℕ → ℝ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : θ ≤ 1) (hx : Real.exp 1 ≤ x)
    (hden : Weighted.Density F δ E0 x) (i : Fin (MobPlan.Nstar x κ θ c)) :
    δ * Real.log c - E0 ≤ ∑ q ∈ MobPlan.bands x κ θ c i, F q / (q : ℝ) := by
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx
  have hL : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  let w := MobPlan.bw x κ c i
  have hw1 : 1 ≤ w := by
    have ha : 1 ≤ Real.log x ^ κ := Real.one_le_rpow hL hκ.le
    have hb : 1 ≤ (8*c) ^ (i : ℕ) := one_le_pow₀ (by linarith)
    dsimp [w, MobPlan.bw]
    nlinarith [mul_le_mul_of_nonneg_left hb (ha.trans' (by norm_num : (0 : ℝ) ≤ 1))]
  have hw : 0 < w := by linarith
  have hy : 2 ≤ Real.exp w := by have := Real.add_one_le_exp w; linarith
  have hyy : Real.exp w < Real.exp (c*w) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have htop : c*w ≤ Real.log x ^ θ :=
    (MobProbe1017.nstar_iff x κ θ c hx1 (by linarith) i).mp i.isLt
  have ht : Real.log x ^ θ ≤ Real.log x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hθ
  have hyx : Real.exp (c*w) ≤ x := by
    calc
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (htop.trans ht)
      _ = x := Real.exp_log (by linarith)
  have hs : MobPlan.bands x κ θ c i =
      (Icc 1 ⌊Real.exp (c*w)⌋₊).filter
        (fun q : ℕ => q.Prime ∧ Real.exp w < (q : ℝ)) := by
    ext q
    dsimp only [w]
    simp only [MobPlan.bands, MobPlan.band, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hf, hp, hl⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp, hl⟩
    · rintro ⟨⟨_, hf⟩, hp, hl⟩
      exact ⟨by omega, hp, hl⟩
  have hr : Real.log (Real.log (Real.exp (c*w)) / Real.log (Real.exp w)) =
      Real.log c := by
    rw [Real.log_exp, Real.log_exp, mul_div_cancel_right₀ _ hw.ne']
  have h := hden (Real.exp w) (Real.exp (c*w)) hy hyy hyx
  rwa [hr, ← hs] at h

theorem densityBands : WPlan.DensityBands := by
  classical
  intro c κ θ E0 Cd K0 hc hκ hκθ hθ hE
  let A : ℝ := max Cd 0 * ((K0 : ℝ)+1) * Real.log c + E0
  refine ⟨Real.exp A, Real.exp 1, Real.exp_pos A, ?_⟩
  intro x hx F δ _ hδ hδC hden
  have hb := band_density x c κ θ E0 δ F hc hκ hθ hx hden
  refine ⟨hb, ?_⟩
  intro T hT
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx
  have hL : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log x := by linarith
  have hlc : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  let t : ℝ := (θ-κ)*Real.log (Real.log x)/Real.log (8*c)
  let I := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))) \ T
  let M : ℝ := ∑ q ∈ MobPlan.bandPrimes x κ θ c I, F q / (q : ℝ)
  have hsum : M = ∑ i ∈ I, ∑ q ∈ MobPlan.bands x κ θ c i, F q / (q : ℝ) := by
    apply sum_biUnion
    intro i hi j hj hij
    exact MobProbe1017.disjoint_bands x κ θ c hx1.le (by linarith) i j hij
  have hm : (I.card : ℝ) * (δ*Real.log c-E0) ≤ M := by
    rw [hsum]
    calc
      _ = ∑ _i ∈ I, (δ*Real.log c-E0) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i _ => hb i)
  have hTle : T.card ≤ MobPlan.Nstar x κ θ c := by
    simpa using card_le_card (subset_univ T)
  have hI : (I.card : ℝ) = (MobPlan.Nstar x κ θ c : ℝ) - T.card := by
    dsimp [I]
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, Nat.cast_sub hTle]
  have hTc : (T.card : ℝ) ≤ K0 := by exact_mod_cast hT
  have hn := abs_le.mp (count_error x c κ θ (by linarith) hκθ hL)
  change -1 ≤ (MobPlan.Nstar x κ θ c : ℝ)-t ∧
    (MobPlan.Nstar x κ θ c : ℝ)-t ≤ 1 at hn
  have hd : 0 ≤ δ*Real.log c := mul_nonneg hδ hlc
  have hm' : (δ*Real.log c-E0)*t - δ*((K0 : ℝ)+1)*Real.log c-E0 ≤ M := by
    rw [hI] at hm
    have hr := mul_nonneg hd (sub_nonneg.mpr hTc)
    have hn1 := mul_nonneg hd (by linarith [hn.1] : 0 ≤ (MobPlan.Nstar x κ θ c : ℝ)-(t-1))
    have hn2 := mul_nonneg hE (by linarith [hn.2] : 0 ≤ t+1-(MobPlan.Nstar x κ θ c : ℝ))
    have hTr := mul_nonneg hE (Nat.cast_nonneg T.card)
    nlinarith
  have hδA : δ*((K0 : ℝ)+1)*Real.log c+E0 ≤ A := by
    dsimp [A]
    have hdC : δ ≤ max Cd 0 := hδC.trans (le_max_left _ _)
    have hK : 0 ≤ (K0 : ℝ)+1 := by positivity
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC hK) hlc
    linarith
  change Real.exp (-M) ≤ Real.exp A *
    Real.log x ^ (-(δ*MobPlan.gam0 c κ θ)+E0*(θ-κ)/Real.log (8*c))
  rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have heq : A+Real.log (Real.log x)*
      (-(δ*MobPlan.gam0 c κ θ)+E0*(θ-κ)/Real.log (8*c)) =
      A-(δ*Real.log c-E0)*t := by
    dsimp [MobPlan.gam0, t]
    ring
  rw [heq]
  linarith

end Sol1247Bands
