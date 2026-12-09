import SqUnmarkedBands1434

namespace SqUnmarked1434
open Finset Classical Filter
open scoped Topology
set_option maxHeartbeats 800000

 theorem main (hUnm : WPlan.UnmarkedW) (hDB : WPlan.DensityBands) (hVF : SqModel.VwFactor) :
    SqPlan.UnmarkedModel := by
  intro hBrun hDCC hBS c κ θ E0 ν hc hκ hκθ hθ hE hν
  obtain ⟨KU, XU, hU⟩ := hUnm hBrun hDCC 2 1 ν (by norm_num) le_rfl
  obtain ⟨D, XD, hDpos, hD⟩ := hDB c κ θ E0 (1/2) 0 hc hκ hκθ hθ.le hE
  obtain ⟨Cs, hCs⟩ := prime_sum_upper hBS
  obtain ⟨XG, hG⟩ := eventually_atTop.mp (large θ XU hθ)
  let K := B ν * (3 * max KU 0 * Real.exp Cs * D)
  refine ⟨K, max 3 (max XD XG), ?_⟩
  intro x hx hDen y hy1 hy2 w
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxD : XD ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxG : XG ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL1, hL2, hscale, hband⟩ := hG x hxG
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := by linarith
  have hy3 : 3 ≤ y := (le_max_right XU 3).trans (hscale.trans hy1)
  have hy0 : 0 < y := by linarith
  have hXUy : XU ≤ y := (le_max_left XU 3).trans (hscale.trans hy1)
  have hly : Real.log x / 3 ≤ Real.log y := by
    have hh := Real.log_le_log (by positivity : 0 < x^(1/2 : ℝ)/2) hy1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0] at hh
    linarith
  have hly0 : 0 < Real.log y := by linarith
  let P := MobPlan.bandPrimes x κ θ c univ
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (band_facts x κ θ c hx1 hc p hp).1
  have hPy : ∀ p ∈ P, (p : ℝ) ≤ y := fun p hp =>
    (band_facts x κ θ c hx1 hc p hp).2.trans (hband.trans hy1)
  have hfilt : (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p ∈ P) = P := by
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · intro h; exact h.2.2
    · intro hp
      exact ⟨⟨(hP p hp).one_le, Nat.le_floor (hPy p hp)⟩, hP p hp, hp⟩
  have hUb := (hU y hXUy (F ν w) P 3 (F_mult ν w) (F_le_tau ν w) hP le_rfl hy3).1
  simp only [Nat.cast_one, one_mul] at hUb
  rw [hfilt] at hUb
  have hscaleRatio : y / Real.log y ≤ 3 * (y / Real.log x) := by
    rw [div_le_iff₀ hly0]
    have hm := mul_le_mul_of_nonneg_left hly (show 0 ≤ 3 * (y / Real.log x) by positivity)
    have heq : 3 * (y / Real.log x) * (Real.log x / 3) = y := by field_simp
    linarith
  have hsub : (Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hy2)⟩, hp.2⟩
  have hsumF : ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F ν w p / (p : ℝ) ≤
      1/2 * Real.log (Real.log x) + Cs := by
    apply le_trans _ (hCs ν w x hx3)
    exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      div_nonneg ((F_mult ν w).2.2 p) (Nat.cast_nonneg p))
  have hprimeExp : Real.exp (∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F ν w p / (p : ℝ)) ≤
      Real.exp Cs * Real.log x ^ (1/2 : ℝ) := by
    calc _ ≤ Real.exp (1/2 * Real.log (Real.log x) + Cs) := Real.exp_le_exp.mpr hsumF
      _ = _ := by
        rw [Real.exp_add, Real.rpow_def_of_pos hL]
        rw [show (1/2 : ℝ) * Real.log (Real.log x) = Real.log (Real.log x) * (1/2) by ring]
        exact mul_comm _ _
  have hsumLower : ∑ p ∈ P, Sq.b p / (p : ℝ) ≤ ∑ p ∈ P, F ν w p / (p : ℝ) := by
    apply sum_le_sum
    intro p hp
    exact div_le_div_of_nonneg_right (b_le_F ν w p) (Nat.cast_nonneg p)
  let s : ℝ := -(1/2 * MobPlan.gam0 c κ θ) + E0 * (θ - κ) / Real.log (8*c)
  have hDenExp : Real.exp (-(∑ p ∈ P, F ν w p / (p : ℝ))) ≤ D * Real.log x ^ s := by
    have hd := (hD x hxD Sq.b (1/2) OwnerSqPins.b_nonneg (by norm_num) le_rfl hDen).2 ∅ (by simp)
    simp only [sdiff_empty] at hd
    exact (Real.exp_le_exp.mpr (neg_le_neg hsumLower)).trans hd
  have hExp : Real.exp ((∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, F ν w p / (p : ℝ)) -
      ∑ p ∈ P, F ν w p / (p : ℝ)) ≤
        (Real.exp Cs * Real.log x ^ (1/2 : ℝ)) * (D * Real.log x ^ s) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hprimeExp hDenExp (Real.exp_nonneg _) (by positivity)
  have hUfinal : (∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
      Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F ν w m else 0)
        ((n : ℤ) + ν)) ≤
      max KU 0 * (3 * (y / Real.log x)) *
        ((Real.exp Cs * Real.log x ^ (1/2 : ℝ)) * (D * Real.log x ^ s)) := by
    calc _ ≤ KU * (y / Real.log y) * Real.exp _ := hUb
      _ ≤ max KU 0 * (y / Real.log y) * Real.exp _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max KU 0 * (3 * (y / Real.log x)) *
          ((Real.exp Cs * Real.log x ^ (1/2 : ℝ)) * (D * Real.log x ^ s)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hscaleRatio (le_max_right _ _)) hExp
          (Real.exp_nonneg _) (by positivity)
  have hid : B ν * (max KU 0 * (3 * (y / Real.log x)) *
      ((Real.exp Cs * Real.log x ^ (1/2 : ℝ)) * (D * Real.log x ^ s))) =
      K * y * Real.log x ^ (-(1/2 : ℝ) - 1/2 * MobPlan.gam0 c κ θ + E0*(θ-κ)/Real.log (8*c)) := by
    have hpow : Real.log x ^ (-1 : ℝ) * Real.log x ^ (1/2 : ℝ) * Real.log x ^ s =
        Real.log x ^ (-(1/2 : ℝ) - 1/2 * MobPlan.gam0 c κ θ + E0*(θ-κ)/Real.log (8*c)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      dsimp [s]
      ring
    rw [← hpow, div_eq_mul_inv, ← Real.rpow_neg_one (Real.log x)]
    dsimp only [K]
    ring
  calc _ ≤ B ν * (∑ n ∈ Ioc ⌊y⌋₊ ⌊2*y⌋₊,
      Trunc.atR (fun m : ℕ => if Nat.Coprime m (∏ p ∈ P, p) then F ν w m else 0)
        ((n : ℤ) + ν)) := model_sum_le hVF ν hν x κ θ c y w
    _ ≤ B ν * (max KU 0 * (3 * (y / Real.log x)) *
      ((Real.exp Cs * Real.log x ^ (1/2 : ℝ)) * (D * Real.log x ^ s))) :=
      mul_le_mul_of_nonneg_left hUfinal (zero_le_one.trans (B_one_le ν))
    _ = _ := hid

end SqUnmarked1434
