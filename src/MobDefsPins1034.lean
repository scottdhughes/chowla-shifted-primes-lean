import MobPinsBase1034

open Finset
namespace MobPins1034
open MobPlan

theorem bw_zero (x κ c : ℝ) : bw x κ c 0 = Real.log x ^ κ := by
  simp [bw]

theorem bw_succ (x κ c : ℝ) (i : ℕ) :
    bw x κ c (i+1) = 8*c*bw x κ c i := by
  simp only [bw, pow_succ]
  ring

theorem bw_sixteen (i : ℕ) :
    bw (Real.exp 16) (1/2) 2 i = 4 * (16:ℝ)^i := by
  norm_num [bw, Real.log_exp, ← Real.sqrt_eq_rpow]

theorem nstar_one : Nstar (Real.exp 16) (1/2) 1 2 = 1 := by
  have hx : 1 < Real.exp 16 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h0 := nstar_iff (Real.exp 16) (1/2) 1 2 hx (by norm_num) 0
  have h1 := nstar_iff (Real.exp 16) (1/2) 1 2 hx (by norm_num) 1
  norm_num [bw_sixteen, Real.log_exp] at h0 h1
  omega

theorem nstar_two : Nstar (Real.exp 16) (1/2) 2 2 = 2 := by
  have hx : 1 < Real.exp 16 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h1 := nstar_iff (Real.exp 16) (1/2) 2 2 hx (by norm_num) 1
  have h2 := nstar_iff (Real.exp 16) (1/2) 2 2 hx (by norm_num) 2
  norm_num [bw_sixteen, Real.log_exp, Real.rpow_two] at h1 h2
  omega

theorem exp_two_bounds : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  have hlow : (27:ℝ)/10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhigh : Real.exp 1 < (11:ℝ)/4 := by linarith [Real.exp_one_lt_d9]
  have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [heq]
  constructor <;> nlinarith

theorem band_three_five_seven : band (Real.exp 1) 1 2 0 = {3,5,7} := by
  classical
  have hb : bw (Real.exp 1) 1 2 0 = 1 := by norm_num [bw]
  have hlo := Real.exp_one_gt_two
  have hhi := Real.exp_one_lt_three
  obtain ⟨hlo2,hhi2⟩ := exp_two_bounds
  ext p
  rw [band_mem, hb]
  norm_num only [mul_one]
  constructor
  · rintro ⟨hp, hl, hu⟩
    have hp2 : 2 < p := by exact_mod_cast hlo.trans hl
    have hp8 : p < 8 := by exact_mod_cast hu.trans_lt hhi2
    interval_cases p <;> norm_num at *
  · intro hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num; linarith, by norm_num; linarith⟩

theorem tdata_consequences (x κ θ c : ℝ) (T : Finset (Fin (Nstar x κ θ c)))
    (X : Dirty.Data) (h : TData x κ θ c T X) :
    X.K = T.card ∧ ∀ j : Fin X.K, ∃ i ∈ T, X.band j = bands x κ θ c i := by
  classical
  obtain ⟨e, he, him, hb⟩ := h
  constructor
  · have hh := congrArg Finset.card him
    simpa only [Finset.card_image_of_injective _ he.injective,
      Finset.card_univ, Fintype.card_fin] using hh
  · intro j
    refine ⟨e j, ?_, (hb j).1⟩
    rw [← him]
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩

theorem bandPrimes_mem (x κ θ c : ℝ) (W : Finset (Fin (Nstar x κ θ c))) (p : ℕ) :
    p ∈ bandPrimes x κ θ c W ↔ ∃ i ∈ W, p ∈ band x κ c i := by
  classical
  simp only [bandPrimes, mem_biUnion, bands]

theorem gamma_half : gam0 8 0 1 = 1/2 := by
  have hn : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hl : Real.log (8*8) = 2 * Real.log 8 := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    ring
  change (1-0)*Real.log 8 / Real.log (8*8) = 1/2
  rw [hl]
  field_simp
  norm_num

theorem main : MobPlan.DefsPins := by
  refine ⟨bw_zero, bw_succ, nstar_iff, nstar_one, nstar_two, band_mem,
    band_three_five_seven, tdata_exists, tdata_consequences, bandPrimes_mem,
    ?_, ?_, ?_, ?_, ?_, ?_, gamma_half⟩
  · norm_num [dil]
  · norm_num [dil]
  · norm_num [Delta, dil]
  · norm_num [Delta, dil]
  · intro γ
    norm_num [gamR, Int.ModEq]
  · intro f
    norm_num [gW, Nat.Coprime]

end MobPins1034
