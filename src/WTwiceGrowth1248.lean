import WeightedPlan
import Growth1029

namespace WProof1248
open Filter
open scoped Topology

lemma twice_growth_log (κ θ : ℝ) (B : ℕ) (hk : 0 < κ) (hk1 : κ < 1) (ht : θ < 1) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      Real.exp (L^θ) ≤ (Real.exp (L/2)/2)*Real.exp (-L^κ) ∧
      L^B ≤ Real.exp (L^κ/3) := by
  have hks := MobRootLocal1029.rpow_linear_small κ (1/8) hk1 (by norm_num)
  have hts := MobRootLocal1029.rpow_linear_small θ (1/8) ht (by norm_num)
  have hlog := ((isLittleO_log_rpow_atTop hk).const_mul_left (3*(B:ℝ))).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [hks, hts, hlog, eventually_ge_atTop (8:ℝ)] with L hkl htl hl hL
  have hL0 : 0 < L := by linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp (Real.log 2)
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    linarith
  have hlogbound : 3*(B:ℝ)*Real.log L ≤ L^κ := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hL0 κ)] using hl
  refine ⟨by linarith, ?_, ?_⟩
  · calc
      Real.exp (L^θ) ≤ Real.exp (L/2-L^κ-Real.log 2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (L/2)/2)*Real.exp (-L^κ) := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_neg]
        ring
  · calc
      L^B = Real.exp ((B:ℝ)*Real.log L) := by
        rw [Real.exp_nat_mul, Real.exp_log hL0]
      _ ≤ Real.exp (L^κ/3) := Real.exp_le_exp.mpr (by linarith)

lemma twice_growth (κ θ : ℝ) (B : ℕ) (hk : 0 < κ) (hk1 : κ < 1) (ht : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧ 1 ≤ x^(1/2:ℝ)/2 ∧
      Real.exp (Real.log x^θ) ≤ (x^(1/2:ℝ)/2)*Real.exp (-(Real.log x^κ)) ∧
      (Real.log x)^B ≤ Real.exp (Real.log x^κ/3) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 2
  filter_upwards [Real.tendsto_log_atTop.eventually (twice_growth_log κ θ B hk hk1 ht),
    hs, eventually_gt_atTop (0:ℝ)] with x hg hs hx
  have he : x^(1/2:ℝ) = Real.exp (Real.log x/2) := by
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  exact ⟨hg.1, by linarith, by simpa only [he] using hg.2.1, hg.2.2⟩

end WProof1248
