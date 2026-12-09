import ModuliModelFinite1506
import ModuliModelAnalytic1506
import ModuliModelSlice1506
import ModuliModelCertificates1506

namespace ModuliModel1506
open Finset Filter ModuliPlan ModuliModelFinite1506 ModuliModelAnalytic1506 ModuliModelSlice1506
open scoped Topology

lemma prefix_sum_lower (N : ℕ) (κ x : ℝ)
    (hb : ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (w N κ x i)) :
    (1/2 : ℝ)^N ≤ ∑ a : Prefix N κ x, (1 : ℝ)/prefixProd N κ x a := by
  rw [prefix_reciprocal_sum]
  calc
    (1/2 : ℝ)^N = ∏ _i : Fin N, (1/2 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro i hi
        norm_num
      · intro i hi
        exact hb i.castSucc


lemma weighted_slice_lower {ν : ℤ} {N : ℕ} {B κ x c E : ℝ} {h a : ℕ}
    (hf : ModuliPlanPatch.SliceFacts ν N κ x h a)
    (hc : 0 < c) (hE : 0 ≤ E) (hx : 1 ≤ x) (hw : 0 < wLast N κ x)
    (hdy : c*y1 ν h a x / Real.log (y1 ν h a x) ≤ (Moduli.dyadicCount (y1 ν h a x) : ℝ))
    (hlarge : wLast N κ x ≤ c*y1 ν h a x/4)
    (hsmall : E*cW B x*Real.log x^(-2 : ℝ) ≤ c/160)
    (hs : X ν N κ x h a/2 - E*cW B x*y2 ν h a x*Real.log x^(-2 : ℝ) ≤
      weightedModel ν N B κ x h a) :
    (c/32)*Y0 N κ x*((1 : ℝ)/a) ≤ weightedModel ν N B κ x h a := by
  let T := Y0 N κ x/(a : ℝ)
  let d := E*cW B x*Real.log x^(-2 : ℝ)
  have ha : 0 < (a : ℝ) := by exact_mod_cast hf.1
  have hT : 0 ≤ T := (div_pos (Real.exp_pos _) ha).le
  have hd : 0 ≤ d := by
    exact mul_nonneg (mul_nonneg hE (Lw_nonneg _ _)) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hX0 := X_lower hf hc hw hdy hlarge
  have hy : T/2 ≤ y1 ν h a x := by
    convert hf.2.2.2.2.1 using 1 <;> dsimp [T] <;> ring
  have hX : c*T/8 ≤ X ν N κ x h a := by nlinarith
  have hyv : y2 ν h a x ≤ 5*T := by
    convert hf.2.2.2.2.2.1 using 1 <;> dsimp [T] <;> ring
  have herr : d*y2 ν h a x ≤ c*T/32 := by
    calc
      _ ≤ d*(5*T) := mul_le_mul_of_nonneg_left hyv hd
      _ ≤ (c/160)*(5*T) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  have hb := ModuliModelCertificates1506.slice_lower c T (X ν N κ x h a) (d*y2 ν h a x) hX herr
  have hb2 : c*T/32 ≤ weightedModel ν N B κ x h a := by
    apply hb.trans
    convert hs using 1 <;> dsimp [d] <;> ring
  convert hb2 using 1 <;> dsimp [T] <;> ring

lemma mass_lower {ν : ℤ} {N : ℕ} {B κ x c : ℝ} {h : ℕ}
    (hc : 0 < c) (hx : 1 < x)
    (hb : ∀ i : Fin (N+1), (1/2 : ℝ) ≤ Moduli.Vsum 2 (w N κ x i))
    (hs : ∀ a : Prefix N κ x,
      (c/32)*Y0 N κ x*((1 : ℝ)/prefixProd N κ x a) ≤
        weightedModel ν N B κ x h (prefixProd N κ x a)) :
    (c*(1/2 : ℝ)^N/(64*16^N))*Y0 N κ x*Real.log x^(-k κ) ≤ modelMass ν N B κ x h := by
  have hY : 0 < Y0 N κ x := Real.exp_pos _
  have hu : 0 < Real.log x^k κ := Real.rpow_pos_of_pos (Real.log_pos hx) _
  have hv : (0 : ℝ) < 16^N := by positivity
  have hw : 0 < 2*wLast N κ x := by dsimp [wLast, w]; positivity
  have hsum : (c/32)*Y0 N κ x*(∑ a : Prefix N κ x, (1 : ℝ)/prefixProd N κ x a) ≤
      ∑ a : Prefix N κ x, weightedModel ν N B κ x h (prefixProd N κ x a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hs a
  have hpref := mul_le_mul_of_nonneg_left (prefix_sum_lower N κ x hb) (by positivity : 0 ≤ c/32*Y0 N κ x)
  have hmass : (∑ a : Prefix N κ x, weightedModel ν N B κ x h (prefixProd N κ x a)) ≤
      2*wLast N κ x*modelMass ν N B κ x h := by
    rw [modelMass_split, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => weighted_le ν N B κ x h (prefixProd N κ x a)
  have htotal := hpref.trans (hsum.trans hmass)
  apply (mul_le_mul_iff_right₀ hw).mp
  have heq : 2*wLast N κ x*((c*(1/2 : ℝ)^N/(64*16^N))*Y0 N κ x*Real.log x^(-k κ)) =
      (c/32)*Y0 N κ x*(1/2 : ℝ)^N := by
    rw [Real.rpow_neg (Real.log_nonneg hx.le)]
    calc
      _ = c*Y0 N κ x*(1/2 : ℝ)^N/32 := by
        simpa only [wLast, w, Fin.val_last, zpow_neg_one] using
          ModuliModelCertificates1506.normalize (Real.log x^k κ) (16^N) c ((1/2)^N) (Y0 N κ x) hu hv
      _ = _ := by ring
  rw [heq]
  exact htotal

set_option maxHeartbeats 600000 in
theorem main : ModuliPlanPatch.Model := by
  intro hS hD hB ν hν κ hκ B N
  obtain ⟨c, hc, y0, hdy⟩ := hD
  obtain ⟨E, xs, hE, hxs, hs⟩ := hS ν hν κ hκ B N
  let m := c*(1/2 : ℝ)^N/(64*16^N)
  have hm : 0 < m := by dsimp [m]; positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      ∀ h ∈ moduli ν N κ x,
        m*Y0 N κ x*Real.log x^(-k κ) ≤ modelMass ν N B κ x h := by
    filter_upwards [eventually_ge_atTop xs, eventually_ge_atTop (2 : ℝ),
      eventually_bands_lower N hκ hB, eventually_cW_small B hB hE (by positivity : 0 < c/160),
      eventually_slice_size N hκ hc y0] with x hxx hx hb he hsz h hh
    apply mass_lower hc (by linarith) hb
    intro a
    obtain ⟨hf, hlow⟩ := hs x hxx h hh a
    have hypos : 0 < y1 ν h (prefixProd N κ x a) x := by linarith [hf.2.1]
    have hexp : Real.exp (wLast N κ x) ≤ y1 ν h (prefixProd N κ x a) x := by
      have ht := Real.exp_le_exp.mpr hf.2.2.1
      simpa only [Real.exp_log hypos] using ht
    have hysize := hsz.2 _ hexp
    exact weighted_slice_lower hf hc hE (by linarith) hsz.1 (hdy _ hysize.1) hysize.2 he hlow
  obtain ⟨xm, hxm⟩ := eventually_atTop.1 hev
  refine ⟨m, max 2 xm, hm, le_max_left _ _, fun x hx h hh => ?_⟩
  exact hxm x ((le_max_right _ _).trans hx) h hh

end ModuliModel1506
