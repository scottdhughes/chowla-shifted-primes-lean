import TitchTailAnalytic1330

namespace TitchCoeffBound1330
open Finset Titch TitchTailAnalytic1330

noncomputable def weight (k m : ℕ) : ℝ :=
  ∑ i ∈ range (m+1),
    ‖(m.choose i : ℂ) * iteratedDeriv i (fun s : ℂ => zeta1 s ^ k / s) 1‖ *
      ((m-i).factorial : ℝ)

lemma weight_nonneg (k m : ℕ) : 0 ≤ weight k m := by
  unfold weight
  positivity

lemma coeff_estimate (k m : ℕ) (U V : ℂ → ℂ)
    (hU : AnalyticAt ℂ U 1) (hV : AnalyticAt ℂ V 1) (B : ℝ)
    (hD : ∀ n ≤ m, ‖iteratedDeriv n (fun s => U s - V s) 1‖ ≤ (n.factorial : ℝ) * B) :
    ‖resCoeff k U m - resCoeff k V m‖ ≤ weight k m * B := by
  rw [coeff_sub k m U V hU hV, norm_div, Complex.norm_natCast]
  have hf : (1 : ℝ) ≤ m.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos m)
  apply (div_le_self (norm_nonneg _) hf).trans
  have hUV : AnalyticAt ℂ (fun s => U s - V s) 1 := hU.sub hV
  rw [iteratedDeriv_fun_mul (g_analytic k).contDiffAt hUV.contDiffAt]
  apply (norm_sum_le _ _).trans
  calc
    ∑ i ∈ range (m+1),
        ‖(m.choose i : ℂ) * iteratedDeriv i (fun s : ℂ => zeta1 s ^ k / s) 1 *
          iteratedDeriv (m-i) (fun s => U s - V s) 1‖
      ≤ ∑ i ∈ range (m+1),
        (‖(m.choose i : ℂ) * iteratedDeriv i (fun s : ℂ => zeta1 s ^ k / s) 1‖ *
          ((m-i).factorial : ℝ)) * B := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hD (m-i) (Nat.sub_le _ _)) (norm_nonneg _)
    _ = weight k m * B := by rw [weight, sum_mul]

 theorem coeffBound_of (hderiv : TitchPlan.DerivBound) : TitchPlan.CoeffBound := by
  intro k h hk hh
  obtain ⟨W0, C, H⟩ := hderiv k h hk hh
  let S : ℝ := ∑ m ∈ range k, weight k m
  have hS : 0 ≤ S := sum_nonneg (fun m _ => weight_nonneg k m)
  refine ⟨max W0 (Real.exp 1), S * |C|, ?_⟩
  intro w m hw hm
  have hwW : W0 ≤ w := (le_max_left _ _).trans hw
  have hwe : Real.exp 1 ≤ w := (le_max_right _ _).trans hw
  have hw0 : 0 < w := (Real.exp_pos 1).trans_le hwe
  have hlog : 1 ≤ Real.log w := (Real.le_log_iff_exp_le hw0).2 hwe
  have hlog0 : 0 ≤ Real.log w := by linarith
  have hD (n : ℕ) (hn : n ≤ m) :
      ‖iteratedDeriv n (fun s => Aw k h w s - A k h s) 1‖ ≤
        (n.factorial : ℝ) * (|C| * Real.log w ^ (k-1) / w) := by
    apply (H w n hwW).trans
    have hnK : n ≤ k-1 := by omega
    have hpow : Real.log w ^ n ≤ Real.log w ^ (k-1) := pow_le_pow_right₀ hlog hnK
    calc
      (n.factorial : ℝ) * C * Real.log w ^ n / w
        ≤ (n.factorial : ℝ) * |C| * Real.log w ^ (k-1) / w := by
          gcongr
          exact le_abs_self C
      _ = (n.factorial : ℝ) * (|C| * Real.log w ^ (k-1) / w) := by ring
  have hc := coeff_estimate k m (Aw k h w) (A k h)
    (aw_analytic k h w 1) (a_analytic k h hh 1 (by norm_num))
    (|C| * Real.log w ^ (k-1) / w) hD
  have hweight : weight k m ≤ S := by
    exact single_le_sum (fun j _ => weight_nonneg k j) (mem_range.mpr hm)
  apply hc.trans
  calc
    weight k m * (|C| * Real.log w ^ (k-1) / w)
      ≤ S * (|C| * Real.log w ^ (k-1) / w) := by
        exact mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = S * |C| * Real.log w ^ (k-1) / w := by ring

end TitchCoeffBound1330
