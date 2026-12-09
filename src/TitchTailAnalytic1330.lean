import TitchPlan
import OwnerTitch2

namespace TitchTailAnalytic1330
open Finset Titch

lemma aw_differentiable (k : ℕ) (h : ℤ) (w : ℝ) : Differentiable ℂ (Aw k h w) := by
  unfold Aw
  apply Differentiable.fun_finsetProd
  intro q hq
  exact OwnerTitch.differentiable_locFactor k h q (mem_filter.mp hq).2

lemma aw_analytic (k : ℕ) (h : ℤ) (w : ℝ) (s : ℂ) :
    AnalyticAt ℂ (Aw k h w) s := (aw_differentiable k h w).analyticAt s

lemma a_analytic (k : ℕ) (h : ℤ) (hh : h ≠ 0) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (A k h) s := OwnerTitch.analyticPin.2 k h hh s hs

lemma g_analytic (k : ℕ) : AnalyticAt ℂ (fun s : ℂ => zeta1 s ^ k / s) 1 :=
  ((OwnerTitch.zeta1_analytic 1).pow k).div analyticAt_id one_ne_zero

lemma coeff_sub (k m : ℕ) (U V : ℂ → ℂ)
    (hU : AnalyticAt ℂ U 1) (hV : AnalyticAt ℂ V 1) :
    resCoeff k U m - resCoeff k V m =
      iteratedDeriv m (fun s : ℂ => (zeta1 s ^ k / s) * (U s - V s)) 1 /
        (m.factorial : ℂ) := by
  have hgu : AnalyticAt ℂ (fun s => (zeta1 s ^ k / s) * U s) 1 := (g_analytic k).mul hU
  have hgv : AnalyticAt ℂ (fun s => (zeta1 s ^ k / s) * V s) 1 := (g_analytic k).mul hV
  have he (F : ℂ → ℂ) : (fun s : ℂ => zeta1 s ^ k * F s / s) =
      fun s : ℂ => (zeta1 s ^ k / s) * F s := by funext s; ring
  simp only [resCoeff, he]
  rw [← sub_div, ← iteratedDeriv_fun_sub hgu.contDiffAt hgv.contDiffAt]
  congr 2
  funext s
  ring

end TitchTailAnalytic1330
