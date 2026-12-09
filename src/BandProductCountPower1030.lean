import BandProductBridge1030

noncomputable section
open scoped BigOperators Topology
open Filter
namespace BandPort1030

 theorem count_power (c κ θ ε : ℝ) (K : ℕ) (hc : 1 < c) (hκθ : κ < θ) (he : 0 < ε) :
    ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ x : ℝ, L0 ≤ Real.log x →
      ((MobPlan.Nstar x κ θ c : ℝ) + 1)^K ≤ Real.log x ^ ε := by
  let A := (θ-κ) / Real.log (8*c)
  have hA : 0 ≤ A := div_nonneg (sub_pos.mpr hκθ).le (CountLocal.log_ratio_pos c hc).le
  have hh := ((isLittleO_log_rpow_rpow_atTop (K:ℝ) he).const_mul_left ((A+2)^K)).bound
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp hh
  refine ⟨max 1 (max L1 (Real.exp 1)), le_max_left _ _, ?_⟩
  intro x hx
  have hL : 1 ≤ Real.log x := (le_max_left _ _).trans hx
  have hx1 : L1 ≤ Real.log x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxexp : Real.exp 1 ≤ Real.log x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hlog : 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le (by linarith)).mpr hxexp
  have hlog0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hN := (CountLocal.count_bounds c κ θ (Real.log x) hc hκθ hL).2
  have hr0 : 0 ≤ rho c := div_nonneg (Real.log_pos hc).le (CountLocal.log_ratio_pos c hc).le
  have hupper : (count c κ θ (Real.log x) : ℝ) + 1 ≤ (A+2)*Real.log (Real.log x) := by
    have ht : t c κ θ (Real.log x) = A*Real.log (Real.log x) := by dsimp [t,A]; ring
    rw [ht] at hN
    nlinarith
  have hbound := hL1 (Real.log x) hx1
  rw [Real.rpow_natCast] at hbound
  have hnonneg : 0 ≤ (A+2)^K * Real.log (Real.log x)^K := mul_nonneg
    (pow_nonneg (by linarith) _) (pow_nonneg hlog0 _)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    one_mul] at hbound
  rw [nstar_eq x c κ θ hc hL]
  calc
    _ ≤ ((A+2)*Real.log (Real.log x))^K := pow_le_pow_left₀ (by positivity) hupper K
    _ = (A+2)^K * Real.log (Real.log x)^K := mul_pow _ _ _
    _ ≤ _ := hbound

end BandPort1030
