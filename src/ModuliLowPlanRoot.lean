import ModuliLowPlan

/-!
# Root of ModuliLow: `ModuliLow.Main` from the four intermediates (i)-(iv) of `ModuliLowPlan`

The chain: (i) gives the sieve for one `(h, a')`, (ii) the model's lower bound at every modulus of the height `x`,
(iii) the count at one height with `N`, `F ≥ 1` chosen before `ν`, (iv) the corollary for those `N`, `F` and every
`b ≠ 0` (with `ν = -b`), with `C_♯ = deltaL N F + 1`, which does not depend on `b`. No analytic input is added here.
-/

namespace ModuliLowPlanRoot

theorem main (hi : ModuliLowPlan.SieveL) (hii : ModuliLowPlan.ModelL) (hiii : ModuliLowPlan.CountL)
    (hiv : ModuliLowPlan.CoverL) : ModuliLow.Main := by
  intro hlow hbv hlower hdyadic hband
  have h3 : ModuliLowPlan.CountBodyL := hiii hlow (hii (hi hbv hlower hband) hdyadic hband)
  intro A hA
  obtain ⟨N, F, hF, hc⟩ := h3 A hA
  refine ⟨ModuliLowPlan.deltaL N F + 1, fun b hb => ?_⟩
  obtain ⟨m, C1, x1, hm, hx⟩ := hc (-b) (neg_ne_zero.mpr hb)
  exact hiv A hA N F hF b hb m C1 x1 hm hx

end ModuliLowPlanRoot
