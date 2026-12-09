import ModuliPlan
import ModuliAuxDimension

namespace ModuliDimension1506

theorem density_eq (h : ℕ) (ν : ℤ) :
    ModuliPlan.density h ν = ModuliAux.prunedDensity (fun q => q ∣ h ∨ (q : ℤ) ∣ ν) := by
  funext q
  unfold ModuliPlan.density ModuliAux.prunedDensity
  by_cases hc : q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]

theorem main : ModuliPlan.Dimension := by
  intro hB
  constructor
  · norm_num [ModuliPlan.DensityPins, ModuliPlan.density]
  · obtain ⟨K, hK, hd⟩ := ModuliAux.bandEst_implies_pruned_densities hB
    refine ⟨K, hK, fun h ν z hz => ?_⟩
    rw [density_eq]
    exact hd _ z hz

end ModuliDimension1506
