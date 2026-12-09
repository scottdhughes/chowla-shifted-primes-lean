import ModuliPlanPatch

namespace ModuliPlanRoot

theorem main
    (hi : ModuliPlan.Dimension)
    (hii : ModuliPlanPatch.Sieve)
    (hiii : ModuliPlanPatch.Model)
    (hiv : ModuliPlan.OneScale)
    (hv : ModuliPlan.Covering) : Moduli.Main := by
  intro hcof hap hlower hdyadic hband
  have hd : ModuliPlan.DimensionBody := (hi hband).2
  have hs : ModuliPlanPatch.SieveBody := hii hap hlower hd
  have hm : ModuliPlan.ModelBody := hiii hs hdyadic hband
  have hc : ModuliPlan.ScaleBody := hiv hcof hm
  exact hv.2 hc

end ModuliPlanRoot
