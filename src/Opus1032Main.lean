import MobPlan

/-!
# Target n52 from RootChowla (n108) and the seven intermediates

`Mob.MainChowla` from the frozen `MobPlan.RootChowla` and the frozen hypotheses AmpBridge (n78),
FormsReduction (n82), MarkedTerm (n85), SieveTwo (n88), BandProduct (n90), DyadicSum (n103),
MarkedSplit (n102), in that order (the order of the premises of `MobPlan.RootChowla`).
-/

namespace Opus1032Main

theorem mainChowla_of_root
    (h0 : MobPlan.RootChowla)
    (h1 : MobPlan.AmpBridge)
    (h2 : MobPlan.FormsReduction)
    (h3 : MobPlan.MarkedTerm)
    (h4 : MobPlan.SieveTwo)
    (h5 : MobPlan.BandProduct)
    (h6 : MobPlan.DyadicSum)
    (h7 : MobPlan.MarkedSplit) : Mob.MainChowla :=
  h0 h1 h2 h3 h4 h5 h6 h7

end Opus1032Main
