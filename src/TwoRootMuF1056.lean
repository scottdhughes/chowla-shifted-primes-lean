import TwoPins
import TwoPlan

/-!
Root `Two.Mu` (n41) from the frozen statements of n38 (`TwoPlan.PairFromChow`) and n39 (`TwoPins.MultDLamMu`),
in that order (Two): `PairFromChow` at `h = Two.mu`, with `Mob.MultD Two.mu`
and `Two.mu p = -1` at every prime from the pin.
-/

namespace TwoRootMuF1056

theorem mu_of (hP : TwoPlan.PairFromChow) (hM : TwoPins.MultDLamMu) : Two.Mu := fun hC =>
  hP hC Two.mu hM.2.1 (fun p hp => (hM.2.2.1 p hp).2)

end TwoRootMuF1056
