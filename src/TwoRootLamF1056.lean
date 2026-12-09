import TwoPins
import TwoPlan

/-!
Root `Two.Lam` (n37) from the frozen statements of n38 (`TwoPlan.PairFromChow`) and n39 (`TwoPins.MultDLamMu`),
in that order (Two): `PairFromChow` at `h = Two.lam`, with `Mob.MultD Two.lam`
and `Two.lam p = -1` at every prime from the pin.
-/

namespace TwoRootLamF1056

theorem lam_of (hP : TwoPlan.PairFromChow) (hM : TwoPins.MultDLamMu) : Two.Lam := fun hC =>
  hP hC Two.lam hM.1 (fun p hp => (hM.2.2.1 p hp).1)

end TwoRootLamF1056
