import TwoPlan
import TwoPins

/-!
# Root `Two.SignMu` (node n56)

`Two.SignMu = Mob.ChowBody → ArcsMS.MuPNT → ArcsMS.SWIK → Two.SignMuBody`. The theorem
`TwoSignMuRoot.signMu` assumes exactly, in this order, the frozen statements
`TwoPlan.PairFromChow` (n38), `TwoPins.MultDLamMu` (n39), `TwoPlan.SignMuOfSums`, `TwoPlan.MuSqShift` (n47)
and `TwoPlan.MuAP` (n44):
`PairBody mu` from PairFromChow at `h = Two.mu` (`Mob.MultD Two.mu` and `Two.mu p = -1` from the pin),
`MuSqShiftBody` from MuSqShift applied to MuAP (from MuPNT and SWIK), then SignMuOfSums.
-/

namespace TwoSignMuRoot

/-- Root `Two.SignMu`, from PairFromChow, the MultDLamMu pin, SignMuOfSums, MuSqShift and MuAP. -/
theorem signMu (hP : TwoPlan.PairFromChow) (hM : TwoPins.MultDLamMu) (hF : TwoPlan.SignMuOfSums)
    (hS : TwoPlan.MuSqShift) (hA : TwoPlan.MuAP) : Two.SignMu :=
  fun hc hm hs => hF (hP hc Two.mu hM.2.1 (fun p hp => (hM.2.2.1 p hp).2)) (hS (hA hm hs))

end TwoSignMuRoot
