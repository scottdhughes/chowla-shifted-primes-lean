import F991Arith
import F991Coef
import Link991
import Grid991
import Hyp991
import Asm991

/-!
# Root991: `CofPlan.TypeIITerm` (n87) as one gate job

Assumes only SmoothMultiplier (n122, closed), TailSum (n139, closed), CutOff (n110, closed),
BandShiu (n85, closed) and RoughIdentity (n76, open): `--uses n122 --uses n139 --uses n110 --uses n85 --uses n76`.
Every other piece of the split is proved inside the bundle:
DivisorTail, EventualSmooth, CoefSupport (F991Arith), ProductCoefficient (F991Coef, from n122),
BandTail (Link991, from n139), GridFacts (Grid991), DyadicHypSum (Hyp991),
AlphaAdm, BetaHyp, CellFit, CeilLedger (Blk991), and the assembly (Asm991).
-/

namespace Root991

theorem typeIITerm (hSM : CofTII.SmoothMultiplier) (hTS : CofTII.TailSum)
    (hCut : CofPlan.CutOff) (hBS : CofPlan.BandShiu) (hRI : CofPlan.RoughIdentity) :
    CofPlan.TypeIITerm :=
  Asm991.typeII_of F991Arith.divisorTail (Link991.bandTail_of hTS) Grid991.gridFacts
    (F991Coef.productCoefficient hSM) (Hyp991.dyadicHypSum Grid991.gridFacts)
    F991Arith.eventualSmooth F991Arith.coefSupport hCut hBS hRI

end Root991
