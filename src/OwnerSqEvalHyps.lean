import OwnerSqStep
import FinalSqModel
import FinalSqCram

/-!
# Consistency check for SqEval: the hypothesis `SqEval.SqStep` of the target is an audited term of this
project (from the five literature inputs of the chain), so the target gives Corollary cor:squares from six
literature inputs: Ford (zeta), Khale, Ford (Hurwitz), Iwaniec–Kowalski (5.80), Pollack, and Landau's theorem
with an error term.
-/

namespace OwnerSqEvalHyps

/-- (eq:squaresmodel), uniformly in `w`, from the five literature inputs of the chain. -/
theorem sqStep (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hp : Trunc.Pollack11) : SqEval.SqStep :=
  OwnerSqStep.sqStep (FinalSqCram.sqCramBody hF hk hf hs hp) (FinalSqModel.sqModelBody hs hp)

/-- Corollary cor:squares from the six literature inputs, given the target of SqEval. -/
theorem corSquares (h : SqEval.MainSqEval) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) (hp : Trunc.Pollack11) (hL : SqEval.LandauShanks) : SqEval.SqEvalBody :=
  h (sqStep hF hk hf hs hp) hL

end OwnerSqEvalHyps
