import AuditSqEval
import OwnerSqEvalHyps

/-! Audit of SqEval: Corollary cor:squares (`SqEval.SqEvalBody`) from six literature inputs. -/

namespace FinalSqEval

/-- cor:squares from the five literature inputs of the chain and Landau's theorem with an error term. -/
theorem corSquares (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hp : Trunc.Pollack11) (hL : SqEval.LandauShanks) : SqEval.SqEvalBody :=
  OwnerSqEvalHyps.corSquares AuditSqEval.mainSqEval hF hk hf hs hp hL

end FinalSqEval
