import AuditSqModel
import OwnerSqModelHyps

/-!
Audit audit: Lemma lem:model for `f = b` (first statement, error of the lemma's last sentence) and the step
(eq:squaresmodel) of the proof of cor:squares, from the literature inputs only.
-/

namespace FinalSqModel

/-- Lemma lem:model for `f = b`, first statement: from two literature inputs. -/
theorem sqModelBody (hs : ArcsMS.SWIK) (hp : Trunc.Pollack11) : SqModel.SqModelBody :=
  OwnerSqModelHyps.sqModelBody AuditSqModel.mainSqModel hs hp

/-- (eq:squaresmodel) at `w = L^B`, in the frozen indexing: from the five literature inputs. -/
theorem sqCorBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hp : Trunc.Pollack11) : OwnerSqModel.SqCorBody :=
  OwnerSqModelHyps.sqCorBody AuditSqModel.mainSqModel hF hk hf hs hp

end FinalSqModel
