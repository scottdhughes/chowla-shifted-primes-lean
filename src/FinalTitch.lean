import FinalTitchPre
import AuditDkModel

/-!
# Corollary cor:titchmarsh from the five literature inputs of the chain

Audit file. `Titch.TitchBody` (statement file `TitchCorDefs.lean`, the paper lines 112-117) from the hypotheses
`ArcsZS.FordZeta`, `ArcsMS.KhaleZF`, `ArcsMS.FordHurwitz`, `ArcsMS.SWIK`, `Trunc.Pollack11` and nothing else:
the audited chain (thm:divisor in Cramér form), the two analytic facts of DkRes (`AuditDkres`), and
Lemma lem:dkmodel of DkModel (`AuditDkModel`).
-/

namespace FinalTitch

theorem titchBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Titch.TitchBody :=
  FinalTitchPre.titchBody_of hF hk hf hs hP AuditDkModel.mainDkModel

/-- Lemma lem:dkmodel itself (statement `DkModel.DkModelBody`), from the three classical estimates of the chain. -/
theorem dkModelBody (hR : DkModel.RecipAbs) (hM : DkModel.DkMoment) (hC : DkModel.CZLog) : DkModel.DkModelBody :=
  AuditDkModel.mainDkModel AuditDkres.dkTwistBody AuditDkres.tailBody hR hM hC


end FinalTitch
