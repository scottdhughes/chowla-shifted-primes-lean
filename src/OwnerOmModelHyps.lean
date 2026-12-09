import OwnerOmCompare
import FinalSqCram
import AuditSqTwist
import AuditTypeIFinal
import AuditEngineFinal
import AuditTruncFinal
import AuditMobFinal
import AuditC2

/-!
# Consistency check for OmModel: every hypothesis of the three targets is an audited
term of this project, so the targets give the three bodies from the literature inputs of the chain (Ford (zeta),
Khale, Ford (Hurwitz), Iwaniec–Kowalski Corollary 5.29 for `MarkedCofBody`; Iwaniec–Kowalski alone for
`OmTwistBody` and `MarkedModelBody`), and the two marked bodies combine (`OwnerOmCompare.comb`).
-/

namespace OwnerOmModelHyps

theorem omTwistBody (h : OmModel.MainOmTwist) (hs : ArcsMS.SWIK) : OmModel.OmTwistBody :=
  h (AuditSqTwist.psiBody hs)

theorem markedCofBody (h : OmModel.MainMarkedCof) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : OmModel.MarkedCofBody :=
  h (AuditTruncFinal.body2 hF hk hf hs) AuditTruncFinal.dcMoment AuditMobFinal.vThree

theorem markedModelBody (h : OmModel.MainMarkedModel) (hs : ArcsMS.SWIK) : OmModel.MarkedModelBody :=
  h AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody AuditEngineFinal.vin AuditC2.n49 AuditC2.n62 AuditC2.n54
    AuditMobFinal.vThree (AuditSqTwist.psiBody hs)

/-- The marked comparison of primes with the model for `z^Ω`, `ν = 2`, with one `K_0`, uniformly on `|z| = 1`. -/
theorem combBody (h1 : OmModel.MainMarkedCof) (h2 : OmModel.MainMarkedModel) (hF : ArcsZS.FordZeta)
    (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : OwnerOmCompare.CombBody :=
  OwnerOmCompare.comb (markedCofBody h1 hF hk hf hs) (markedModelBody h2 hs)

end OwnerOmModelHyps
