import OwnerDkModel
import AuditDkres

/-!
# Corollary cor:titchmarsh, with the single open hypothesis `DkModel.MainDkModel`

Audit file, 2026-12-01, written while DkModel runs. The two analytic facts are the audited terms of
`AuditDkres` (DkRes). When `DkModel.MainDkModel` is closed and audited, substituting its proof gives the
corollary from the five literature inputs of the chain.
-/

namespace FinalTitchPre

theorem titchBody_of (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) (hM : DkModel.MainDkModel) : Titch.TitchBody :=
  OwnerDkModel.titchBody hF hk hf hs hP AuditDkres.dkTwistBody AuditDkres.tailBody hM


end FinalTitchPre
