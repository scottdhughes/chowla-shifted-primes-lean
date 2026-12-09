import DkModelDefs
import OwnerTitchCor
import AuditWCramFinal

/-! Audit check of the draft `DkModelDefs`: its copied definitions and hypotheses are the audited ones, and with
`OwnerTitchCor.mainTitch` the target `DkModel.MainDkModel` gives Corollary cor:titchmarsh (`Titch.TitchBody`) from
the two targets of DkRes and the audited chain. -/

namespace OwnerDkModel

open Finset

theorem cZ_eq : DkModel.cZ = Rough.cZ := rfl
theorem Lw_eq : DkModel.Lw = Cof2.Lw := rfl
theorem atInt_eq : DkModel.atInt = Mob.atInt := rfl
theorem recipAbs_iff : DkModel.RecipAbs ↔ TruncPlan.RecipAbs := Iff.rfl
theorem dkMoment_iff : DkModel.DkMoment ↔ Trunc.DCMoment := Iff.rfl
theorem czLog_iff : DkModel.CZLog ↔ TruncPlan.CZLog := Iff.rfl
theorem dkModelBody_iff : DkModel.DkModelBody ↔ Titch.DkModelBody := Iff.rfl

theorem recipAbs : DkModel.RecipAbs := AuditTR.n54
theorem dkMoment : DkModel.DkMoment := AuditTruncFinal.dcMoment
theorem czLog : DkModel.CZLog := AuditTR.n58

/-- Corollary cor:titchmarsh from the three targets of the two stages and the audited chain. -/
theorem titchBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) (hTw : Titch.DkTwistBody) (hTa : Titch.TailBody) (hM : DkModel.MainDkModel) :
    Titch.TitchBody :=
  OwnerTitchCor.mainTitch (AuditWCramFinal.divCramBody hF hk hf hs hP)
    (dkModelBody_iff.mp (hM hTw hTa recipAbs dkMoment czLog))


end OwnerDkModel
