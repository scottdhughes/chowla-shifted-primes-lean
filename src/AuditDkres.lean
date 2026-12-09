import DiscBound1329
import FableRealRes
import FableTitchPins
import T1326Hyp
import T1326Log
import T1326Some
import T1333Partial
import TitchCoeffBound1330
import TitchCoeffId1327
import TitchConvSwap1325
import TitchDerivBound1330
import TitchLaurent1327
import TitchMellin1327
import TitchRootSum
import TitchRootTail
import TitchRootTwist
import TitchSmallTail1325
import TitchSmallW1330
import TitchTwistOne1325
import TitchTwistSum1325

/-!
# Audit of DkRes: the two targets and the nine pins, unconditionally

Every declaration named below is the one a verified module of the stage names (module, declaration), from the
recorded proof files (hashes checked against the verdicts). The gate closed the targets through conditional passes;
here the pieces are composed into single terms of the frozen types.
-/

namespace AuditDkres

open Titch

/-! ## The plan's statements, each by the declaration of its verified module -/

theorem hyperbola : TitchPlan.Hyperbola := T1326Hyp.hyperbola
theorem logSum : TitchPlan.LogSum := T1326Log.logSum
theorem partialSum : TitchPlan.PartialSum := T1333.partialSum
theorem somePoly : TitchPlan.SomePoly := T1326Some.somePoly_of hyperbola logSum partialSum
theorem mellinBound : TitchPlan.MellinBound := TitchMellin1327.mellinBound
theorem laurentMatch : TitchPlan.LaurentMatch := TitchLaurent1327.laurentMatch
theorem coeffId : TitchPlan.CoeffId := TitchCoeffId1327.coeffId_of mellinBound laurentMatch
theorem twistOne : TitchPlan.TwistOne := TitchTwistOne1325.twistOne
theorem twistSum : TitchPlan.TwistSum := TitchTwistSum1325.twistSum
theorem convSwap : TitchPlan.ConvSwap := TitchConvSwap1325.convSwap
theorem smallTail : TitchPlan.SmallTail := TitchSmallTail1325.smallTail
theorem discBound : TitchPlan.DiscBound := DiscTail1329.discBound
theorem derivBound : TitchPlan.DerivBound := TitchDerivBound1330.derivBound_of discBound
theorem coeffBound : TitchPlan.CoeffBound := TitchCoeffBound1330.coeffBound_of derivBound
theorem smallW : TitchPlan.SmallW := TitchSmallW1330.smallW

/-! ## The frozen statements of `TitchDefs` -/

theorem dkSumBody : Titch.DkSumBody := TitchRootSum.dkSumBody_of somePoly coeffId

/-- Target 1. -/
theorem mainTwist : Titch.MainTwist := TitchRootTwist.mainTwist_of dkSumBody twistOne twistSum convSwap smallTail

/-- Target 2. -/
theorem mainTail : Titch.MainTail := TitchRootTail.mainTail_of coeffBound smallW

/-- The targets are the two bodies (definitional). -/
theorem dkTwistBody : Titch.DkTwistBody := mainTwist
theorem tailBody : Titch.TailBody := mainTail

theorem multPin : Titch.MultPin := OwnerTitch.multPin
theorem analyticPin : Titch.AnalyticPin := OwnerTitch.analyticPin
theorem leadPin : Titch.LeadPin := OwnerTitch.leadPin
theorem onePin : Titch.OnePin := OwnerTitch.onePin
theorem sumPin : Titch.SumPin := OwnerTitch.sumPin
theorem positivePin : Titch.PositivePin := FableTitchPins.positivePin
theorem titchConst : Titch.TitchConst := FableTitchPins.titchConst
theorem realPin : Titch.RealPin := FableRealRes.realPin
theorem residuePin : Titch.ResiduePin := FableRealRes.residuePin


end AuditDkres
