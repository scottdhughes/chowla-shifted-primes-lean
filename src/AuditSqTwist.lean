import DensityFromBand1381
import BSumFromBand1382
import Fable1385Band
import Fable1385Transfer
import Opus1387Mertens
import Opus1387OneMod
import Chi4Recip1386
import Chi4Log1386
import Chi4Lam1386
import Fable1391Root
import Fable1391Conv
import Fable1391Log
import Hyperbola1392
import PsiCore1392
import O1393Main
import Fable1394Lam
import Fable1394Root
import Root1395
import Twist1395
import Psi1395
import Split1395
import OwnerSqPins

/-!
# Audit of SqTwist: one term per target, composed from the declarations the verified modules name.
-/

namespace AuditSqTwist

theorem mertensLam : SqTwistPlan.MertensLam := Opus1387M.mertensLam
theorem hyperbola : SqTwistPlan.Hyperbola := Sol1392.hyperbola
theorem chi4Lam : SqTwistPlan.Chi4Lam := Chi4Lam1386.main Chi4Recip1386.main Chi4Log1386.main
theorem oneModFour : SqTwistPlan.OneModFour := Opus1387F.oneModFour chi4Lam mertensLam
theorem bandBody : Sq.BandBody :=
  Fable1385Band.bandBody_of oneModFour Fable1385Transfer.transfer OwnerSqPins.primePin
theorem densityBody : Sq.DensityBody := DensityFromBand1381.densityBody_of_bandBody bandBody
theorem bSumBody : Sq.BSumBody := BSumFromBand1382.bSumBody_of_bandBody bandBody
theorem psiCore : SqTwistPlan.PsiCore := Sol1392.psiCore hyperbola
theorem mainPsi : Sq.MainPsi :=
  Fable1391Root.mainPsi_of Fable1391Conv.psiConv Fable1391Log.charLogSum psiCore
theorem lamIdentity : SqTwistPlan.LamIdentity :=
  Fable1394Lam.lamIdentity OwnerSqPins.multPin OwnerSqPins.powPin
theorem meanFromLam : SqTwistPlan.MeanFromLam := Opus1393.meanFromLam hyperbola mertensLam
theorem lamPrimeSum : SqTwistPlan.LamPrimeSum :=
  T31395.root T3Split1395.main T3Psi1395.main T3Twist1395.twist
theorem mainTwist : Sq.MainTwist :=
  Fable1394Root.mainTwist_of mainPsi lamIdentity meanFromLam lamPrimeSum

/-- The two conditional targets, written out. -/
theorem psiBody (h : Sq.SWIK) : Sq.PsiBody := mainPsi h
theorem bTwistBody (h : Sq.SWIK) : Sq.BTwistBody := mainTwist h

end AuditSqTwist
