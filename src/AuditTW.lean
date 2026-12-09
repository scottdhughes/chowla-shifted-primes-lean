import AtIntProof1052
import LamDiv1059
import LamPNT1059
import LamShift1061
import MobDefsRegF1053
import MuAPDirect1055
import MuSqDirect1060
import SignLam1061
import SignMuExpand1059
import SignMuOfSums1059
import SignMuRoot1059
import SignRoot1061
import TwoDefsRegF1053
import TwoPinsPfDefs
import TwoPinsPfLamUnit
import TwoPinsPfMultD
import TwoPinsPfSetsF1056
import TwoPlanPfPairF1056
import TwoRootLamF1056
import TwoRootMuF1056

/-!
Outside audit of Two. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditTW

theorem n45 : TwoPins.AtIntPin := PinsAtInt1052.main
theorem n43 : TwoPins.LamUnit := TwoPinsPfLamUnit.lamUnit
theorem n39 : TwoPins.MultDLamMu := TwoPinsPfMultD.multDLamMu
theorem n36 : True := TwoDefsRegF1053.registered
theorem n55 : TwoPins.DefsPins := TwoPinsPfDefs.defsPins
theorem n35 : True := MobDefsRegF1053.registered
theorem n51 : TwoPins.SignLamSets := TwoPinsPfSetsF1056.signLamSets
theorem n52 : TwoPins.SignMuSets := TwoPinsPfSetsF1056.signMuSets
theorem n48 : TwoPlan.LamDiv := TwoLamDiv.lamDiv
theorem n49 : TwoPlan.LamShift := LamShift1061.main
theorem n42 : TwoPlan.LamPNT := TwoLamPNT.lamPNT n48
theorem n50 : TwoPlan.SignLamOfSums := SignLam1061.main
theorem n54 : TwoPlan.SignMuExpand := TwoSignMuExpand.signMuExpand
theorem n38 : TwoPlan.PairFromChow := TwoPlanPfPairF1056.pairFromChow
theorem n37 : Two.Lam := TwoRootLamF1056.lam_of n38 n39
theorem n46 : Two.SignLam := SignRoot1061.main n37 n42 n49 n50
theorem n47 : TwoPlan.MuSqShift := MuSqDirect1060.main
theorem n64 : TwoPlan.SignMuOfSums := TwoSignMuOfSums.signMuOfSums n54
theorem n44 : TwoPlan.MuAP := MuAPDirect1055.main
theorem n56 : Two.SignMu := TwoSignMuRoot.signMu n38 n39 n64 n47 n44
theorem n41 : Two.Mu := TwoRootMuF1056.mu_of n38 n39

end AuditTW
