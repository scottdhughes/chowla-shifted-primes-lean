import DkRoot
import Sieve1344
import Large1353
import Rankin1353
import S2a1350
import NP1349
import Tail1354
import LSerU1346
import S5aMain1345
import S5cMain1356
import EvalMain1358
import EvalI1359
import Collect1361
import OwnerDkPins

/-!
# Audit of DkModel: the target and the three pins, unconditionally

Every declaration named below is the one a verified module of the stage names (module, declaration), from the
recorded proof files (hashes checked against the verdicts). The gate closed the target through conditional passes;
here the pieces are composed into one term of the frozen type.
-/

namespace AuditDkModel

/-! ## The plan's statements, each by the declaration of its verified module -/

theorem sieve : DkPlan.Sieve := Sieve1344.sieve
theorem rankin : DkPlan.Rankin := Rankin1353.rankin
theorem large : DkPlan.Large := Large1353.large_of rankin
theorem s2a : DkPlan.S2a := S2a1350.s2a
theorem nonPrinc : DkPlan.NonPrinc := NP1349.nonPrinc s2a
theorem tail : DkPlan.Tail := Tail1354.tail
theorem s5a : DkPlan.S5a := S5aPf1345.main
theorem s5b : DkPlan.S5b := LSerU1346.s5b
theorem s5c : DkPlan.S5c := S5cPf1356.s5c
theorem eval : DkPlan.Eval := EvalPf1358.main s5a s5b s5c
theorem evalI : DkPlan.EvalI := EvalI1359.evalI eval
theorem collect : DkPlan.Collect := Collect1361.collect

/-! ## The frozen statements of `DkModelDefs` -/

/-- The target. -/
theorem mainDkModel : DkModel.MainDkModel := DkRoot.root sieve large nonPrinc tail evalI collect

theorem lwPin : DkModel.LwPin := OwnerDkPins.lwPin
theorem onePin : DkModel.OnePin := OwnerDkPins.onePin
theorem rangePin : DkModel.RangePin := OwnerDkPins.rangePin


end AuditDkModel
