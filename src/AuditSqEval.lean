import SqEvalRootB1465
import WeightedMain1463
import SqEvalEvaluation1459
import ConvMain1458
import SqWeights1460
import SqConst1462
import PS1464
import OwnerSqEvalPins

/-! Audit of SqEval: the target as ONE term from the recorded proof files (no intermediate hypothesis). -/

namespace AuditSqEval

theorem evaluation : SqEvalPlan.Evaluation :=
  SqEvalEvaluation1459.evaluation_of ConvMain1458.main SqWeights1460.weights

theorem weightedStep : SqEvalPlan.WeightedStep :=
  WeightedMain1463.main evaluation SqConst1462.constant

theorem mainSqEval : SqEval.MainSqEval :=
  SqEvalRootB1465.root_of weightedStep PS1464.partialSum

theorem pins : SqEval.MultPin ∧ SqEval.KLPin ∧ SqEval.CnuPin ∧ SqEval.CountPin :=
  ⟨OwnerSqEvalPins.multPin, OwnerSqEvalPins.klPin, OwnerSqEvalPins.cnuPin, OwnerSqEvalPins.countPin⟩

end AuditSqEval
