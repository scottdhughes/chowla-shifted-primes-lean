import SqBridge1465
import SqEvalRoot1457

/-!
Fallback root for n48: route step (1) is used as a lemma inside the proof
(the stage allows (1) to be a lemma inside a proof), so the root rests on WeightedStep (n66) and
PartialSum (n68) only. It composes the unchanged root of n61 (SqEvalRoot1457.root_of) with the
proof of SqEvalPlan.Bridge in SqBridge1465 (claim n70). Fresh namespace.
-/

namespace SqEvalRootB1465

theorem root_of (hw : SqEvalPlan.WeightedStep) (hp : SqEvalPlan.PartialSum) :
    SqEval.MainSqEval :=
  SqEvalRoot1457.root_of SqBridge1465.bridge hw hp

end SqEvalRootB1465
