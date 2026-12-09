import OmFinalDefs
import OwnerOmCompare

/-!
# Audit proofs of two pins of `OmFinalDefs` (imports `OmFinalDefs` and `OwnerOmCompare`)

`combPin : OmFinal.CombPin`, `reindexPin : OmFinal.ReindexPin`.
-/

namespace OwnerOmFinalComb

theorem combPin : OmFinal.CombPin := OwnerOmCompare.comb

theorem reindexPin : OmFinal.ReindexPin := OwnerOmCompare.model_reindex

end OwnerOmFinalComb
