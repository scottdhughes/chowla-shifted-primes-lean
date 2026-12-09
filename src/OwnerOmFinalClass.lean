import TruncDCClassPf1211
import TruncArithPf1211
import TruncDivBoundPf1211
import TruncDiv2Pf1211
import TruncTauLePowPf1211

/-!
# Audit wrapper: `Trunc.DCClass` as ONE closed term from the pack `trunc`

`Trunc.DCClass`: for every `C ≥ 1` there are `A1, A2` such that every nonnegative multiplicative `F ≤ d_C` is in
`Trunc.PClass A1 A2`. Used in steps (R5), (R6) with `C = 2` and `C = 3`.
-/

namespace OwnerOmFinalClass

theorem dcClass : Trunc.DCClass :=
  TruncDCClassPf1211.dcClass TruncArithPf1211.primePow
    (TruncDivBoundPf1211.divBound TruncTauLePowPf1211.tauLePow TruncDiv2Pf1211.div2)

end OwnerOmFinalClass
