import SelbergPackStmt
import SS4MainResults

/-! Bridge for Mobius: the four Props of `SelbergPackStmt` from the theorems of
A. Mellendijk's Selberg sieve (github.com/amellendijk/selberg-sieve4, Apache-2.0), as carried by
Lean Pool's SelbergSieve4 at 63b7965a, in the top-level audit's gate copy `selberg_sieve_gate` (two adaptations
only: root structure renamed `SS4SelbergSieve`, README_NS.md; the four local rules for `^`
written out as `HPow.hPow`, README_GATE.md). -/

namespace SelbergPackBridge

/-- The pack's `SS4SelbergSieve` with the same fields. -/
def toPack (s : SelbergPack.SelbergSieve) : _root_.SS4SelbergSieve :=
  ⟨⟨s.support, s.prodPrimes, s.prodPrimes_squarefree, s.weights, s.weights_nonneg, s.totalMass,
    s.nu, s.nu_mult, s.nu_pos_of_prime, s.nu_lt_one_of_prime⟩, s.level, s.one_le_level⟩

theorem fundamental : SelbergPack.FundamentalTheoremSimple :=
  fun s => fundamental_theorem_simple (toPack s)

theorem boundingSumPos : SelbergPack.BoundingSumPos :=
  fun s => SS4SelbergSieve.selbergBoundingSum_pos (toPack s)

theorem boundingSumGeSumDiv : SelbergPack.BoundingSumGeSumDiv :=
  fun s hP hnu hnn hlt => PrimeUpperBound.selbergBoundingSum_ge_sum_div (toPack s) hP hnu hnn hlt

theorem remSumLeOfConst : SelbergPack.RemSumLeOfConst :=
  fun s C h => PrimeUpperBound.rem_sum_le_of_const (toPack s) C h

end SelbergPackBridge
